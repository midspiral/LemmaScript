# Adding Quint to a LemmaScript App

A self-contained introduction to [Quint](https://quint-lang.org/) and
[`lemmascript-quint`](https://github.com/midspiral/lemmascript-quint) for someone who already
knows LemmaScript. We'll use [`runoff-lemmascript`](https://github.com/midspiral/runoff-lemmascript)
(a ranked-choice Instant-Runoff Voting poll app, live at
[runoff.lemmascript.app](https://runoff.lemmascript.app/)) as the running example.

---

## 1. Start with the system properties LemmaScript can't state

Suppose you've already worked through the [Quorum tutorial](site/src/content/docs/tutorials/quorum/00-introduction.md)
and verified your pure core in LemmaScript. In Runoff, `src/tally.ts` proves single-call theorems
for **all** ballot counts `N ≥ 0` and candidate counts `C ≥ 0`:

- `ballotConservation`: exhausted votes + active candidate votes always equal `ballots.length`.
- `canAcceptBallot`: a ballot is admitted iff the poll is open, auth passes, and the ranking is valid.
- `findVoter` / `upsertBallot`: looking up or replacing a voter's ballot preserves uniqueness.
- `tallyRound`: each round finds a majority winner, eliminates the lowest candidate, or detects a tie.

Even with every function in `src/tally.ts` proved in Dafny, there are **system-level properties**
that don't belong to any single function call — they hold across *sequences of events from multiple
actors over time*:

1. **One voter, one ballot** — no matter how many times voters submit, revote, or the host closes
   and reopens the poll, no voter ever ends up with two ballots.
2. **Valid winner** — a winner only exists after the poll is closed and finalized, is never an
   eliminated candidate, and holds a strict majority of active votes.
3. **Auth integrity** — a poll's `authMode` (`"open"` vs `"email"`) never changes after creation;
   in email mode, no unverified voter or impersonator ever gets a ballot recorded.
4. **Conservation throughout** — `ballotConservation` holds in every state, across every
   elimination round and reopen.

This is the division of labor:

- **LemmaScript** proves a *single call* for **all input sizes** (`N ≥ 0`).
- **Quint** explores *every interleaving of many calls over time* on a **small finite world**
  (say, 3 candidates and 4 voters), and then replays those traces against your real TypeScript app.

---

## 2. State the properties in Quint (and let them dictate the state)

In Quint, a specification is a `module` with state variables (`var`), pure helpers (`pure def`),
state transitions (`action`), and boolean properties over the current state (`val`).

Ask first: **what state do we need just to *express* the four properties above?**

```quint
module runoff {
  import tally_contracts.* from "../src/tally.contracts"

  var authMode: AuthMode         // "open" | "email"
  var initialAuthMode: AuthMode  // remembered so we can check authMode never changes
  var verifiedVoters: Set[str]   // voters who passed email verification
  var status: PollStatus         // "open" | "closed"
  var ballots: List[Ballot]      // current ballots
  var eliminated: Set[str]       // candidates eliminated in runoff rounds
  var finalized: bool            // has the runoff reached a final outcome?
  var outcome: RoundOutcome      // Empty | Winner(...) | Eliminate(...) | Tie(...)
  var contractsOk: bool          // did every LemmaScript contract check pass?
  var impersonationOccurred: bool
```

Now write the system properties as plain boolean `val`s. If you know LemmaScript's `//@` syntax,
Quint's expression language reads almost identically (`implies` is `==>`, `forall` is a method on a
set, and `xs.indices()` is `0` through `xs.length() - 1`):

```quint
  // 1. No voter appears twice in ballots
  val OneVoterOneBallotInv =
    ballots.indices().forall(i =>
      ballots.indices().forall(j =>
        (i < j) implies (ballots[i].voterId != ballots[j].voterId)
      )
    )

  // 2. A finalized winner is closed, uneliminated, holds a majority, and matches the ballot count
  val WinnerSoundInv =
    RoundOutcome_is_winner(outcome) implies (
      finalized and
      status == "closed" and
      not(RoundOutcome_candidate(outcome).in(eliminated)) and
      isMajority(RoundOutcome_votes(outcome), RoundOutcome_activeVotes(outcome)) and
      countVotesFor(ballots, eliminated, RoundOutcome_candidate(outcome)) == RoundOutcome_votes(outcome)
    )

  // 3. Auth mode is immutable; email polls contain only verified voters; no impersonation
  val AuthInv =
    authMode == initialAuthMode and
    (authMode == "email" implies
      ballots.indices().forall(i => ballots[i].voterId.in(verifiedVoters))) and
    not(impersonationOccurred)

  // 4. Combine everything Quint should check in every reachable state
  val RunoffSafety =
    OneVoterOneBallotInv and
    ballotConservation_requires(CANDIDATES, ballots, eliminated) and
    ballotConservation(CANDIDATES, ballots, eliminated) and
    eliminated.subseteq(CANDIDATE_SET) and
    (status == "open" implies (eliminated == Set() and not(finalized))) and
    WinnerSoundInv and
    AuthInv and
    contractsOk
```

That `val RunoffSafety` is the entire goal. Everything else in the `.qnt` file exists only to move
those `var`s around and try to break `RunoffSafety`.

---

## 3. Bring in your LemmaScript core (don't rewrite it in Quint)

Notice `import tally_contracts.* from "../src/tally.contracts"` at the top of the module. You don't
write that file by hand — `lemmascript-quint` generates it directly from your verified TypeScript:

```sh
lemmascript-quint check src/tally.ts
```

From `src/tally.ts`, it emits `src/tally.contracts.qnt` containing three things you use in Quint:

1. **Your types and pure folds** — `AuthMode`, `PollStatus`, `Ballot`, the `RoundOutcome` union
   (with helpers like `RoundOutcome_is_winner`), and pure functions like `isMajority`,
   `countVotesFor`, and `ballotConservation`. Zero duplicated tally logic.
2. **Pre/post predicates (`*_requires`, `*_ensures`)** — so Quint can verify your protocol never
   calls a LemmaScript function outside its `//@ requires` precondition.
3. **Contract oracles (`*_valid`)** — for functions with a finite return domain (booleans or list
   indices), `lemmascript-quint` generates `<fn>_valid(...)`, which returns the **set of all return
   values permitted by your LemmaScript `//@ ensures`**. For example, `canAcceptBallot_valid(...)`
   returns a `Set[bool]`, and `findVoter_valid(ballots, voter)` returns a `Set[int]`.

Why a *set* instead of a single value? When your LemmaScript contract pins down a unique answer,
the set has size 1 (`Set(true)` or `Set(false)`). If your contract is ever too weak, the set grows
(e.g., `Set(true, false)`), letting Quint pick the worst answer allowed by the contract and see if
it breaks `RunoffSafety`.

---

## 4. Model how the system moves (Quint actions in 5 minutes)

A Quint state machine has three pieces:

- **`action init`** — sets the starting value of every `var`.
- **Actions** — each describes one transition. Inside an action:
  - `x'` means *"the value of `x` in the next state."* Every `var` must get a primed value (even if
    it didn't change: `status' = status`).
  - `all { g1, g2, x' = ..., y' = ... }` succeeds only if every guard (`g1`, `g2`) is true, and
    applies all primed assignments together.
  - `nondet v = S.oneOf()` lets Quint try **any** element `v` from finite set `S`.
- **`action step = any { ... }`** — at each step, Quint picks **any** enabled action.

First, pick small finite constants — just big enough for every interesting interaction (revotes,
ties, multi-round eliminations, impersonation):

```quint
  pure val CANDIDATES = ["A", "B", "C"]
  pure val VOTERS = Set("v1", "v2", "v3", "v4")
  pure val AUTH_MODES = Set("open", "email")
  pure val RANKINGS = Set(["A"], ["B"], ["C"], ["A", "B"], ["B", "C"], ["C", "A"], ...)
```

Here are three representative actions from `specs/runoff.qnt`. Notice how short `closePoll` and
`reopenPoll` are — just a guard and the next state:

```quint
  action closePoll: bool = all {
    status == "open",
    status' = "closed",
    eliminated' = Set(),
    finalized' = false,
    outcome' = Empty,
    // remaining vars unchanged (authMode' = authMode, ballots' = ballots, ...)
  }

  action reopenPoll: bool = all {
    status == "closed",
    status' = "open",
    eliminated' = Set(),
    finalized' = false,
    outcome' = Empty,
    // remaining vars unchanged
  }
```

And here is `submitVote` — the action that wires into LemmaScript's `*_valid` oracles and
`*_requires`/`*_ensures` checks:

```quint
  action submitVote(voter: str, verifiedEmail: str, ranking: List[str]): bool = {
    val acceptSet = canAcceptBallot_valid(status, authMode, voter, verifiedEmail, ranking, CANDIDATE_SET)
    all {
      acceptSet.size() > 0,
      nondet accepted = acceptSet.oneOf()       // ask the LemmaScript contract!
      if (accepted) {
        val idxSet = findVoter_valid(ballots, voter)
        all {
          idxSet.size() > 0,
          nondet idx = idxSet.oneOf()
          val entry = { voterId: voter, ranking: ranking }
          val nextBallots =
            if (idx >= 0) ballots.replaceAt(idx, entry) else ballots.append(entry)
          val upsertOk = upsertBallot_requires(ballots, voter, ranking) and
                         upsertBallot_ensures(ballots, voter, ranking, nextBallots)
          val badAuth = authMode == "email" and (verifiedEmail == "" or verifiedEmail != voter)
          all {
            ballots' = nextBallots,
            contractsOk' = (contractsOk and upsertOk),
            impersonationOccurred' = (impersonationOccurred or badAuth),
            // remaining vars unchanged
          }
        }
      } else all {
        // rejected (poll closed, unverified, or impersonation attempt): state unchanged
      },
    }
  }
```

Add `verifyVoter` (adds a voter to `verifiedVoters`) and `stepRunoff` (advances one elimination
round using `findMajorityWinner_valid` / `findLowestActive_valid`), and combine all five in `step`:

```quint
  action step = any {
    { nondet v = VOTERS.oneOf(); verifyVoter(v) },
    {
      nondet v = VOTERS.oneOf()
      nondet ve = verifiedVoters.union(Set("")).oneOf() // "" = unverified; another voter = impersonation!
      nondet r = RANKINGS.oneOf()
      submitVote(v, ve, r)
    },
    closePoll,
    stepRunoff,
    reopenPoll,
  }
```

Look at that `nondet ve = verifiedVoters.union(Set("")).oneOf()` line: with one expression, Quint
automatically explores legitimate votes (`ve == v`), unverified attempts (`ve == ""`), late votes
after `closePoll`, and cross-voter impersonation (`ve != v`).

---

## 5. Check the properties (and make sure the check is honest)

Once `RunoffSafety` and `step` are written, Quint gives you three ways to check your spec — plus
two sanity checks to make sure a green run isn't fooling you:

1. **Deterministic scenarios (`quint test`):** write readable regression tests right in the `.qnt`
   file using `init.then(...).expect(...)`:

   ```quint
   run tieThenReopenToWinnerTest = {
     initWithMode("open")
       .then(submitVote("v1", "", ["A"]))
       .then(submitVote("v2", "", ["C"]))
       .then(submitVote("v3", "", ["B", "C"]))
       .then(closePoll)
       .then(stepRunoff)
       .expect(finalized and RoundOutcome_is_tie(outcome))
       .then(reopenPoll)
       .then(submitVote("v1", "", ["A", "B"]))
       .then(submitVote("v2", "", ["A", "B"]))
       .then(closePoll)
       .then(stepRunoff)
       .expect(finalized and RoundOutcome_is_winner(outcome) and RoundOutcome_candidate(outcome) == "A")
   }
   ```

2. **Randomized simulation + `--witnesses` (`quint run`):** explores thousands of random histories
   looking for any state where `RunoffSafety` is false:

   ```sh
   quint run specs/runoff.qnt --main=runoff --backend=typescript \
     --invariant=RunoffSafety \
     --witnesses revoteWitness lateRejectedWitness multiRoundWinnerWitness \
                 reopenWitness impersonationRejectedWitness \
     --max-samples=1000 --max-steps=25
   ```

   **Sanity check #1 (`--witnesses`) checks your actions:** an invariant can pass with 0 violations
   simply because a typo in a guard prevented an interesting race from ever happening. Witnesses
   are reachability predicates (like `val impersonationRejectedWitness = impersonationRejectedCount >= 1`)
   that report how many traces hit each hazard. Check that none of them say `0` — `quint run` still
   exits successfully even when a witness is never reached.

3. **Exhaustive model checking (`lemmascript-quint verify`):** for a tighter finite module
   (`runoff_exhaustive`), TLC checks **100% of reachable states** instead of sampling:

   ```sh
   lemmascript-quint verify specs/runoff.qnt \
     --main=runoff_exhaustive --invariant=RunoffSafety --verifier=tlc
   ```

   In Runoff, `runoff_exhaustive` shrinks the domain from 4 voters / 8 rankings to **3 voters / 4
   rankings** and drops witness counters (and the `countVotesFor` equality in `WinnerSoundInv`) —
   TLC then explores all 3,555 distinct reachable states (114,290 transitions) in ~1.3s.

4. **Mutation-testing your spec (`lemmascript-quint mutate`):**

   ```sh
   lemmascript-quint mutate src/tally.ts \
     --spec=specs/runoff.qnt --main=runoff --invariant=RunoffSafety \
     --fn=canAcceptBallot,findVoter,findMajorityWinner,findLowestActive
   ```

   **Sanity check #2 (`mutate`) checks your invariants and contract wiring** — just like mutation
   testing for unit tests. Without editing `src/tally.ts`, `mutate` deletes one `//@ ensures`
   clause (or one conjunct of `canAcceptBallot`) at a time in a temp folder, regenerates
   `tally.contracts.qnt`, and re-runs Quint:
   - Delete `status === "open"` from `canAcceptBallot` → `canAcceptBallot_valid` now admits `true`
     on a closed poll, so a late vote slips in after `closePoll` (**killed in 10 states**).
   - Delete the email check → unverified voters get recorded (**killed in 8 states**, breaking
     `AuthInv`).
   - Delete completeness from `findVoter` → duplicate ballots slip in (**killed in 23 states**,
     breaking `OneVoterOneBallotInv`).

   If a clause *survives* (`RunoffSafety` still passes with that clause deleted), it tells you one
   of three things:
   - **Harmlessly redundant:** e.g., `findVoter`'s *"leftmost match"* clause survives because
     `OneVoterOneBallotInv` already ensures each voter appears at most once — there's never a second
     ballot to tie-break.
   - **A blind spot in your Quint model:** Quint never actually put that rule to the test. For
     example:
     - If `RANKINGS` only includes non-empty lists (`["A"]`, `["A", "B"]`, ...), deleting
       `ranking.length > 0` from `canAcceptBallot` survives — Quint never tried an empty ballot.
     - If you accidentally put `status == "open"` as a Quint guard on `submitVote` (instead of
       letting `canAcceptBallot` reject late votes), deleting `status === "open"` from
       `canAcceptBallot` survives — the guard disables `submitVote` whenever the poll is closed,
       so it never fires on a closed poll.
   - **Sampling missed it:** `mutate` defaults to randomized simulation (`--mode=simulate`), so a
     rare failure can slip past the sampled traces. Raise `--max-samples` to search more traces.
     For an exhaustive check of the smaller model, change `--main=runoff` to
     `--main=runoff_exhaustive` and add `--mode=verify --verifier=tlc`.

---

## 6. Replay Quint traces against your real TypeScript runtime

Everything so far checks the **model** (`specs/runoff.qnt`) against your **exported contracts**
(`tally.contracts.qnt`). One gap remains: `specs/runoff.qnt` is still a separate file from your
production `RunoffSession` class (`src/engine.ts`). To catch any drift between them, Quint has a
built-in `--mbt` flag:

```sh
quint run specs/runoff.qnt --mbt --n-traces 60 --max-steps 25 --out-itf trace_{seq}.itf.json
```

`quint run --mbt` writes language-agnostic `.itf.json` trace files. For every step, each state
records:

1. which action fired (`"init"`, `"submitVote"`, `"closePoll"`, ...),
2. every `nondet` pick made in that step (`v = "v1"`, `ve = ""`, `r = ["A", "B"]`), and
3. the resulting Quint state.

Because Quint is a CLI and can't import your TypeScript code, `lemmascript-quint/connect` gives you
a small zero-dependency TypeScript runner (`runQuintMBT`) that spawns `quint run --mbt`, decodes
ITF's JSON wrappers (`#bigint`, `#set`, `#map`) into native JS values, replays each trace step by
step against your real `RunoffSession`, and asserts exact state equality after every transition:

```ts
import { runQuintMBT } from "lemmascript-quint/connect";
import { RunoffSession } from "../src/engine.js";

await runQuintMBT({
  spec: "specs/runoff.qnt",
  main: "runoff",
  nTraces: 60,
  maxSteps: 25,
  invariant: "RunoffSafety",
  requiredActions: ["verifyVoter", "submitVote", "closePoll", "stepRunoff", "reopenPoll"],
  createDriver() {
    let session: RunoffSession;
    return {
      step(action, picks) {
        if (action === "init")        session = new RunoffSession(["A", "B", "C"], picks.mode);
        if (action === "verifyVoter") session.verifyVoter(picks.v);
        if (action === "submitVote")  session.submitVote(picks.v, picks.r, picks.ve ?? "");
        if (action === "closePoll")   session.closePoll();
        if (action === "stepRunoff")  session.stepRunoff();
        if (action === "reopenPoll")  session.reopenPoll();
      },
      getState() {
        return {
          authMode: session.authMode,
          verifiedVoters: new Set(session.verifiedVoters),
          status: session.status,
          ballots: session.ballots,
          eliminated: new Set(session.eliminated),
          finalized: session.finalized,
          outcome: session.outcome,
        };
      },
    };
  },
  extractSpecState(decoded) {
    // Keep only observable state (omit Quint-only ghost counters like revoteCount).
    return {
      authMode: decoded.authMode,
      verifiedVoters: decoded.verifiedVoters,
      status: decoded.status,
      ballots: decoded.ballots,
      eliminated: decoded.eliminated,
      finalized: decoded.finalized,
      outcome: normalizeOutcome(decoded.outcome),
    };
  },
});
```

If `RunoffSession.reopenPoll()` forgets to clear `eliminated`, or passes arguments to
`canAcceptBallot` in the wrong order, `runQuintMBT` fails on the exact step with the action,
`picks`, and spec-vs-implementation diff — and `requiredActions` fails if any action was never hit.

**One subtlety to keep in mind for `--mbt`:** Quint generates the traces *before* TypeScript
replays them, so notice the difference between two kinds of `nondet`:

- **External inputs** (`v`, `ve`, `r`, `mode`) come out of `picks` and get passed straight into
  your driver — TypeScript runs with the exact inputs Quint chose.
- **Internal decisions** (like `findLowestActive_valid` when two candidates tie for lowest votes)
  are computed independently by TypeScript during replay. If `findLowestActive`'s `//@ ensures`
  allowed *either* tied candidate, Quint could randomly eliminate `"B"` while TypeScript eliminates
  `"A"`, causing a false diff. Writing **uniquely-determining** LemmaScript contracts (e.g.,
  leftmost tie-break) keeps `*_valid` a 1-element set during normal replay so spec and code always
  agree — while `mutate` can still widen that set to test `RunoffSafety`.

---

## The loop

```sh
lsc check --backend=dafny src/tally.ts        # 1. prove the unbounded pure core
lemmascript-quint check src/tally.ts          # 2. emit & typecheck tally.contracts.qnt
quint test specs/runoff.qnt --main=runoff     # 3. run deterministic Quint scenarios
quint run  specs/runoff.qnt --main=runoff \
  --invariant=RunoffSafety --witnesses ...    # 4. simulate & check non-vacuity
lemmascript-quint verify specs/runoff.qnt \
  --main=runoff_exhaustive --invariant=RunoffSafety --verifier=tlc  # 5. exhaustive proof
lemmascript-quint mutate src/tally.ts ...     # 6. verify contracts pull their weight
npx tsx test/mbt.ts                           # 7. replay traces against real TS runtime
```

Four gotchas worth knowing up front:

- **Use `*_valid(...).oneOf()`, not the deterministic helper**, wherever you want contract
  weakening to be caught. Calling `canAcceptBallot(...)` directly passes `quint run`, but `mutate`
  won't be able to break `RunoffSafety` when you weaken its contract.
- **Always pair `--invariant` with `--witnesses` — and check the counts.** Zero violations means
  nothing if a witness reports `0` hits (`quint run` still exits successfully when a witness is
  never reached).
- **Keep exhaustive modules free of unbounded counters.** Counters like `revoteCount` create
  infinitely many distinct states in TLC; keep witness counters in the simulation module (`runoff`)
  and drop them in the exhaustive module (`runoff_exhaustive`).
- **Separate hazards into their own actions.** Just as `submitVote` and `closePoll` are separate
  actions in Runoff (so late votes race with closing), keep clocks, crashes, network drops, and
  background sweepers separate in distributed specs.
