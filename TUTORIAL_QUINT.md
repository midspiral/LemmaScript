# Adding Quint to a LemmaScript App

A self-contained introduction to [Quint](https://quint-lang.org/) and
[`lemmascript-quint`](https://github.com/midspiral/lemmascript-quint) for someone who already
knows LemmaScript. We'll use [`runoff-lemmascript`](https://github.com/midspiral/runoff-lemmascript)
(a ranked-choice Instant-Runoff Voting poll app, live at
[runoff.lemmascript.app](https://runoff.lemmascript.app/)) as the running example.

---

## 1. Start with the system properties LemmaScript can't state

Suppose you've already followed [TUTORIAL_GREENFIELD.md](TUTORIAL_GREENFIELD.md) and verified
your pure core in LemmaScript. In Runoff, `src/tally.ts` proves single-call theorems for **all**
ballot counts $N \ge 0$ and candidate counts $C \ge 0$:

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

- **LemmaScript** proves a *single call* for **all input sizes** ($N \ge 0$).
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

  // 2. Open polls never carry stale eliminations; a winner is closed, uneliminated, and majority
  val WinnerSoundInv =
    RoundOutcome_is_winner(outcome) implies (
      finalized and
      status == "closed" and
      not(RoundOutcome_candidate(outcome).in(eliminated)) and
      isMajority(RoundOutcome_votes(outcome), RoundOutcome_activeVotes(outcome))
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

## 5. Check the properties (three ways Quint runs)

Once `RunoffSafety` and `step` are written, Quint gives you three complementary checks:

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

2. **Randomized simulation + witnesses (`quint run`):** explores thousands of random histories
   looking for any state where `RunoffSafety` is false:

   ```sh
   quint run specs/runoff.qnt --main=runoff --backend=typescript \
     --invariant=RunoffSafety \
     --witnesses revoteWitness lateRejectedWitness multiRoundWinnerWitness \
                 reopenWitness impersonationRejectedWitness \
     --max-samples=1000 --max-steps=25
   ```

   **Why `--witnesses`?** An invariant can pass with 0 violations simply because a typo in a guard
   prevented an interesting race from ever happening. Witnesses are reachability predicates (like
   `val impersonationRejectedWitness = impersonationRejectedCount >= 1`) that confirm Quint
   actually hit every hazard you care about.

3. **Exhaustive model checking (`lemmascript-quint verify`):** for a tighter finite module
   (`runoff_exhaustive` — dropping witness counters so states deduplicate cleanly), TLC checks
   **100% of reachable states** instead of sampling:

   ```sh
   lemmascript-quint verify specs/runoff.qnt \
     --main=runoff_exhaustive --invariant=RunoffSafety --verifier=tlc
   ```

   In Runoff, TLC explores all 3,555 distinct reachable states (114,290 transitions) in ~1.3s.

---

## 6. Close the two seams back to TypeScript

A passing Quint spec still leaves two honest questions. `lemmascript-quint` answers both:

### Seam 1: Are my LemmaScript contracts strong enough to uphold `RunoffSafety`?

```sh
lemmascript-quint mutate src/tally.ts \
  --spec=specs/runoff.qnt --main=runoff --invariant=RunoffSafety \
  --fn=canAcceptBallot,findVoter,findMajorityWinner,findLowestActive
```

Without editing `src/tally.ts`, `mutate` drops one `//@ ensures` clause (or one conjunct of a
boolean guard like `canAcceptBallot`) at a time, re-emits `tally.contracts.qnt` in a temp folder,
and re-runs Quint:

- Drop `status === "open"` from `canAcceptBallot` → **killed in 10 states** (a vote sneaks in after
  `closePoll`).
- Drop the email check from `canAcceptBallot` → **killed in 8 states** (breaks `AuthInv`).
- Drop completeness from `findVoter` → **killed in 23 states** (breaks `OneVoterOneBallotInv`).

If a clause *survives*, it tells you either that something else masks it or that your Quint
invariant doesn't actually test what you thought it tested.

### Seam 2: Does my real TypeScript runtime actually obey the Quint spec?

`specs/runoff.qnt` is still a model; your app runs a stateful class (`RunoffSession` in
`src/engine.ts`) that calls `src/tally.ts`. To check they haven't drifted apart, write a small
model-based test (`test/mbt.ts`) using `lemmascript-quint/connect`:

```ts
import { runQuintMBT } from "lemmascript-quint/connect";

await runQuintMBT({
  spec: "specs/runoff.qnt",
  main: "runoff",
  nTraces: 60,
  maxSteps: 25,
  invariant: "RunoffSafety",
  requiredActions: ["verifyVoter", "submitVote", "closePoll", "stepRunoff", "reopenPoll"],
  createDriver: () => ({
    step(action, picks) { /* call the matching method on your real RunoffSession */ },
    getState() { /* return { status, authMode, ballots, eliminated, finalized, outcome } */ },
  }),
  extractSpecState(decoded) { /* pick those same fields from Quint's state (omit ghost counters) */ },
});
```

`runQuintMBT` runs `quint run --mbt`, replays every trace step by step against your real
`RunoffSession`, asserts exact state equality after every step (1,560 steps in Runoff), and fails
if any action in `requiredActions` was never exercised.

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
- **Always pair `--invariant` with `--witnesses`.** Zero violations means nothing if an overly
  strict guard kept the bad scenario from ever being attempted.
- **Keep exhaustive modules free of unbounded counters.** Counters like `revoteCount` create
  infinitely many distinct states in TLC; keep witness counters in the simulation module (`runoff`)
  and drop them in the exhaustive module (`runoff_exhaustive`).
- **Separate hazards into their own actions.** Just as `submitVote` and `closePoll` are separate
  actions in Runoff (so late votes race with closing), keep clocks, crashes, network drops, and
  background sweepers separate in distributed specs.
