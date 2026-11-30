/-
  JSString — Lean definitions matching JavaScript string semantics (ASCII).
  Used by LemmaScript-generated code.
-/

namespace JSString

/-- String element access in the scalar model, for `0 ≤ i < s.length`.
    As with generated array indexing, the Lean definition uses a defaulted
    read; callers must establish the bounds of the supported source domain. -/
def index (s : String) (i : Int) : String :=
  String.singleton (s.toList[i.toNat]!)

/-- JS `String.indexOf(sub)`: character index of first occurrence, or -1.
    An empty needle is found at index 0 even in an empty string (`"".indexOf("") === 0`). -/
def indexOf (s : String) (sub : String) : Int :=
  match sub.toList with
  | [] => 0
  | _ :: _ => go s.toList sub.toList 0
where
  go : List Char → List Char → Nat → Int
  | [], _, _ => -1
  | c :: cs, sub, idx =>
    if sub.isPrefixOf (c :: cs) then (idx : Int)
    else go cs sub (idx + 1)

/-- JS `String.slice(start, end)`: substring from character index `start`
    up to (but not including) `end`, normalizing negative indices relative
    to `s.length` (`max 0 (s.length + idx)`). -/
def slice (s : String) (start stop : Int) : String :=
  let len : Int := s.length
  let lo : Nat := (if start < 0 then max 0 (len + start) else min len start).toNat
  let hi : Nat := (if stop < 0 then max 0 (len + stop) else min len stop).toNat
  String.ofList ((s.toList.drop lo).take (hi - lo))

private theorem go_bound (chars : List Char) (sub : List Char) (idx : Nat) :
    indexOf.go chars sub idx = -1 ∨
    (0 ≤ indexOf.go chars sub idx ∧ indexOf.go chars sub idx < ↑(idx + chars.length)) := by
  induction chars generalizing idx with
  | nil => simp [indexOf.go]
  | cons c cs ih =>
    simp only [indexOf.go]
    split
    · right; exact ⟨Int.natCast_nonneg idx, by simp [List.length_cons]; omega⟩
    · have := ih (idx + 1)
      simp [Nat.add_right_comm] at this
      exact this

theorem indexOf_le_length (s : String) (sub : String) (h : indexOf s sub ≠ -1) :
    0 ≤ indexOf s sub ∧ indexOf s sub ≤ ↑s.length := by
  unfold indexOf at *
  cases hsub : sub.toList with
  | nil =>
    dsimp only
    exact ⟨by omega, Int.natCast_nonneg _⟩
  | cons c cs =>
    simp only [hsub] at h ⊢
    have := go_bound s.toList (c :: cs) 0
    simp only [Nat.zero_add, String.length_toList] at this
    omega

theorem indexOf_lt_length (s : String) (sub : String) (h : indexOf s sub ≠ -1)
    (hsub : sub.toList ≠ [] := by decide) :
    0 ≤ indexOf s sub ∧ indexOf s sub < ↑s.length := by
  unfold indexOf at *
  cases hlist : sub.toList with
  | nil => exact absurd hlist hsub
  | cons c cs =>
    simp only [hlist] at h ⊢
    have := go_bound s.toList (c :: cs) 0
    simp only [Nat.zero_add, String.length_toList] at this
    omega

end JSString
