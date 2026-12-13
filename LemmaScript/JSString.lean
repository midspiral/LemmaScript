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

/-- Scalar character code access in the scalar model, for `0 ≤ i < s.length`.
    As with `JSString.index` and generated array indexing, the Lean definition
    uses a defaulted read; callers must establish the bounds of the supported
    source domain. -/
def charCodeAt (s : String) (i : Int) : Int :=
  ((s.toList[i.toNat]!).toNat : Int)

/-- Clamp an integer search position to `[0, s.length]`, matching JavaScript's
    position clamping for `String.prototype.indexOf` and related methods. -/
def searchPosition (s : String) (pos : Int) : Nat :=
  if pos < 0 then 0 else min s.length pos.toNat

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

/-- JS `String.indexOf(sub, pos)`: character index of first occurrence of `sub`
    at or after `pos` (clamped to `[0, s.length]`), or -1.
    An empty needle is found at the clamped position (`"abc".indexOf("", 10) === 3`). -/
def indexOfFrom (s : String) (sub : String) (pos : Int) : Int :=
  let start := searchPosition s pos
  match sub.toList with
  | [] => (start : Int)
  | _ :: _ => indexOf.go (s.toList.drop start) sub.toList start

/-- JS `String.slice(start, end)`: substring from character index `start`
    up to (but not including) `end`, normalizing negative indices relative
    to `s.length` (`max 0 (s.length + idx)`). -/
def slice (s : String) (start stop : Int) : String :=
  let len : Int := s.length
  let lo : Nat := (if start < 0 then max 0 (len + start) else min len start).toNat
  let hi : Nat := (if stop < 0 then max 0 (len + stop) else min len stop).toNat
  String.ofList ((s.toList.drop lo).take (hi - lo))

theorem searchPosition_le_length (s : String) (pos : Int) :
    searchPosition s pos ≤ s.length := by
  unfold searchPosition
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem searchPosition_eq_of_bounds (s : String) (pos : Int)
    (hlo : 0 ≤ pos) (hhi : pos ≤ ↑s.length) :
    (searchPosition s pos : Int) = pos := by
  unfold searchPosition
  split <;> omega

theorem charCodeAt_nonneg (s : String) (i : Int) :
    0 ≤ charCodeAt s i :=
  Int.natCast_nonneg _

theorem index_eq_iff_charCodeAt_eq (s t : String) (i j : Int) :
    index s i = index t j ↔ charCodeAt s i = charCodeAt t j := by
  simp only [index, charCodeAt, String.singleton_inj, Int.natCast_inj]
  constructor
  · intro h; rw [h]
  · intro h
    exact Char.ext (UInt32.toNat_inj.mp h)

private theorem go_bound (chars : List Char) (sub : List Char) (idx : Nat) :
    indexOf.go chars sub idx = -1 ∨
    (↑idx ≤ indexOf.go chars sub idx ∧
     indexOf.go chars sub idx + ↑sub.length ≤ ↑(idx + chars.length) ∧
     indexOf.go chars sub idx < ↑(idx + chars.length)) := by
  induction chars generalizing idx with
  | nil => simp [indexOf.go]
  | cons c cs ih =>
    simp only [indexOf.go]
    split
    · rename_i hpre
      have hlen : sub.length ≤ (c :: cs).length :=
        (List.isPrefixOf_iff_prefix.mp hpre).length_le
      right
      refine ⟨Int.le_refl _, ?_, ?_⟩
      · simp [List.length_cons] at hlen ⊢; omega
      · simp [List.length_cons]; omega
    · rcases ih (idx + 1) with h | ⟨hge, hle, hlt⟩
      · exact Or.inl h
      · right
        simp [Nat.add_right_comm] at hle hlt
        exact ⟨by omega, hle, hlt⟩

private theorem go_prefix (chars : List Char) (sub : List Char) (idx : Nat)
    (h : indexOf.go chars sub idx ≠ -1) :
    sub <+: chars.drop ((indexOf.go chars sub idx).toNat - idx) := by
  induction chars generalizing idx with
  | nil => simp [indexOf.go] at h
  | cons c cs ih =>
    simp only [indexOf.go] at h ⊢
    split at h
    · rename_i hpre
      simp only [hpre, ↓reduceIte, Int.toNat_natCast, Nat.sub_self, List.drop_zero]
      exact List.isPrefixOf_iff_prefix.mp hpre
    · rename_i hpre
      simp only [hpre, Bool.false_eq_true, ↓reduceIte]
      have hgb := go_bound cs sub (idx + 1)
      have hge : ↑(idx + 1) ≤ indexOf.go cs sub (idx + 1) := by omega
      have hstep : (indexOf.go cs sub (idx + 1)).toNat - idx =
          ((indexOf.go cs sub (idx + 1)).toNat - (idx + 1)) + 1 := by omega
      rw [hstep, List.drop_succ_cons]
      exact ih (idx + 1) h

theorem indexOfFrom_zero (s : String) (sub : String) :
    indexOfFrom s sub 0 = indexOf s sub := by
  unfold indexOfFrom indexOf searchPosition
  simp

theorem indexOfFrom_bounds (s : String) (sub : String) (pos : Int)
    (h : indexOfFrom s sub pos ≠ -1) :
    (searchPosition s pos : Int) ≤ indexOfFrom s sub pos ∧
    indexOfFrom s sub pos + ↑sub.length ≤ ↑s.length := by
  unfold indexOfFrom at *
  dsimp only at *
  have hsp : searchPosition s pos ≤ s.length := searchPosition_le_length s pos
  cases hsub : sub.toList with
  | nil =>
    have hsublen : sub.length = 0 := by
      rw [← String.length_toList, hsub]; rfl
    simp only [hsub] at h ⊢
    omega
  | cons c cs =>
    simp only [hsub] at h ⊢
    have hgb := go_bound (s.toList.drop (searchPosition s pos)) (c :: cs) (searchPosition s pos)
    have hlen : searchPosition s pos + (s.toList.drop (searchPosition s pos)).length = s.length := by
      simp only [List.length_drop, String.length_toList]; omega
    have hsublen : (c :: cs).length = sub.length := by
      rw [← hsub, String.length_toList]
    rw [hlen, hsublen] at hgb
    omega

theorem indexOfFrom_le_length (s : String) (sub : String) (pos : Int)
    (h : indexOfFrom s sub pos ≠ -1) :
    0 ≤ indexOfFrom s sub pos ∧ indexOfFrom s sub pos ≤ ↑s.length := by
  have ⟨hlo, hhi⟩ := indexOfFrom_bounds s sub pos h
  omega

theorem indexOfFrom_lt_length (s : String) (sub : String) (pos : Int)
    (h : indexOfFrom s sub pos ≠ -1)
    (hsub : sub.toList ≠ [] := by decide) :
    (searchPosition s pos : Int) ≤ indexOfFrom s sub pos ∧
    indexOfFrom s sub pos < ↑s.length := by
  have ⟨hlo, hhi⟩ := indexOfFrom_bounds s sub pos h
  have hsubpos : 0 < sub.length := by
    rw [← String.length_toList]
    cases hlist : sub.toList with
    | nil => exact absurd hlist hsub
    | cons _ _ => simp
  omega

theorem indexOfFrom_ge_from (s : String) (sub : String) (pos : Int)
    (hpos : pos ≤ ↑s.length) (h : indexOfFrom s sub pos ≠ -1) :
    pos ≤ indexOfFrom s sub pos := by
  have ⟨hlo, _⟩ := indexOfFrom_bounds s sub pos h
  unfold searchPosition at hlo
  split at hlo <;> omega

theorem indexOfFrom_slice (s : String) (sub : String) (pos : Int)
    (h : indexOfFrom s sub pos ≠ -1) :
    slice s (indexOfFrom s sub pos) (indexOfFrom s sub pos + ↑sub.length) = sub := by
  have ⟨hlo, hhi⟩ := indexOfFrom_bounds s sub pos h
  generalize hr : indexOfFrom s sub pos = r at h hlo hhi ⊢
  have hr_nonneg : 0 ≤ r := by omega
  have hlo_norm : (if r < 0 then max 0 ((s.length : Int) + r) else min (s.length : Int) r).toNat = r.toNat := by
    omega
  have hhi_norm : (if r + ↑sub.length < 0 then max 0 ((s.length : Int) + (r + ↑sub.length))
      else min (s.length : Int) (r + ↑sub.length)).toNat = r.toNat + sub.length := by
    omega
  unfold slice
  dsimp only
  rw [hlo_norm, hhi_norm, Nat.add_sub_cancel_left]
  cases hsub : sub.toList with
  | nil =>
    have hsublen : sub.length = 0 := by rw [← String.length_toList, hsub]; rfl
    rw [hsublen, List.take_zero, ← hsub, String.ofList_toList]
  | cons c cs =>
    have hr_eq : r = indexOf.go (s.toList.drop (searchPosition s pos)) (c :: cs) (searchPosition s pos) := by
      rw [← hr]; unfold indexOfFrom; simp only [hsub]
    have hgo : indexOf.go (s.toList.drop (searchPosition s pos)) (c :: cs) (searchPosition s pos) ≠ -1 := by
      rw [← hr_eq]; exact h
    have hpre := go_prefix (s.toList.drop (searchPosition s pos)) (c :: cs) (searchPosition s pos) hgo
    rw [← hr_eq] at hpre
    rw [List.drop_drop] at hpre
    have hadd : searchPosition s pos + (r.toNat - searchPosition s pos) = r.toNat := by omega
    rw [hadd] at hpre
    rcases hpre with ⟨rest, hrest⟩
    have hsublen : sub.length = (c :: cs).length := by rw [← hsub, String.length_toList]
    rw [← hrest, hsublen, List.take_left, ← hsub, String.ofList_toList]

theorem indexOfFrom_charCodeAt (s : String) (sub : String) (pos : Int)
    (h : indexOfFrom s sub pos ≠ -1)
    (hsub : sub.toList ≠ [] := by decide) :
    charCodeAt s (indexOfFrom s sub pos) = charCodeAt sub 0 := by
  have hslice := indexOfFrom_slice s sub pos h
  have ⟨hlo, hhi⟩ := indexOfFrom_bounds s sub pos h
  generalize hr : indexOfFrom s sub pos = r at hslice hlo hhi ⊢
  cases hlist : sub.toList with
  | nil => exact absurd hlist hsub
  | cons c cs =>
    have hsublen : sub.length = cs.length + 1 := by
      rw [← String.length_toList, hlist]; rfl
    have hr_lt : r.toNat < s.toList.length := by
      rw [String.length_toList]; omega
    have htoList := congrArg String.toList hslice
    unfold slice at htoList
    dsimp only at htoList
    have hlo_norm : (if r < 0 then max 0 ((s.length : Int) + r) else min (s.length : Int) r).toNat = r.toNat := by
      omega
    have hhi_norm : (if r + ↑sub.length < 0 then max 0 ((s.length : Int) + (r + ↑sub.length))
        else min (s.length : Int) (r + ↑sub.length)).toNat = r.toNat + sub.length := by
      omega
    rw [hlo_norm, hhi_norm, Nat.add_sub_cancel_left, String.toList_ofList, hlist, hsublen] at htoList
    rw [List.drop_eq_getElem_cons hr_lt, List.take_succ_cons] at htoList
    have hhead : s.toList[r.toNat] = c := (List.cons.inj htoList).1
    unfold charCodeAt
    rw [getElem!_pos s.toList r.toNat hr_lt, hhead, Int.toNat_zero, hlist]
    simp

theorem indexOfFrom_eq_neg_one_or_bounds (s : String) (sub : String) (pos : Int) :
    indexOfFrom s sub pos = -1 ∨
    ((searchPosition s pos : Int) ≤ indexOfFrom s sub pos ∧
     indexOfFrom s sub pos + ↑sub.length ≤ ↑s.length) := by
  by_cases h : indexOfFrom s sub pos = -1
  · exact Or.inl h
  · exact Or.inr (indexOfFrom_bounds s sub pos h)

theorem indexOf_le_length (s : String) (sub : String) (h : indexOf s sub ≠ -1) :
    0 ≤ indexOf s sub ∧ indexOf s sub ≤ ↑s.length := by
  rw [← indexOfFrom_zero] at h ⊢
  exact indexOfFrom_le_length s sub 0 h

theorem indexOf_lt_length (s : String) (sub : String) (h : indexOf s sub ≠ -1)
    (hsub : sub.toList ≠ [] := by decide) :
    0 ≤ indexOf s sub ∧ indexOf s sub < ↑s.length := by
  rw [← indexOfFrom_zero] at h ⊢
  have ⟨hlo, hlt⟩ := indexOfFrom_lt_length s sub 0 h hsub
  have hsp : (searchPosition s 0 : Int) = 0 := by simp [searchPosition]
  omega

theorem indexOf_slice (s : String) (sub : String) (h : indexOf s sub ≠ -1) :
    slice s (indexOf s sub) (indexOf s sub + ↑sub.length) = sub := by
  rw [← indexOfFrom_zero] at h ⊢
  exact indexOfFrom_slice s sub 0 h

end JSString
