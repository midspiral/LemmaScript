import Velvet

/-! Checked `Int → Nat` narrowing emitted by LemmaScript when a signed `Int`
expression flows into a declared `Nat` parameter in pure definitions or
specifications. The nonnegativity obligation `0 ≤ x` is discharged by `omega`
from enclosing dependent guards (`if _h : ...`, `∀ (_h : ...)`). -/

namespace LemmaScript

def checkedToNat (x : Int)
    (_h : 0 ≤ x := by
      first
      | omega
      | (try dsimp only [Nat.cast, NatCast.natCast] at *
         try simp only [Int.ofNat_eq_natCast] at *
         omega)) : Nat :=
  x.toNat

@[simp, grind =]
theorem checkedToNat_eq (x : Int) (h : 0 ≤ x) : checkedToNat x h = x.toNat := rfl

end LemmaScript
