import Velvet
import LemmaScript.Nullish

/-! Velvet-WP checked unwraps for `Option` and `Nullish`.
Imperative `method` `do`-blocks lift `checkedUnwrap` through `unwrapOption` /
`unwrapNullish`, so Velvet's WP discharges presence (`isSome` / `isValue`)
uniformly across control-flow joins and loops without Lean elaboration-time
`(by grind)` proofs or `Inhabited` requirements. Pure loop headers use the
total `optionGet!` / `nullishGet!` projections paired with `assertGadget`
well-formedness checks on `while` conditions. -/

open Std.WP

namespace LemmaScript

def unwrapOption {α : Type} (x : Option α) : Option α := x

@[spec]
theorem unwrapOption_spec {α : Type} (x : Option α) :
    Triple (unwrapOption x) (x.isSome = true) (fun v => x = some v) (fun _ => False) := by
  constructor
  intro h
  cases hx : x with
  | none => simp [hx] at h
  | some v => simp [unwrapOption, WP.wp, WP.wpTrans]

def unwrapNullish {α : Type} : Nullish α → Option α
  | .value v => some v
  | _ => none

@[spec]
theorem unwrapNullish_spec {α : Type} (x : Nullish α) :
    Triple (unwrapNullish x) (x.isValue = true) (fun v => x = .value v) (fun _ => False) := by
  constructor
  intro h
  cases hx : x with
  | undefined | null => simp [Nullish.isValue, hx] at h
  | value v => simp [unwrapNullish, WP.wp, WP.wpTrans]

def optionGet! {α : Type} [Inhabited α] : Option α → α
  | some v => v
  | none => default

@[simp, grind =]
theorem optionGet!_some {α : Type} [Inhabited α] (v : α) : optionGet! (some v) = v := rfl

def nullishGet! {α : Type} [Inhabited α] : Nullish α → α
  | .value v => v
  | _ => default

@[simp, grind =]
theorem nullishGet!_value {α : Type} [Inhabited α] (v : α) : nullishGet! (.value v) = v := rfl

end LemmaScript
