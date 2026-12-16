import «whileConditionCalls.def»

set_option velvet.semantics.termination "total"

private theorem slice_unit_length (s : String) (e : Int) (hlo : 0 ≤ e) (hhi : e < s.length) :
    (JSString.slice s e (e + 1)).length = 1 := by
  unfold JSString.slice
  simp only [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  omega

prove_correct small by
  velvet_vcgen [small] with finish [Pure.small]

prove_correct countPure by
  velvet_vcgen [countPure] with finish [Pure.small]

prove_correct isA by
  velvet_vcgen [isA] with finish [Pure.isA]

prove_correct scanPureA by
  velvet_vcgen [scanPureA] with finish [Pure.isA]

prove_correct isSmallNonNeg by
  velvet_vcgen [isSmallNonNeg] with finish [Pure.isSmallNonNeg]

prove_correct countPureRequires by
  velvet_vcgen [countPureRequires] with finish

prove_correct isCharA by
  velvet_vcgen [isCharA] with finish [Pure.isCharA]

prove_correct scanCheckedA by
  velvet_vcgen [scanCheckedA] with (expose_names; try finish)
  · exact slice_unit_length s e (by grind) (by grind)

prove_correct stepNeeded by
  velvet_vcgen [stepNeeded] with finish

prove_correct countImpure by
  velvet_vcgen [countImpure] with finish

prove_correct countShadowedCallback by
  velvet_vcgen [countShadowedCallback] with finish

prove_correct fallbackEmpty by
  velvet_vcgen [fallbackEmpty] with finish

private theorem string_length_eq_zero_iff (s : String) : s.length = 0 ↔ s = "" := by
  rw [← String.length_toList, List.length_eq_zero_iff]
  constructor
  · intro h
    rw [← String.ofList_toList (s := s), h]
  · rintro rfl
    rfl

prove_correct guardedStringFallback by
  velvet_vcgen [guardedStringFallback] with finish [string_length_eq_zero_iff]

prove_correct fallbackNullish by
  velvet_vcgen [fallbackNullish] with finish

prove_correct guardedNullishFallback by
  velvet_vcgen [guardedNullishFallback] with
    (expose_names; tactic =>
      cases x <;> simp [Nullish.isValue, Nullish.isNull, Nullish.isUndefined, Nullish.get] at * <;> grind)

prove_correct keepWithAssert by
  velvet_vcgen [keepWithAssert] with finish

prove_correct countAssertHelper by
  velvet_vcgen [countAssertHelper] with finish

prove_correct lettersMethod by
  velvet_vcgen [lettersMethod] with
    (expose_names; tactic =>
      have ha : ("a" : String).length = 1 := by decide
      have he : ("" : String).length = 0 := by decide
      simp_all)

prove_correct countMethodLength by
  velvet_vcgen [countMethodLength] with finish

prove_correct loopArrayOrString by
  velvet_vcgen [loopArrayOrString] with
    (expose_names; tactic => cases x <;> simp_all; try omega)
