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
