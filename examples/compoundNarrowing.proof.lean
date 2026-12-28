import «compoundNarrowing.def»

set_option velvet.semantics.termination "total"

namespace LS.compoundNarrowing

prove_correct bothEqual by
  velvet_vcgen [bothEqual] with finish [Pure.bothEqual]

prove_correct hasMatch by
  velvet_vcgen [hasMatch] with finish

prove_correct unionBoolField by
  velvet_vcgen [unionBoolField] with (tactic => rfl)

prove_correct allowed by
  velvet_vcgen [allowed] with (tactic => simp only [Pure.allowed]; grind)

prove_correct pickMixed by
  velvet_vcgen [pickMixed] with finish [Pure.pickMixed]

end LS.compoundNarrowing
