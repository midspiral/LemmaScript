import «crossFileNat.def»

set_option velvet.semantics.termination "total"

prove_correct useNatHelpers by
  velvet_vcgen [useNatHelpers] with finish [Pure.useNatHelpers]
