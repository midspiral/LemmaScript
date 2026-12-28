import «crossFileNat.def»

set_option velvet.semantics.termination "total"

namespace LS.crossFileNat

prove_correct useNatHelpers by
  velvet_vcgen [useNatHelpers] with finish [Pure.useNatHelpers]

end LS.crossFileNat
