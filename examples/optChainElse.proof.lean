import «optChainElse.def»

set_option velvet.semantics.termination "total"

namespace LS.optChainElse

prove_correct ternaryOptChainElse by
  velvet_vcgen [ternaryOptChainElse] with finish [Pure.ternaryOptChainElse]

prove_correct ifOptChainElse by
  velvet_vcgen [ifOptChainElse] with finish [Pure.ifOptChainElse]

end LS.optChainElse
