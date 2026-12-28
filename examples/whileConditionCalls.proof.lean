import «whileConditionCalls.def»

set_option velvet.semantics.termination "total"

namespace LS.whileConditionCalls

prove_correct small by
  velvet_vcgen [small] with finish [Pure.small]

prove_correct countSmall by
  velvet_vcgen [countSmall] with finish [Pure.small]

prove_correct countBounded by
  velvet_vcgen [countBounded] with finish [Pure.small]

prove_correct countWithCallback by
  velvet_vcgen [countWithCallback] with finish

end LS.whileConditionCalls
