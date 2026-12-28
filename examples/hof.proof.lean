import «hof.def»

set_option velvet.semantics.termination "total"

namespace LS.hof

prove_correct doubleAll by
  velvet_vcgen [doubleAll] with finish [Pure.doubleAll]

end LS.hof
