import «arraySum.def»

set_option velvet.semantics.termination "total"

namespace LS.arraySum

prove_correct arraySum by
  velvet_vcgen [arraySum] with finish

end LS.arraySum
