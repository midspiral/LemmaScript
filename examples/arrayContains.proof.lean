import «arrayContains.def»

set_option velvet.semantics.termination "total"

namespace LS.arrayContains

prove_correct arrayContains by
  velvet_vcgen [arrayContains] with finish

end LS.arrayContains
