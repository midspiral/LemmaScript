import «clampAll.def»

set_option velvet.semantics.termination "total"

namespace LS.clampAll

prove_correct clampElement by
  velvet_vcgen [clampElement] with finish

prove_correct clampAll by
  velvet_vcgen [clampAll] with finish

end LS.clampAll
