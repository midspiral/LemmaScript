import «isSorted.def»

set_option velvet.semantics.termination "total"

namespace LS.isSorted

prove_correct isSorted by
  velvet_vcgen [isSorted] with finish

end LS.isSorted
