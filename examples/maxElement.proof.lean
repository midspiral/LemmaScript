import «maxElement.def»

set_option velvet.semantics.termination "total"

namespace LS.maxElement

prove_correct maxElement by
  velvet_vcgen [maxElement] with finish

end LS.maxElement
