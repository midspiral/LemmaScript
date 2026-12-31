import «nestedPush.def»

set_option velvet.semantics.termination "total"

namespace LS.nestedPush

prove_correct pushItem by
  velvet_vcgen [pushItem] with finish

end LS.nestedPush
