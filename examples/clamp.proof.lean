import «clamp.def»

set_option velvet.semantics.termination "total"

namespace LS.clamp

prove_correct clamp by
  velvet_vcgen [clamp] with finish

end LS.clamp
