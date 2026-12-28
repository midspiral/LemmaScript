import «preludeCollision.def»

set_option velvet.semantics.termination "total"

namespace LS.preludeCollision

prove_correct id by
  velvet_vcgen [id] with finish [Pure.id]

prove_correct min by
  velvet_vcgen [min] with finish [Pure.min]

prove_correct max by
  velvet_vcgen [max] with finish [Pure.max]

prove_correct pure by
  velvet_vcgen [pure] with finish [Pure.pure]

prove_correct get by
  velvet_vcgen [get] with finish [Pure.get]

prove_correct clampPure by
  velvet_vcgen [clampPure] with finish [Pure.clampPure, Pure.max, Pure.min]

prove_correct clampImpure by
  velvet_vcgen [clampImpure] with finish

prove_correct noop by
  velvet_vcgen [noop] with finish

end LS.preludeCollision
