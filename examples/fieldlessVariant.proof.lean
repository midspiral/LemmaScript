import «fieldlessVariant.def»

set_option velvet.semantics.termination "total"

namespace LS.fieldlessVariant

prove_correct isEmpty by
  velvet_vcgen [isEmpty] with finish [Pure.isEmpty]

prove_correct isCircle by
  velvet_vcgen [isCircle] with finish [Pure.isCircle]

prove_correct enabledEmpty by
  velvet_vcgen [enabledEmpty] with finish [Pure.enabledEmpty]

end LS.fieldlessVariant
