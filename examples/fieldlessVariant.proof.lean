import «fieldlessVariant.def»

set_option velvet.semantics.termination "total"

prove_correct isEmpty by
  velvet_vcgen [isEmpty] with finish [Pure.isEmpty]

prove_correct isCircle by
  velvet_vcgen [isCircle] with finish [Pure.isCircle]

prove_correct enabledEmpty by
  velvet_vcgen [enabledEmpty] with finish [Pure.enabledEmpty]
