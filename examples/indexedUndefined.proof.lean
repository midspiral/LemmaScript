import «indexedUndefined.def»

set_option velvet.semantics.termination "total"

prove_correct valueAt by
  velvet_vcgen [valueAt] with finish [Pure.valueAt]

prove_correct isEmpty by
  velvet_vcgen [isEmpty] with finish [Pure.isEmpty]

prove_correct hasSlot by
  velvet_vcgen [hasSlot] with finish [Pure.hasSlot]
