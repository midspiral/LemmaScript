import «unusedAccessors.def»
set_option velvet.semantics.termination "total"

prove_correct readCounter by
  velvet_vcgen [readCounter] with finish [Pure.readCounter]

prove_correct updateCounter by
  velvet_vcgen [updateCounter] with finish

prove_correct makeReading by
  velvet_vcgen [makeReading] with finish [Pure.makeReading]

prove_correct readConstructed by
  velvet_vcgen [readConstructed] with finish [Pure.readConstructed, Pure.makeReading]
