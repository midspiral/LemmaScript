import «unionKeyCollision.def»

set_option velvet.semantics.termination "total"

prove_correct readFirst by
  velvet_vcgen [readFirst] with finish

prove_correct readSecond by
  velvet_vcgen [readSecond] with finish
