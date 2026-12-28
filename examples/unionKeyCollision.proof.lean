import «unionKeyCollision.def»

set_option velvet.semantics.termination "total"

namespace LS.unionKeyCollision

prove_correct readFirst by
  velvet_vcgen [readFirst] with finish

prove_correct readSecond by
  velvet_vcgen [readSecond] with finish

prove_correct secondKeys by
  velvet_vcgen [secondKeys] with finish

prove_correct countSecond by
  velvet_vcgen [countSecond] with finish

prove_correct useKeys by
  velvet_vcgen [useKeys] with finish [Pure.useKeys, Pure.countSecond, Pure.secondKeys]

end LS.unionKeyCollision
