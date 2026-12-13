import «crossFileSpecHelper.def»

set_option velvet.semantics.termination "total"

prove_correct bumpTwice by
  velvet_vcgen [bumpTwice] with
    (expose_names; have h1 := bump_spec n require_1; have h2 := bump_spec (bump n); finish [Pure.bumpTwice, Pure.isPos])

prove_correct bumpTwicePos by
  velvet_vcgen [bumpTwicePos] with
    (expose_names; have h1 := bump_spec n require_1; have h2 := bump_spec (bump n); finish [Pure.bumpTwicePos, Pure.isPos])

prove_correct checkTwice by
  velvet_vcgen [checkTwice] with finish [Pure.checkTwice, Pure.double]
