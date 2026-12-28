import «discriminantTrailing.def»

set_option velvet.semantics.termination "total"

namespace LS.discriminantTrailing

prove_correct tally by
  intro s
  cases s <;> velvet_vcgen [tally] with finish

end LS.discriminantTrailing
