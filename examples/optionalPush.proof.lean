import «optionalPush.def»

set_option velvet.semantics.termination "total"

namespace LS.optionalPush

prove_correct readOnlyOpt by
  velvet_vcgen [readOnlyOpt] with finish

prove_correct pushOpt by
  velvet_vcgen [pushOpt] with finish

prove_correct pushNestedOpt by
  velvet_vcgen [pushNestedOpt] with finish

end LS.optionalPush
