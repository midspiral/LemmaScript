import «optionalLookup.def»

set_option velvet.semantics.termination "total"

namespace LS.optionalLookup

prove_correct optionalLookup by
  velvet_vcgen [optionalLookup] with finish [Pure.optionalLookup]

end LS.optionalLookup
