import «indexedPathNarrowing.def»

set_option velvet.semantics.termination "total"

namespace LS.indexedPathNarrowing

prove_correct firstVersion by
  velvet_vcgen [firstVersion] with finish [Pure.firstVersion]

prove_correct versions by
  velvet_vcgen [versions] with finish [Pure.versions]

prove_correct allVersionsNonEmpty by
  velvet_vcgen [allVersionsNonEmpty] with finish

prove_correct lookupVersion by
  velvet_vcgen [lookupVersion] with finish [Pure.lookupVersion]

prove_correct requireMapVersion by
  velvet_vcgen [requireMapVersion] with finish [Pure.requireMapVersion]

end LS.indexedPathNarrowing
