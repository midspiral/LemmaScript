import «linearSearch.def»

set_option velvet.semantics.termination "total"

namespace LS.linearSearch

prove_correct linearSearch by
  velvet_vcgen [linearSearch] with finish

end LS.linearSearch
