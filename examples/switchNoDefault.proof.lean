import «switchNoDefault.def»

set_option velvet.semantics.termination "total"

namespace LS.switchNoDefault

prove_correct findCloseParen by
  velvet_vcgen [findCloseParen] with finish

prove_correct applyNonExhaustiveMode by
  velvet_vcgen [applyNonExhaustiveMode] with finish

prove_correct modeDelta by
  velvet_vcgen [modeDelta] with finish

end LS.switchNoDefault
