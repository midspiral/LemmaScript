import «crossFileOverloads.def»

set_option velvet.semantics.termination "total"

namespace LS.crossFileOverloads

prove_correct useOverloads by
  velvet_vcgen [useOverloads] with
    (tactic => simp [Pure.useOverloads, echo_overload1_spec, echo_overload2_spec]; decide)

prove_correct preserveId by
  velvet_vcgen [preserveId] with finish [Pure.preserveId]

end LS.crossFileOverloads
