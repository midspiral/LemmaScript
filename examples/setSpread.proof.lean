import «setSpread.def»

set_option velvet.semantics.termination "total"

prove_correct distinctSample by
  velvet_vcgen [distinctSample] with expose_names
  all_goals decide
