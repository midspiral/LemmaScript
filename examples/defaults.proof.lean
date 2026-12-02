import «defaults.def»

set_option velvet.semantics.termination "total"

prove_correct defaultParamUndefined by
  velvet_vcgen [defaultParamUndefined] with
    (tactic => simp [Pure.defaultParamUndefined, Pure.withDefault])

prove_correct defaultParamOmitted by
  velvet_vcgen [defaultParamOmitted] with
    (tactic => simp [Pure.defaultParamOmitted, Pure.withDefault])

prove_correct defaultParamProvided by
  velvet_vcgen [defaultParamProvided] with
    (tactic => simp [Pure.defaultParamProvided, Pure.withDefault])

prove_correct scaleDefaults by
  velvet_vcgen [scaleDefaults] with
    (tactic => simp [Pure.scaleDefaults, Pure.scale])

prove_correct scalePartial by
  velvet_vcgen [scalePartial] with
    (tactic => simp [Pure.scalePartial, Pure.scale])

prove_correct chainedDefaultOmitted by
  velvet_vcgen [chainedDefaultOmitted] with
    (tactic => simp [Pure.chainedDefaultOmitted, Pure.chainedDefault])

prove_correct chainedDefaultFirstProvided by
  velvet_vcgen [chainedDefaultFirstProvided] with
    (tactic => simp [Pure.chainedDefaultFirstProvided, Pure.chainedDefault])

prove_correct nullParamPreserved by
  velvet_vcgen [nullParamPreserved] with
    (tactic => simp [Pure.nullParamPreserved, Pure.keepNullParam, Nullish.isUndefined])

prove_correct undefParamReplaced by
  velvet_vcgen [undefParamReplaced] with
    (tactic => simp [Pure.undefParamReplaced, Pure.keepNullParam, Nullish.isUndefined])

prove_correct mutatedDefaultParam by
  velvet_vcgen [mutatedDefaultParam] with
    (expose_names; tactic => cases x <;> simp_all)

prove_correct destructuredParam by
  velvet_vcgen [destructuredParam] with
    (expose_names; tactic => cases limit <;> simp_all [Pure.destructuredParam])

prove_correct readLimit by
  velvet_vcgen [readLimit] with
    (expose_names; tactic => cases h : c.limit <;> simp_all [Pure.readLimit])

prove_correct readNullishLimit by
  velvet_vcgen [readNullishLimit] with
    (expose_names; tactic =>
      cases h : c.limit <;>
        simp_all [Pure.readNullishLimit, Nullish.isUndefined, Nullish.isNull])

prove_correct readChainedProps by
  velvet_vcgen [readChainedProps] with
    (expose_names; tactic =>
      cases ha : c.a <;> cases hb : c.b <;> simp_all [Pure.readChainedProps])

prove_correct readFirstDefault by
  velvet_vcgen [readFirstDefault] with
    (expose_names; tactic => simp_all [Pure.readFirstDefault])

prove_correct readOptElemDefault by
  velvet_vcgen [readOptElemDefault] with
    (expose_names; tactic =>
      simp_all [Pure.readOptElemDefault]
      try (intro hlt; cases xs[0] <;> simp_all))

prove_correct readNullableElemDefault by
  velvet_vcgen [readNullableElemDefault] with
    (expose_names; tactic => simp_all [Pure.readNullableElemDefault])

prove_correct readNullishElemDefault by
  velvet_vcgen [readNullishElemDefault] with
    (expose_names; tactic =>
      simp_all [Pure.readNullishElemDefault]
      try (intro hlt; cases xs[0] <;> simp_all [Nullish.isUndefined, Nullish.isNull]))

prove_correct readTupleDefault by
  velvet_vcgen [readTupleDefault] with
    (expose_names; tactic =>
      cases a <;> cases b <;>
        simp_all [Pure.readTupleDefault, Nullish.isUndefined, Nullish.isNull])
