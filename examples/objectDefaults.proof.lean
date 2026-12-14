import «objectDefaults.def»

set_option velvet.semantics.termination "total"

prove_correct readLimit by
  velvet_vcgen [readLimit] with finish [Pure.readLimit]

prove_correct nullableLimit by
  velvet_vcgen [nullableLimit] with
    (expose_names; tactic =>
      rcases options with ⟨limit⟩
      cases limit <;>
        simp_all [Pure.nullableLimit, Nullish.isNull, Nullish.isUndefined,
          Nullish.isValue, Nullish.get])

prove_correct dependentDefault by
  velvet_vcgen [dependentDefault] with finish [Pure.dependentDefault]

prove_correct checkedDefault by
  velvet_vcgen [checkedDefault] with finish

prove_correct lazyDefault by
  velvet_vcgen [lazyDefault, checkedDefault] with
    (expose_names; tactic =>
      rcases options with ⟨limit⟩
      cases limit <;>
        simp_all [Nullish.isNull, Nullish.isUndefined, Nullish.isValue, Nullish.get])

prove_correct lazyOptionalDefault by
  velvet_vcgen [lazyOptionalDefault, checkedDefault] with
    (expose_names; tactic =>
      rcases options with ⟨limit, next⟩
      cases limit <;> simp_all)

prove_correct checkedPresent by
  velvet_vcgen [checkedPresent, checkedDefault] with finish

prove_correct coalesceDefault by
  velvet_vcgen [coalesceDefault, checkedDefault] with
    (expose_names; tactic =>
      rcases options with ⟨limit, next⟩
      cases limit <;> simp_all)
