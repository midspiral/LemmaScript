import «objectDefaults.def»

set_option velvet.semantics.termination "total"

namespace LS.objectDefaults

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

prove_correct mapDefault by
  velvet_vcgen [mapDefault, checkedDefault] with finish

prove_correct mapDependentDefault by
  velvet_vcgen [mapDependentDefault] with
    (expose_names; tactic =>
      cases hfirst : map[first]? <;>
        cases hsecond : map[second]? <;>
        simp_all [Std.HashMap.get?_eq_getElem?, Std.HashMap.contains_eq_isSome_getElem?])

prove_correct mixedRecordDefaults by
  velvet_vcgen [mixedRecordDefaults] with finish [Pure.mixedRecordDefaults]

prove_correct numericMapDefaults by
  velvet_vcgen [numericMapDefaults] with finish

prove_correct stringMapNumericDefault by
  velvet_vcgen [stringMapNumericDefault] with finish [Pure.stringMapNumericDefault]

prove_correct selectedValue by
  velvet_vcgen [selectedValue] with finish [Pure.selectedValue]

prove_correct specSelectedValue by
  velvet_vcgen [specSelectedValue] with finish

end LS.objectDefaults
