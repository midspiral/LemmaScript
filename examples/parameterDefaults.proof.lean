import «parameterDefaults.def»

set_option velvet.semantics.termination "total"

prove_correct basic by
  velvet_vcgen [basic] with finish [Pure.basic]

prove_correct callDefaults by
  velvet_vcgen [callDefaults] with finish [Pure.callDefaults, Pure.basic]

prove_correct dependent by
  velvet_vcgen [dependent] with finish [Pure.dependent]

prove_correct nullable by
  velvet_vcgen [nullable] with
    (expose_names; tactic =>
      cases x <;>
        simp_all [Pure.nullable, Nullish.isNull, Nullish.isUndefined])

prove_correct objectDefault by
  velvet_vcgen [objectDefault] with finish [Pure.objectDefault]

prove_correct checked by
  velvet_vcgen [checked] with finish

prove_correct lazy by
  velvet_vcgen [lazy, checked] with
    (expose_names; tactic => cases y <;> cases x <;> simp_all)

prove_correct reassigned by
  velvet_vcgen [reassigned] with finish

prove_correct annotated by
  velvet_vcgen [annotated] with finish [Pure.annotated]

prove_correct stillOptional by
  velvet_vcgen [stillOptional] with finish [Pure.stillOptional]

prove_correct beforeRequired by
  velvet_vcgen [beforeRequired] with finish [Pure.beforeRequired]

prove_correct hygiene by
  velvet_vcgen [hygiene] with finish
