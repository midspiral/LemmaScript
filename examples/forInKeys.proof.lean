import «forInKeys.def»

set_option velvet.semantics.termination "total"

private theorem contains_key (r : Std.HashMap String Int) (i : Nat) (h : i < r.keys.length) :
    r.contains (r.keys.toArray[i]!) = true := by
  rw [getElem!_pos r.keys.toArray i (by simpa using h), List.getElem_toArray,
    Std.HashMap.contains_iff_mem]
  exact Std.HashMap.mem_keys.mp (List.getElem_mem h)

prove_correct countKeys by
  velvet_vcgen [countKeys] with finish

prove_correct joinKeys by
  velvet_vcgen [joinKeys] with (expose_names; try finish)
  · intro h
    have hk : _k_idx = 0 := by grind
    subst hk
    rw [invariant_2 rfl]; decide
  · have hk : _k_idx = 1 := by grind
    subst hk
    rw [invariant_3 rfl, require_1]; decide

prove_correct hasKeys by
  velvet_vcgen [hasKeys] with (expose_names; try finish)
  all_goals exact contains_key r _k_idx (by grind)

prove_correct markedLength by
  velvet_vcgen [markedLength] with finish
