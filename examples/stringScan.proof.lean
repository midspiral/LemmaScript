import «stringScan.def»

set_option velvet.semantics.termination "total"

prove_correct nextAt by
  velvet_vcgen [nextAt] with (expose_names; try finish [Pure.nextAt])
  · unfold Pure.nextAt
    by_cases h : JSString.indexOfFrom s c «from» = -1
    · exact Or.inl h
    · have hne : c.toList ≠ [] := by
        intro hemp
        have : c.length = 0 := by rw [← String.length_toList, hemp]; rfl
        omega
      have ⟨hlo, hhi⟩ := JSString.indexOfFrom_lt_length s c «from» h hne
      have hcc := JSString.indexOfFrom_charCodeAt s c «from» h hne
      exact Or.inr ⟨by omega, hhi, hcc⟩

prove_correct codeAt by
  velvet_vcgen [codeAt] with (expose_names; try finish [Pure.codeAt])
  · unfold Pure.codeAt; exact JSString.charCodeAt_nonneg s i

prove_correct countOccurrences by
  velvet_vcgen [countOccurrences] with (expose_names; try finish)
  all_goals
    have hne : c.toList ≠ [] := by
      intro hemp
      have : c.length = 0 := by rw [← String.length_toList, hemp]; rfl
      omega
    have hfound_ne : JSString.indexOfFrom s c pos ≠ -1 := by omega
    have ⟨hge, hlt⟩ := JSString.indexOfFrom_lt_length s c pos hfound_ne hne
    have hsp := JSString.searchPosition_eq_of_bounds s pos (by omega) (by omega)
    grind
