import «stringScan.def»

set_option velvet.semantics.termination "total"

prove_correct nextAt by
  velvet_vcgen [nextAt] with (expose_names; try finish [Pure.nextAt])
  · unfold Pure.nextAt
    by_cases h : JSString.indexOfFrom s c «from» = -1
    · exact Or.inl h
    · have ⟨hlo, hhi⟩ := JSString.indexOfFrom_bounds s c «from» h
      have hslice := JSString.indexOfFrom_slice s c «from» h
      exact Or.inr ⟨by omega, hhi, hslice⟩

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

example : Pure.nextAt "aba" "a" 1 = 2 := by decide
example : Pure.nextAt "abc" "" 99 = 3 := by decide
example : Pure.nextAt "abc" "a" (-5) = 0 := by decide

prove_correct codeAt by
  velvet_vcgen [codeAt] with (expose_names; try finish [Pure.codeAt])
  · unfold Pure.codeAt
    exact JSString.charCodeAt_nonneg s i (by omega) (by omega)
  · unfold Pure.codeAt
    exact JSString.charCodeAt_le_max s i (by omega) (by omega)

prove_correct firstMatchCode by
  velvet_vcgen [firstMatchCode] with (expose_names; try finish [Pure.firstMatchCode])
  · unfold Pure.firstMatchCode
    dsimp only
    split
    · exact Or.inl rfl
    · rename_i hge
      have hne : JSString.indexOfFrom s c «from» ≠ -1 := by omega
      have ⟨hlo, hhi⟩ := JSString.indexOfFrom_bounds s c «from» hne
      have hslice := JSString.indexOfFrom_slice s c «from» hne
      have hcode := JSString.charCodeAt_slice s (JSString.indexOfFrom s c «from»)
        (JSString.indexOfFrom s c «from» + ↑c.length) 0 (by omega) hhi (by omega) (by omega)
      rw [hslice, Int.add_zero] at hcode
      exact Or.inr hcode.symm

example : Pure.codeAt "abc" 0 = 97 := by decide
example : Pure.codeAt "😀" 0 = 128512 := by decide
example : Pure.firstMatchCode "hello:world" ":" 0 = 58 := by decide
example : Pure.firstMatchCode "hello" ":" 0 = -1 := by decide
