import «setSpread.def»

set_option velvet.semantics.termination "total"

namespace LS.setSpread

private theorem length_eraseDupsBy_loop_le {α : Type} (r : α → α → Bool) :
    ∀ (as bs : List α), (List.eraseDupsBy.loop r as bs).length ≤ as.length + bs.length
  | [], bs => by simp [List.eraseDupsBy.loop]
  | a :: as, bs => by
    simp only [List.eraseDupsBy.loop, List.length_cons]
    split
    · have := length_eraseDupsBy_loop_le r as bs; omega
    · have := length_eraseDupsBy_loop_le r as (a :: bs); simp only [List.length_cons] at this; omega

prove_correct distinct by
  velvet_vcgen [distinct] with expose_names
  simp only [Pure.distinct, List.size_toArray, List.eraseDups, List.eraseDupsBy]
  have h := length_eraseDupsBy_loop_le (· == ·) xs.toList []
  simpa using h

prove_correct distinctSample by
  velvet_vcgen [distinctSample] with expose_names
  all_goals decide

end LS.setSpread
