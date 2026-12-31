import «transition.def»

set_option velvet.semantics.termination "total"

namespace LS.transition

prove_correct transition by
  velvet_vcgen [transition] with finish [Pure.transition]

prove_correct runSession by
  velvet_vcgen [runSession] with (expose_names; try finish)
  · intro _ hev
    exact ensures_1 (by simpa using hev)

-- Standalone property: if the last event is timeout, runSession returns idle.
open Std.WP in
theorem runSession_timeout_resets (events : Array Event)
    (h1 : events.size > 0) (h2 : lastEvent events = .timeout) :
    Triple (runSession events)
           (events.size > 0 ∧ lastEvent events = .timeout)
           (fun res => res = State.idle) (fun _ => False) := by
  velvet_vcgen [runSession] with (expose_names; try finish)
  · intro _ hev
    exact ensures_1 (by simpa using hev)
  · apply invariant_2 (by omega)
    have hidx : ((i : Int) - 1).toNat = events.size - 1 := by omega
    simpa only [hidx, lastEvent] using h2

end LS.transition
