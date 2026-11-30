import «transition.types»

@[grind, simp]
def lastEvent (events : Array Event) : Event :=
  events[events.size - 1]!

theorem predecessorIndex (n : Nat) : (Int.ofNat n - 1).toNat = n - 1 := by
  change ((n : Int) - 1).toNat = n - 1
  omega
