import «transition.types»

namespace LS.transition

@[grind, simp]
def lastEvent (events : Array Event) : Event :=
  events[events.size - 1]!

end LS.transition
