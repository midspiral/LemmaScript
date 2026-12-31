import «leftPad.def»

namespace LS.leftPad

prove_correct leftPad by
  velvet_vcgen [leftPad] with finish [String.length_append]

end LS.leftPad
