import LBase

/-! A joint upper bound on the number of label words. -/
namespace Scales.Convolution

def cost (k m B H w t : ℕ) : ℕ :=
  let v := m * 2^((t+5)*(t+6)/2)
  (k + v + 2 + B^H)^(16^(t+3)*v*(w+1)^(t+1))

end Scales.Convolution
