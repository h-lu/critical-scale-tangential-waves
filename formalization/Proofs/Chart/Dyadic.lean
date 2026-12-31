module
public import Proofs.Chart.Compute
public import Proofs.Certificate.Dyadic

/-! Make the transport generic in the chart. Unfolding a concrete
chart during conversion can force the original large division. -/
@[expose] public section
namespace Tangential.Certificate.Chart
open _root_.Tangential.Certificate.Dyadic

namespace Data

def signedSquare (v : Data) (s : Bool) (i : Nat) :=
  let p := (v.ang s i).code
  Dyadic.read Grid.bits (grid.offset+grid.offset) (p*p)

theorem signedSquare_eq (v : Data) (s : Bool) (i : Nat) :
    v.signedSquare s i = v.angSq s i := by
  simp only [signedSquare, angSq, read_eq]

theorem kcheck_eq (v : Data) (s : Bool) (i : Nat) :
    (v.angSafe s i && decide (114*10^12 * v.signedSquare s i ≤ (Int.ofNat (v.kmax s i))^2*D^2))
      = v.kcheck s i := by
  rw [kcheck, signedSquare_eq]

theorem kfloor_eq (v : Data) :
    decide (353^2*D^2 ≤ 113*100^2*v.signedSquare true 0) = v.kfloor := by
  rw [kfloor, signedSquare_eq]

theorem error_eq (v : Data) (s : Bool) (i : Nat) :
    Dyadic.test (v.full s i) Grid.bits grid.stride (grid.offset+grid.offset)
      (grid.m+grid.m) ((10*D^2)^2*10^13) = v.error s i :=
  grid_eq _ _ _

end Data
end Tangential.Certificate.Chart
