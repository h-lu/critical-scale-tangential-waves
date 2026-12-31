module
public import Proofs.Certificate.Words

/-! The only divisions in the normal moment recursion round down
on signed integers. -/
@[expose] public section
namespace Tangential.Certificate

def M : Int := 10^31
def P : Int := 10^33
def piSq : Int := 9869604401089358618834490999876151

def rawMoment : Nat → Nat → Int
  | r, 0 => M / (2 * Int.ofNat r + 1)
  | 0, _+1 => 0
  | r+1, i+1 =>
    let n := 2 * Int.ofNat r
    let k := Int.ofNat (i+1)
    (P * (n+2) * (M * (-1:Int)^(i+1) - (n+1) * rawMoment r (i+1))) / (piSq * k^2)

def moments (r : Nat) : Nat → Series
  | 0 => [⟨0,0,rawMoment r 0⟩]
  | i+1 =>
    let c := rawMoment r (i+1)
    ⟨Int.ofNat (i+1),0,c⟩ :: ⟨-Int.ofNat (i+1),0,c⟩ :: moments r i

end Tangential.Certificate
