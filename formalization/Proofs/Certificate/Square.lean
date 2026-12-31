module
public import Proofs.Certificate.Tape

/-! Square of a real trigonometric sum with coefficients of degree
at most two in the squared normal coordinate. -/
@[expose] public section
namespace Tangential.Certificate

structure Triple where
  a : Tape
  b : Tape
  c : Tape

namespace Triple
def xy (x : Triple) := (x.a.mul x.b).times 2
def xz (x : Triple) := (x.b.mul x.b).add ((x.a.mul x.c).times 2)
def yz (x : Triple) := (x.b.mul x.c).times 2

def valid (x : Triple) (b s m : Nat) :=
  (x.a.mul x.a).valid b s (m+m) 0 && x.xy.valid b s (m+m) 1 &&
  x.xz.valid b s (m+m) 2 && x.yz.valid b s (m+m) 3 && (x.c.mul x.c).valid b s (m+m) 4

def cost (x : Triple) (b s n m : Nat) : Int :=
  let q := n+n
  let r := m+m
  (x.a.mul x.a).upper b s q r 0 + x.xy.upper b s q r 1 +
    x.xz.upper b s q r 2 + x.yz.upper b s q r 3 + (x.c.mul x.c).upper b s q r 4

def check (x : Triple) (b s n m : Nat) (bound : Int) :=
  x.valid b s m && decide (x.cost b s n m ≤ bound)

end Triple
end Tangential.Certificate
