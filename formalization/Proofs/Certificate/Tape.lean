module
public import Proofs.Certificate.Numbers
public import Proofs.Certificate.Rows

/-! Arithmetic circuit for a Fourier row sum or its products.
Entries carry an upper bound on the absolute coefficient sum. -/
@[expose] public section
namespace Tangential.Certificate

structure Tape where
  code : Int
  budget : Nat

namespace Tape
def const (b n : Nat) (q : Int) : Tape := ⟨q * digits b n,q.natAbs⟩
def tab (b s m n : Nat) (f : Nat → Nat → Int) (l : Table) : Tape :=
  ⟨tableCode b s m n f 0 l,tableWeight m f 0 l⟩
def add (x y : Tape) : Tape := ⟨x.code+y.code,x.budget+y.budget⟩
def times (x : Tape) (q : Int) : Tape := ⟨q*x.code,q.natAbs*x.budget⟩
def mul (x y : Tape) : Tape := ⟨x.code*y.code,x.budget*y.budget⟩
def pad (x : Tape) (b n : Nat) : Tape := ⟨x.code*digits b n,x.budget⟩

def valid (x : Tape) (b s m r : Nat) : Bool :=
  decide (r ≤ 4) && decide (2*m < s) &&
    decide (2 * Int.ofNat x.budget * Int.ofNat (weight (moments r m)) < digits b 1)
def central (x : Tape) (b s n m r : Nat) : Int :=
  digit b (n+m) (x.code * pack b s m (moments r m))
def upper (x : Tape) (b s n m r : Nat) : Int :=
  x.central b s n m r + Int.ofNat x.budget * 10000

end Tape
end Tangential.Certificate
