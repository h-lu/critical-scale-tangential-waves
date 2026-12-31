module
public import Proofs.Certificate.Upper

/-! Coefficients in the interval parameter. A frequency square is
stored in the same units as the table entries. -/
@[expose] public section
namespace Tangential.Certificate

abbrev Tables := List Table

def Tape.zero : Tape := ⟨0,0⟩
def Tape.total (f : Nat → Tape) : Nat → Tape
  | 0 => zero
  | i+1 => (total f i).add (f i)

def Tape.conv (f g : Nat → Tape) (i : Nat) : Tape :=
  total (fun j => (f j).mul (g (i-j))) (i+1)

def Tape.mix (f : Nat → Int) (g : Nat → Tape) (i : Nat) : Tape :=
  total (fun j => (g (i-j)).times (f j)) (i+1)

structure Grid where
  m : Nat
  n : Nat

namespace Grid
def bits : Nat := 400
def stride (z : Grid) := 8*z.m + 1
def offset (z : Grid) := z.m + z.stride*z.n
def tab (z : Grid) (l : Tables) (a : Nat → Nat → Int) (i : Nat) : Tape :=
  .tab bits z.stride z.m z.n a (l[i]?.getD [])

def upper (z : Grid) : Tape :=
  ((Tape.tab bits z.stride 32 0 unit Upper.data).times 2).pad bits (z.offset-32)
    |>.add (.const bits z.offset (9*D))

def powTerm (z : Grid) (x : Tape) := (x.times (9*D)).pad bits z.offset

def operator (z : Grid) (u : Tables) (lam : Nat → Int) (i : Nat) : Tape :=
  let grad := ((z.tab u normal i).times Q).add (Tape.mix lam (z.tab u angle) i)
  (grad.pad bits z.offset).add (z.upper.mul (z.tab u unit i))

def minus (z : Grid) (u : Tables) (lam : Nat → Int) (i : Nat) : Triple :=
  let v := z.tab u unit
  ⟨(z.operator u lam i).add ((Tape.conv v v i).times (-1)),z.powTerm (v i),.zero⟩

def test (z : Grid) (x : Triple) (B : Int) :=
  x.check bits z.stride (z.offset+z.offset) (z.m+z.m) B

end Grid

def freq (hi lo : Int) : Nat → Int
  | 0 => (hi+lo)^2 * (D/4000000)
  | 1 => 2*(hi+lo)*(lo-hi) * (D/4000000)
  | 2 => (lo-hi)^2 * (D/4000000)
  | _+3 => 0

structure Panel where
  hi : Int
  lo : Int
  n : Nat
  u : Tables

namespace Panel

def grid (v : Panel) : Grid := ⟨39,v.n⟩
def trial (v : Panel) (i : Nat) := v.grid.minus v.u (freq v.hi v.lo) i
def check (v : Panel) (i : Nat) (B : Int) :=
  v.grid.test (v.trial i) (B*(D^2)^2*10^7)

end Panel
end Tangential.Certificate
