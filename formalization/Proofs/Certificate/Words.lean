module

/-! Integer evaluation of rectangular Laurent polynomials. The
normal frequency is the low digit. All arithmetic below can be
reduced directly by the kernel. -/
@[expose] public section
namespace Tangential.Certificate

structure Atom where
  i : Int
  j : Int
  v : Int

abbrev Series := List Atom

def Atom.mul (a b : Atom) : Atom := ⟨a.i+b.i,a.j+b.j,a.v*b.v⟩
def product (x y : Series) : Series := x.flatMap fun a => y.map (Atom.mul a)
def scale (m : Int) (x : Series) : Series := x.map fun a => {a with v := m*a.v}

def digits (b k : Nat) : Int := Int.ofNat (2^(b*k))
def offset (s n : Nat) (a : Atom) : Nat := (Int.ofNat n+a.i+Int.ofNat s*a.j).toNat

def weight : Series → Nat
  | [] => 0
  | a :: l => a.v.natAbs + weight l

def coeff (i j : Int) : Series → Int
  | [] => 0
  | a :: l => (if a.i == i && a.j == j then a.v else 0) + coeff i j l

def pack (b s n : Nat) : Series → Int
  | [] => 0
  | a :: l => a.v*digits b (offset s n a) + pack b s n l

def digit (b k : Nat) (v : Int) :=
  let D := digits b k
  let B := digits b 1
  let q := (2*v+D)/(2*D)
  (q+B/2)%B-B/2

end Tangential.Certificate
