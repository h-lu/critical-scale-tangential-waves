module
public import Proofs.Certificate.Block

/-! Integer queries for cosine moments. One window contains the
frequencies 0 through 24 of a fixed angular row. -/
@[expose] public section
namespace Tangential.Spectral
open Certificate

def bits : Nat := 256
def quant : Int := 10^14
def scale : Int := 4*quant

def stride (g : Grid) := 2*(g.m+g.m+24)+1
def origin (g : Grid) := g.m + stride g*g.n
def linear (g : Grid) (l : Table) : Tape :=
  let upper := ((Tape.tab bits (stride g) 32 0 unit Upper.data).times 2).pad bits (origin g-32)
  let center := (Tape.tab bits (stride g) g.m g.n unit l).times (-2)
  (upper.add (.const bits (origin g) (9*D))).add center
def power (g : Grid) : Tape := .const bits (origin g) (9*D)

def sound (s m r : Nat) (u : Tape) (d : Int) :=
  u.valid bits s (m+24) r && decide (Int.ofNat u.budget ≤ 1000000*d)

def productCode (s m r : Nat) (u : Tape) : Int :=
  u.code * pack bits s (m+24) (moments r (m+24))

def window (v : Int) (n : Nat) : Int :=
  (2*v / digits bits n) % (2*digits bits 25)

def extract (x : Int) (i : Nat) :=
  let k := digits bits i
  let b := digits bits 1
  ((x+k)/(2*k)+b/2)%b-b/2

structure Query where
  s : Nat
  off : Nat
  x : Int
  y : Int
  z : Int
  d : Int

def first (g : Grid) (l : Table) : Query :=
  ⟨stride g,origin g+(g.m+24),productCode (stride g) g.m 0 (linear g l),
   productCode (stride g) g.m 1 (power g),0,D⟩

def second (g : Grid) (l : Table) : Query :=
  let m := g.m+g.m
  let f := linear g l
  let a := power g
  ⟨stride g,origin g+origin g+(m+24),productCode (stride g) m 0 (f.mul f),
   productCode (stride g) m 1 ((f.mul a).times 2),productCode (stride g) m 2 (a.mul a),D*D⟩

def admissible (g : Grid) (l : Table) :=
  let m := g.m+g.m
  let f := linear g l
  let a := power g
  let s := stride g
  sound s g.m 0 f D && sound s g.m 1 a D &&
  sound s m 0 (f.mul f) (D*D) && sound s m 1 ((f.mul a).times 2) (D*D) &&
  sound s m 2 (a.mul a) (D*D)

structure Slice where
  x : Int
  y : Int
  z : Int
  d : Int

def Query.row (q : Query) (j : Nat) : Slice :=
  let n := q.off + q.s*j
  ⟨window q.x n,window q.y n,window q.z n,q.d⟩

def Slice.raw (p : Slice) (i : Nat) :=
  extract p.x i + extract p.y i + extract p.z i

def Slice.get (p : Slice) (i : Nat) := (quant * p.raw i)/(M*p.d)

end Tangential.Spectral
