module
public import Proofs.Spectral.Windows

/-! Integer tests for the finite Schur complement. The witness
stores cosine moments, a single correcting vector and a square
factor. Its entries are arbitrary 58-bit signed integers.
Only the comparisons below and their consequences are used. -/
@[expose] public section
namespace Tangential.Spectral
open Certificate

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n

def decode (x i : Nat) : Int := Int.ofNat (x / 2^(58*i) % (2^58)) - Int.ofNat (2^57)
def fetch (u : Table) (j : Nat) : Nat := u[j]?.getD 0

def testRow (p : Slice) (x : Nat) : Bool :=
  every (fun i => decide (p.get i = decode x i)) 25
def testQuery (q : Query) (u : Table) (n : Nat) : Bool :=
  every (fun j => testRow (q.row j) (fetch u j)) n

def diff (a b : Nat) := a-b+(b-a)
def comp (u : Table) (i j : Nat) :=
  let r := i%13
  let s := j%13
  let x := fetch u (diff (i/13) (j/13))
  let y := fetch u (i/13+j/13)
  decode x (diff r s) + decode x (r+s) + decode y (diff r s) + decode y (r+s)

def mult (i : Nat) : Int := if i = 0 then 1 else 2
def weight (i : Nat) := mult (i%13)*mult (i/13)

def codes (i : Nat) := digits 160 i
def word (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => word f n + f n * codes n
def sumZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumZ f n + f n

structure Plan where
  height : Nat
  lo : Int
  z : Int
  b : Table
  c : Table
  v : Nat
  L : Table

namespace Plan

def n (p : Plan) := p.height*13
def diag (p : Plan) (i : Nat) : Int :=
  let x := Int.ofNat (i%13)
  let y := Int.ofNat (i/13)
  (x^2*(Q-1)+y^2*p.lo^2*10^12-p.z*10^13)/(2500*weight i) - 4000000000

def root (p : Plan) (i : Nat) : Nat → Int := decode (fetch p.L i)
def vec (p : Plan) := decode p.v

def gram (p : Plan) (i : Nat) :=
  sumZ (fun l => weight l*comp p.b l i * word (comp p.b l) p.n -
    p.root l i * word (p.root l) p.n) p.n

def residual (p : Plan) (i : Nat) : Int :=
  9*scale*(p.diag i * codes i + word (comp p.b i) p.n) -
    scale*word (comp p.c i) p.n + p.vec i*word p.vec p.n + p.gram i

def testWord (v : Int) (n : Nat) : Bool :=
  every (fun j => decide ((digit 160 j v).natAbs ≤ 10^19)) n

def check (p : Plan) (i : Nat) : Bool :=
  decide ((p.diag i).natAbs ≤ 10^18) && testWord (p.residual i) p.n

def tests (p : Plan) (a m : Nat) := every (fun i => p.check (a+i)) m

def inputs (p : Plan) (g : Grid) (l : Table) :=
  decide (0 < p.lo) && decide (4500 ≤ p.lo * Int.ofNat p.height) && decide (p.n ≤ 200) &&
  admissible g l && testQuery (first g l) p.b (2*p.height) &&
  testQuery (second g l) p.c (2*p.height)

end Plan
end Tangential.Spectral
