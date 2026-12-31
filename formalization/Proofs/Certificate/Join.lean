module
public import Proofs.Certificate.Bounds

/-! Coordinatewise comparisons at the ends of panels. Missing angular
rows represent zero, including at a change of angular degree. -/
@[expose] public section
namespace Tangential.Certificate

abbrev Coeff := Nat → Nat → Int

def atWord (w i : Nat) := entry (w / (2^68)^i)
def atRow (l : Table) (i j : Nat) : Int :=
  match l[j]? with
  | none => 0
  | some w => atWord w i

def combine (u : Tables) (f : Nat → Int) : Coeff :=
  fun i j => totalBound (fun p => f p * atRow (u[p]?.getD []) i j) u.length

def endpoint (u : Tables) (t : Int) : Coeff := combine u (fun p => t^p)

def costAt (m n : Nat) (g : Coeff) : Int :=
  4 * totalBound (fun j => totalBound (fun i => Int.ofNat (g i j).natAbs) m) n

def Panel.join (v w : Panel) :=
  let n := max v.n w.n + 1
  decide (1000 * costAt 39 n (fun i j => endpoint v.u 1 i j - endpoint w.u (-1) i j) ≤ D)

def endSum (n : Nat) (f : Nat → Nat → Int) (g : Coeff) (i : Nat) :=
  totalBound (fun j => (-1:Int)^j*f j i*g i j) n

def Panel.terminal (v : Panel) :=
  (List.range 39).all fun i =>
    endSum (v.n+1) unit (endpoint v.u 1) i == 0 &&
    endSum (v.n+1) angle (endpoint v.u 1) i == 0

end Tangential.Certificate
