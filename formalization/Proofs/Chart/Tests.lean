module
public import Proofs.Chart.Compute
public import Proofs.Spectral.Normal
public import Proofs.Certificate.Panels.P00

/-! Exact endpoints and an integer comparison at t = .194.
The first regular trial has only 39 normal modes, so its row sums
are extended by zero. -/
@[expose] public section
namespace Tangential.Certificate.Chart
open Spectral

def firstEnds (v : Data) :=
  every (fun j => every (fun i =>
    endpoint (v.u false) (-1) i j == atRow nl i j &&
    (if j = 1 then true else endpoint (v.u true) (-1) i j == 0)) 51) 13

def yAt (v : Data) :=
  4*totalBound (fun i => endpoint (v.u true) (-1) i 1) 51

def at47 (v : Data) (s : Bool) : Coeff :=
  combine (v.u s) (fun i => (47:Int)^i*50^(6-i))

def extend0 (i j : Nat) := if i < 39 then endpoint p00.u (-1) i j else 0

def gapCoeff (v : Data) : Coeff :=
  fun i j => 25 * at47 v false i j + 11 * at47 v true i j -
    25*50^6 * extend0 i j

def connection (v : Data) :=
  decide (500*costAt 51 13 (gapCoeff v) ≤ 25*50^6*D)

end Tangential.Certificate.Chart
