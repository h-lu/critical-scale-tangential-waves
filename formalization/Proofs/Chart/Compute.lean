module
public import Proofs.Spectral.Batches
public import Proofs.Certificate.Join

/-! Integer tests for the amplitude chart. The interval coordinate
is r = 10t - 1. False denotes X, true denotes Y. -/
@[expose] public section
namespace Tangential.Certificate.Chart
open Spectral (every)

def grid : Grid := ⟨51,12⟩
def coupling (s : Bool) (j : Nat) : Int := if s then 0 else if j < 2 then -1 else 0
def factor (s : Bool) : Int := if s then -20 else -10

structure Data where
  u : Bool → Tables
  lam : List Int
  kb : Bool → List Nat

namespace Data

def L (v : Data) (i : Nat) := v.lam[i]?.getD 0
def kmax (v : Data) (s : Bool) (i : Nat) := (v.kb s)[i]?.getD 0
def tab (v : Data) (s : Bool) (i : Nat) := (v.u s)[i]?.getD []
def full (v : Data) (s : Bool) (i : Nat) : Triple :=
  let x := grid.tab (v.u false) unit
  let y := grid.tab (v.u true) unit
  let u := grid.tab (v.u s) unit
  let a := ((grid.operator (v.u s) v.L i).times 10).add
    ((Tape.conv x u i).times (factor s))
  ⟨a.add (Tape.mix (coupling s) (Tape.conv y y) i),
   (grid.powTerm (u i)).times 10,.zero⟩

def error (v : Data) (s : Bool) (i : Nat) :=
  grid.test (v.full s i) ((10*D^2)^2 * 10^13)

def ang (v : Data) (s : Bool) (i : Nat) := grid.tab (v.u s) angle i
def angSq (v : Data) (s : Bool) (i : Nat) :=
  let p := (v.ang s i).code
  digit Grid.bits (grid.offset+grid.offset) (p*p)
def angSafe (v : Data) (s : Bool) (i : Nat) :=
  decide (2*(Int.ofNat (v.ang s i).budget)^2 < digits Grid.bits 1)
def kcheck (v : Data) (s : Bool) (i : Nat) :=
  v.angSafe s i && decide (114*10^12 * v.angSq s i ≤ (Int.ofNat (v.kmax s i))^2*D^2)
def kfloor (v : Data) := decide (353^2*D^2 ≤ 113*100^2*v.angSq true 0)

def budget (v : Data) (s : Bool) (f : Nat → Nat → Int) (i : Nat) :=
  Int.ofNat (tableWeight 51 f 0 (v.tab s i))

def cost (v : Data) (s : Bool) (f : Nat → Nat → Int) :=
  totalBound (v.budget s f) 7
def tail (v : Data) (s : Bool) (f : Nat → Nat → Int) :=
  totalBound (fun i => v.budget s f (i+1)) 6
def der (v : Data) (s : Bool) (f : Nat → Nat → Int) :=
  totalBound (fun i => (10*Int.ofNat i)*v.budget s f i) 7
def ktot (v : Data) (s : Bool) :=
  totalBound (fun i => Int.ofNat (v.kmax s i)) 7
def ktail (v : Data) (s : Bool) :=
  totalBound (fun i => Int.ofNat (v.kmax s (i+1))) 6
def kder (v : Data) (s : Bool) :=
  totalBound (fun i => (10*Int.ofNat i)*Int.ofNat (v.kmax s i)) 7

def sizes (v : Data) (s : Bool) :=
  decide (100*v.cost s unit ≤ (if s then 181 else 340)*D) &&
  decide (200*v.tail s unit ≤ (if s then 1 else 13)*D) &&
  decide (v.der s unit ≤ D) &&
  decide (v.cost s normal ≤ 1000*D) && decide (v.der s normal ≤ 1000*D) &&
  decide (v.ktot s ≤ if s then 3700000 else 280000) &&
  decide (v.ktail s ≤ if s then 25000 else 140000) &&
  decide (v.kder s ≤ 2000000)

def structureTest (v : Data) (s : Bool) :=
  decide ((v.u s).length = 7) && (v.u s).all (fun t => decide (t.length ≤ 13) && closed 51 t) &&
  every (fun i => every (fun j => (if (-1:Int)^j = (if s then -1 else 1) then true
    else every (fun k => atRow (v.tab s i) k j == 0) 51)) 13) 7

end Data
end Tangential.Certificate.Chart
