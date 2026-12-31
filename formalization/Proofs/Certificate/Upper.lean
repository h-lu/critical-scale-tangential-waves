module
public import Proofs.Certificate.Square

/-! Normal comparison potential. The witness is the first row of
wave.txt, encoded by scripts/trial_data.py. -/
@[expose] public section
namespace Tangential.Certificate

def D : Int := 10^18
def Q : Int := 121846967914683439

def edge (f : Nat → Int) (i : Nat) : Nat → Nat → Int
  | 0,_ => 0
  | m+1,x => (-1:Int)^i * f i * entry x + edge f (i+1) m (rest x)

namespace Upper

def rowData : Nat := 5498453658872024286903605401846939169621711939964061475916952487637596441162126684226544452646130201753525153175367626613703788842680893131780020768013659680275270722191794616394880173700125778461819196153492739843270660047667902450404441751075041301911517818491031263840158340204472910685856020206299337966761947340797161723988905650799457158744356048532617422753459345812361084145964161475996491869518653131447934302690590891942843807958651810714958997072706962850923230204765798805726815262000837760414090596684647497745354784580766812263357163784468774197519713665252200858433972298567179458148269862784160421694373419043744817018091039358863821596936
def data : Table := [rowData]
def a : Tape := (Tape.tab 400 257 32 0 unit data).add (.const 400 32 (9*D/2))
def k : Tape := Tape.tab 400 257 32 0 normal data
def c : Tape := .const 400 32 (9*D/2)
def defect : Triple :=
  ⟨(((a.mul a).times 9).add ((k.pad 400 32).times (9*Q))).add (.const 400 64 (-D^2)),
   ((a.mul c).times 18).add (.const 400 64 (-729*D^2)), (c.mul c).times 9⟩
def limit : Int := (9*D^2)^2*M/(200000000^2)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem endpoint : edge (unit 0) 0 32 rowData = 0 := by decide +kernel
theorem weight₀ : tableWeight 32 unit 0 data ≤ 3700000000000000000 := by decide +kernel
theorem weight₂ : tableWeight 32 normal 0 data ≤ 6000000000000000000 := by decide +kernel
theorem admissible : defect.check 400 257 64 64 limit = true := by decide +kernel

end Upper
end Tangential.Certificate
