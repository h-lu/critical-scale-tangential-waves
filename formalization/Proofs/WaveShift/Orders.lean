module
public import Proofs.WaveShift.Slice

/-! Horizontal translation, mass and form coordinates with smooth phase dependence. -/
@[expose] public noncomputable section
namespace Tangential.WaveShift
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable {E G L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y B : ℝ → ℝ → E} {Z : ℝ → ℝ → G} {m : ℕ}
    {w r : ℝ → V} {q b l : ℝ → M} {U : ℝ → SupField}

def Mass (n : ℕ) (q : ℝ → M) := Slice n (fun s t => T t (q s))
def Form (n : ℕ) (w : ℝ → V) := Slice n (fun s t => liftT t (w s))
def Uniform (n : ℕ) (U : ℝ → SupField) := Slice n (fun s t => Flat.move (U s) t)

namespace Mass
lemma reg (h : Mass n q) (s) : Reg n (q s) := Slice.order h s
lemma base (h : Mass n q) : ContDiff ℝ ∞ q := by
  simpa only [T_zero] using Slice.base h

lemma start (h : ContDiff ℝ ∞ q) : Mass 0 q :=
  Slice.start (fun s => T_cont _) (by simpa only [T_zero] using h)
lemma der (h : Mass n b) (hh : ContDiff ℝ ∞ q) (he : ∀ s, Der (q s) (b s)) :
    Mass (n+1) q :=
  Slice.step (by simpa only [T_zero] using hh) h he

lemma add (h : Mass n q) (k : Mass n b) : Mass n (fun s => q s + b s) :=
  (Slice.add h k).congr fun _ _ => (map_add ..).symm

lemma sub (h : Mass n q) (k : Mass n b) : Mass n (fun s => q s - b s) :=
  (Slice.sub h k).congr fun _ _ => (map_sub ..).symm

lemma mult (h : Mass n q) (ha : ContDiff ℝ ∞ (Flat.move a)) :
    Mass n (fun s => Wall.mult a (q s)) :=
  ((Slice.fixed ha).pair Wall.mult h).congr fun _ t => (T_mult _ _ t).symm

lemma variable_mult (h : Mass n q) (ha : Uniform n U) :
    Mass n (fun s => Wall.mult (U s) (q s)) :=
  (Slice.pair Wall.mult ha h).congr fun _ t => (T_mult _ _ t).symm

lemma load (h : Mass n q) : Slice (n+1) (fun s t => dual j (T t (q s))) :=
  Slice.step (by simp only [T_zero]; exact (dual j).contDiff.comp h.base)
    (Slice.map (-(dual x)) h) (fun _ _ => load_deriv ..)
end Mass

namespace Form
lemma high (h : Form n w) (s) : High n (w s) := Slice.order h s
lemma base (h : Form n w) : ContDiff ℝ ∞ w := by
  simpa only [zero_shift] using Slice.base h
lemma start (h : ContDiff ℝ ∞ w) : Form 0 w :=
  Slice.start (fun s => (ContDiff.continuous (high_zero (w s)))) (by simpa only [zero_shift] using h)
lemma mass (h : Form n w) : Mass n (fun s => j (w s)) :=
  (Slice.map j h).congr fun _ _ => j_shift ..
lemma horiz (h : Form n w) : Mass n (fun s => x (w s)) :=
  (Slice.map x h).congr fun _ _ => x_shift ..
lemma vert (h : Form n w) : Mass n (fun s => y (w s)) :=
  (Slice.map y h).congr fun _ _ => y_shift ..
lemma extra (h : Form n w) : Mass (n+1) (fun s => j (w s)) :=
  h.horiz.der h.mass.base fun s => der_val (w s)
lemma tangent (h : Form n w) (ha : ContDiff ℝ ∞ (Flat.move a)) :
    Mass n (fun s => Flat.tangent a (w s)) :=
  h.horiz.sub (h.vert.mult ha)
lemma down (h : Form (n+1) w) : Form n w := Slice.down h
lemma next (h : Form (n+1) w) : Form n (fun s => Flat.diff (w s)) :=
  (Slice.next h).congr (fun s t => congrFun (h.high s).deriv t)
end Form

end Tangential.WaveShift
