module
public import Proofs.EvenGap.Penalty

/-! The one-moment estimate on a Neumann half-period, without a smoothness hypothesis on the trial jet. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Ends

def Q (S : Set Pt) (U : Field) := form S 1 (fun p => 2 * U p)
def moment (S : Set Pt) (W f : Field) := ∫ x in S, f x * (W*W) x

def Estimate (S : Set Pt) (c : Cells) (W : Field) (d : ℝ) :=
  ∀ v, StripTest S v →
    (d * sqMass S v.1 - Q S (c.U W) v) * moment S W W ≤ 2 * moment S W v.1 ^ 2

variable {c : Cells} {W : Field} {l δ : ℝ} {u v : Jet}

lemma double_integral {f g : Field} (hi : IntegrableOn f (slab (2*l)))
    (he : ∀ p ∈ slab l, f p = g p ∧ f (R (2*l) p) = g p) :
    (∫ x in slab (2*l), f x) = 2 * ∫ x in slab l, g x := by
  rw [slab_integral hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_mem l] with p hp
  rw [(he p hp).1,(he p hp).2,two_mul]

lemma mass_double (h : Doubles l v u) :
    cellMass (some (2*l)) u = 2 * sqMass (slab l) v.1 := by
  exact double_integral h.form.int_mass fun p hp =>
    ⟨congrArg (· ^ 2) (h.val hp).1,congrArg (· ^ 2) (h.opp hp).1⟩

lemma moment_double (h : Facts c W (2*l)) {f g : Field} (hf : L2Cell (some (2*l)) f)
    (he : ∀ p ∈ slab l, f p = g p ∧ f (R (2*l) p) = g p) :
    pair (some (2*l)) f (W*W) = 2 * moment (slab l) W g := by
  refine double_integral (f:=fun p => f p * (W*W) p) (g:=fun p => g p * (W*W) p)
    (hf.integrable_mul (h.var.norms h.lines).2) (fun p hp => ?_)
  simp only [Pi.mul_apply,(he p hp).1,(he p hp).2,reflect_eq h.wave.2.2.2.1 h.wave.2.2.1,and_self]

theorem half (h : Facts c W (2*l)) (hi : Isolated c W (2*l) δ) (hd : 0 < δ)
    (he : δ ≤ c.μ^2/2) : Estimate (slab l) c W (δ/2) := by
  intro v hv
  have hu := doubles h.pos hv
  have hm : Mirror (2*l) (join h.pos v).1 := by
    intro p hp
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hp
    exact (hu.opp hp).1.trans (hu.val hp).1.symm
  have hh := penalty h hi hd he hu.form hm
  have h1 := moment_double h (g:=W) (h.var.norms h.lines).1
    (fun p _ => ⟨rfl,reflect_eq h.wave.2.2.2.1 h.wave.2.2.1 p⟩)
  have h2 := moment_double h (g:=v.1) hu.form.l2
    (fun _ hp => ⟨(hu.val hp).1,(hu.opp hp).1⟩)
  rw [mass_double hu,hu.q h.matched h.sym h.per,h1,h2] at hh
  change (_ * _ - cellQ (some l) (c.U W) v) * _ ≤ _
  linarith only [hh]

end Tangential.EvenGap

