module
public import Proofs.PowerFull.Compact

/-! The metric, drift, potential and spectral threshold on every fixed square. -/
@[expose] public noncomputable section
namespace Tangential.PowerFull
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}


structure Near (ρ k T m b₁ b₂ V L a : ℝ) : Prop where
  top : |m| ≤ 2
  principal : |ρ^2*(1-m)| ≤ 1/T
  normal : |ρ^2*b₁| ≤ 1/T
  tangent : |ρ^2*b₂| ≤ 1/T
  potential : |ρ^2*V+k-m*(ρ^2*L+k)| ≤ 1/T
  source : |m*(k+a)-k| ≤ 1/T

def met (e : Focus g c) (n : ℕ) := metric g e.ρ (e.H n) (e.L n)
def along (e : Focus g c) (n : ℕ) := ModeScale.drift g e.ρ (e.H n) (e.L n)
def localPot (e : Focus g c) := ModeAxis.potentials g e.ρ e.H e.L (ModeAxis.fields g e.H e.U 0)

def Close (e : Focus g c) (T : ℝ) (n : ℕ) (p : Pt) :=
  Near e.ρ (e.C+1) T (met e n p ^ 2) (met e n p * dx (met e n) p)
    (along e n p) (Deformation.potential c e.W p) (localPot e n p) (e.E n)

lemma close (e : Focus g c) (hT : 0 < T) :
    ∀ᶠ n in atTop, ∀ p ∈ box e.ρ T, Close e T n p := by
  refine uniform (compact_box _ _) fun x X hx => ?_
  have hm := metric_limit e.center e.ρ hx
  have hr := hm.pow 2
  rw [one_pow] at hr
  have hv := ((ModeWeak.continuous_potential (PowerRank.model e).moderate).tendsto x).comp hx
  have hb := e.tests.potential x X hx
  have hl := ((hv.const_mul (e.ρ^2)).add_const (e.C+1)).sub
    (hr.mul ((hb.const_mul (e.ρ^2)).add_const (e.C+1)))
  have h₁ := ((tendsto_const_nhds (x:=(1:ℝ))).sub hr).const_mul (e.ρ^2)
  have h₂ := (hm.mul (normal_limit e.center e.ρ hx)).const_mul (e.ρ^2)
  have h₃ := (drift_limit e.center e.ρ hx).const_mul (e.ρ^2)
  have h₄ := (hr.mul (e.data.threshold.const_add (e.C+1))).sub_const (e.C+1)
  simp only [one_mul,sub_self,mul_zero,add_zero] at h₁ h₂ h₃ h₄ hl
  filter_upwards [hr.abs.eventually (ge_mem_nhds (show |(1:ℝ)| < 2 by norm_num)),
    small h₁ hT,small h₂ hT,small h₃ hT,small hl hT,small h₄ hT] with n h h1 h2 h3 h4 h5
  exact ⟨h,h1,h2,h3,h4,h5⟩

end Tangential.PowerFull
