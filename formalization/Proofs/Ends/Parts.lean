module
public import Proofs.Ends.Cut

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

structure Smooth (φ : Field) : Prop where
  reg : ContDiff ℝ ∞ φ
  comp : HasCompactSupport φ

variable {φ ψ : Field} {S : Set Pt} {v : Jet}

lemma Smooth.dx (h : Smooth φ) : Smooth (Tangential.dx φ) :=
  ⟨contDiff_dx h.reg (by simp),Trace.compact_x (h.reg.of_le (by simp)) h.comp⟩
lemma Smooth.dy (h : Smooth φ) : Smooth (Tangential.dy φ) :=
  ⟨contDiff_dy h.reg (by simp),Trace.compact_y (h.reg.of_le (by simp)) h.comp⟩
lemma Smooth.add (h : Smooth φ) (g : Smooth ψ) : Smooth (φ+ψ) :=
  ⟨h.reg.add g.reg,h.comp.add g.comp⟩
lemma Smooth.sub (h : Smooth φ) (g : Smooth ψ) : Smooth (φ-ψ) :=
  ⟨h.reg.sub g.reg,h.comp.sub g.comp⟩
lemma Smooth.mul (h : Smooth φ) {a : Line} (ha : ContDiff ℝ ∞ a) : Smooth (mult φ a) :=
  ⟨mult_reg h.reg ha,mult_compact h.comp _⟩
lemma Smooth.int (h : Smooth φ) (hψ : MemLp ψ 2 (volume.restrict S)) :
    IntegrableOn (fun x => ψ x * φ x) S :=
  hψ.integrable_mul ((h.reg.continuous.memLp_of_hasCompactSupport (p:=2) h.comp).restrict S)

lemma Smooth.lim (h : Smooth φ) (hψ : MemLp ψ 2 (volume.restrict H)) :
    Tendsto (fun n => ∫ x in H, ψ x * mult φ (ramp (rate n)) x) atTop (𝓝 (∫ x in H, ψ x * φ x)) := by
  simp only [mult_val,← mul_assoc]
  exact cut_lim (h.int hψ)

lemma parts_x (h : StripTest H v) (ht : Smooth φ) :
    (∫ x in H, v.2.1 x * φ x) = -(∫ x in H, v.1 x * dx φ x) := by
  refine tendsto_nhds_unique (ht.lim h.2.1.2.1) ((ht.dx.lim h.2.1.1).neg.congr ?_)
  intro n
  have hh := (h.1.2.2.2 _ (cut_test (rate_pos n) ht.reg ht.comp)).1
  rw [(mult_der ht.reg (ramp_reg _)).1] at hh
  exact hh.symm

lemma parts_y (h : StripTest H v) (ht : Smooth φ) (hz : ∀ s, φ (s,0) = 0) :
    (∫ x in H, v.2.2 x * φ x) = -(∫ x in H, v.1 x * dy φ x) := by
  have h₀ := cut_der_lim h.2.1.1 (ht.reg.of_le (by simp)) ht.comp hz
  have hl := (ht.dy.lim h.2.1.1).add h₀
  rw [add_zero] at hl
  refine tendsto_nhds_unique (ht.lim h.2.1.2.2) (hl.neg.congr ?_)
  intro n
  have hh := (h.1.2.2.2 _ (cut_test (rate_pos n) ht.reg ht.comp)).2
  simp only [(mult_der ht.reg (ramp_reg _)).2,Pi.add_apply,mul_add] at hh
  rw [integral_add ((ht.dy.mul (ramp_reg _)).int h.2.1.1)
    ((ht.mul (contDiff_infty_iff_deriv.mp (ramp_reg _)).2).int h.2.1.1)] at hh
  exact hh.symm

end Tangential.Ends
