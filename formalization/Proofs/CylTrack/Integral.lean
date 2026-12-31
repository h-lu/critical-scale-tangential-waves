module
public import Proofs.CylStart.Index

/-! Continuity of phase integrals with variable endpoint and uniform variation in positive h. -/
@[expose] public noncomputable section
namespace Tangential.CylTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ}


section
variable {X : Type*} [TopologicalSpace X] {S : Set X}
    {H R Y : X → ℝ}

lemma integral_cont (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀)
    (hh : ContinuousOn H S) (hr : ContinuousOn R S) (hy : ContinuousOn Y S)
    (hp : ∀ x ∈ S, 0 < H x) (hs : MapsTo R S (Icc (0:ℝ) 1)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..Y x, d.approx.speed (H x) (R x) t I) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hh hr hy ⊢
  let F := fun (x : S) (t : ℝ) => d.K (H x) (R x,t,I)
  have hf : Continuous (Function.uncurry F) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hd := d.smoothK (hp p.1 p.1.2)
      (show (R p.1,p.2,I) ∈ kRange I₀ from ⟨hs p.1.2,hi⟩)
    exact hd.continuousAt.comp (f:=fun x : S × ℝ => (H x.1,R x.1,x.2,I))
      (((hh.comp continuous_fst).prodMk ((hr.comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const))).continuousAt)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hy

lemma D_cont (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀)
    (hh : ContinuousOn H S) (hr : ContinuousOn R S)
    (hp : ∀ x ∈ S, 0 < H x) (hs : MapsTo R S (Icc (0:ℝ) 1)) :
    ContinuousOn (fun x => d.approx.Dpath g (H x) (R x) I) S :=
  integral_cont d hi hh hr continuousOn_const hp hs

end

lemma rate_cont (d : Built g c A I₀) (hh : 0 < h) (hr : ρ ∈ Icc (0:ℝ) 1) (hi : I ∈ Icc 0 I₀) :
    Continuous (fun y => d.approx.speed h ρ y I) :=
  continuous_iff_continuousAt.mpr fun y =>
    (d.smoothK hh (show (ρ,y,I) ∈ kRange I₀ from ⟨hr,hi⟩)).continuousAt.comp
      (f:=fun t : ℝ => (h,ρ,t,I)) (by fun_prop)

lemma speed_rise (d : Built g c A I₀) (ha : 0 < a) (hb : a < b)
    (y : ℝ) (hq : ρ ∈ Icc (0:ℝ) 1) (hi : I ∈ Icc 0 I₀)
    (hd : ∀ t ∈ Ioo a b, ∀ p ∈ kRange I₀, |deriv (fun t => d.K t p) t| ≤ C) :
    d.K b (ρ,y,I) - d.K a (ρ,y,I) ≤ C*(b-a) := by
  let p : KPoint := (ρ,y,I)
  have hp : p ∈ kRange I₀ := ⟨hq,hi⟩
  have hs (x : ℝ) (hx : a ≤ x) : DifferentiableAt ℝ (fun t => d.K t p) x :=
    ((d.smoothK (ha.trans_le hx) hp).comp x (f:=fun t : ℝ => (t,p)) (by fun_prop)).differentiableAt
      (by simp)
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (fun x => d.K x p) hb
    (fun x hx => (hs x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hs x hx.1.le).differentiableWithinAt)
  have hu := (le_abs_self _).trans (hd t ht p hp)
  rw [he] at hu
  exact (div_le_iff₀ (sub_pos.mpr hb)).mp hu

lemma D_rise (d : Built g c A I₀) (ha : 0 < a) (hb : a < b)
    (hr : ρ ∈ Icc (0:ℝ) 1) (hi : I ∈ Icc 0 I₀)
    (hd : ∀ t ∈ Ioo a b, ∀ p ∈ kRange I₀, |deriv (fun t => d.K t p) t| ≤ C) :
    d.approx.Dpath g b ρ I - d.approx.Dpath g a ρ I ≤ g.ell*C*(b-a) := by
  have h₁ := (rate_cont d (ha.trans hb) hr hi).intervalIntegrable (μ:=volume) 0 g.ell
  have h₂ := (rate_cont d ha hr hi).intervalIntegrable (μ:=volume) 0 g.ell
  have he := intervalIntegral.integral_mono_on d.geo.length.le (h₁.sub h₂)
    (intervalIntegrable_const (c:=C*(b-a))) (fun y _ => speed_rise d ha hb y hr hi hd)
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,← mul_assoc] at he
  exact he

end Tangential.CylTrack
