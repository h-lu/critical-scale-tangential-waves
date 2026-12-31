module
public import Proofs.StressIso.Estimate

/-! Reduction of the exact averaged stress variation by weak integration by parts. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {V : Line} {T k : ℝ} {F W : Field} {v : GraphJet}

lemma Scale.speed (hs : Scale T k) (ht : 0 < T) : tau/T = k := by
  rw [← hs.eq,mul_div_cancel_right₀ _ ht.ne']

lemma angle (hs : Scale T k) (ht : 0 < T) (W : Field) :
    angleChange W T = stretch k⁻¹ W := by
  rw [← hs.speed ht]
  ext p
  simp only [angleChange,stretch_apply,inv_div]
  ring_nf

lemma angular_pde (hs : Scale T k) (h : DeficitPDE V W) (p : Pt) :
    2*V p.1*stretch k⁻¹ W p - stretch k⁻¹ W p ^ 2 =
      dx (dx (stretch k⁻¹ W)) p + k^2 * dy (dy (stretch k⁻¹ W)) p := by
  have hh := (stretch_equation_iff (f:=stretch k⁻¹ W) (V:=V) hs.pos).mp (by
    rwa [stretch_back hs.pos])
  linarith only [hh.2 p]

lemma avg (hs : Scale T k) (ht : 0 < T) (hf : Core tau F)
    (hp : ∀ p : Pt, 2*V p.1*F p - F p ^ 2 = dx (dx F) p + k^2 * dy (dy F) p)
    (hv : GraphDomain v) (d : ℝ) :
    stressDerivative V F T v d =
      (2*k^2 * pair Ang v.1.1 (dy (dy F)) + k^2*(d/T) * pair Ang (dy F) (dy F)) / tau := by
  let S := volume.restrict (region Ang)
  have i₁ : Integrable (fun p => v.1.2.1 p * dx F p) S :=
    hv.squares.2.1.integrable_mul hf.first.l2
  have i₂ : Integrable (fun p => v.1.2.2 p * dy F p) S :=
    hv.squares.2.2.1.integrable_mul hf.second.l2
  have i₃ : Integrable (fun p => v.1.1 p * dx (dx F) p) S :=
    hv.squares.1.integrable_mul hf.first.first.l2
  have i₄ : Integrable (fun p => v.1.1 p * dy (dy F) p) S :=
    hv.squares.1.integrable_mul hf.second.second.l2
  have i₅ : Integrable (fun p => dy F p * dy F p) S := hf.second.l2.integrable_mul hf.second.l2
  rw [stressDerivative,hs.speed ht]
  apply congrArg (· / tau)
  calc
    _ = ∫ p, (v.1.2.1 p * dx F p - k^2 * (v.1.2.2 p * dy F p)) +
        (v.1.1 p * dx (dx F) p + k^2 * (v.1.1 p * dy (dy F) p)) +
        k^2*(d/T) * (dy F p * dy F p) ∂S := by
      apply integral_congr_ae
      filter_upwards with p
      rw [hp]
      ring
    _ = _ := by
      have ex := ((first hv).ibp hf.first).1
      have ey := ((first hv).ibp hf.second).2
      erw [integral_add ((i₁.sub (i₂.const_mul (k^2))).add (i₃.add (i₄.const_mul (k^2))))
        (i₅.const_mul (k^2*(d/T))),integral_add (i₁.sub (i₂.const_mul (k^2))) (i₃.add (i₄.const_mul (k^2))),
        integral_sub i₁ (i₂.const_mul (k^2)),integral_add i₃ (i₄.const_mul (k^2))]
      simp only [integral_const_mul,pair,S] at ex ey ⊢
      linarith only [ex,congrArg (k^2 * ·) ey]

lemma physical_avg (hs : Scale T k) (ht : 0 < T) (hw : Core T W)
    (hp : DeficitPDE V W) (hv : GraphDomain v) (d : ℝ) :
    stressDerivative V (angleChange W T) T v d = T⁻¹ *
      (pair (some T) (dy W) (dy W) * (T⁻¹*d) -
      2 * pair (some T) (stretch k v.1.1) (K W)) := by
  have hi := hv.squares.1.stretch hs.pos hs.eq
  have h₁ := pair_stretch hi hw.second.second.l2 (inv_pos.mpr hs.pos) hs.inv
  have h₂ := pair_stretch hw.second.l2 hw.second.l2 (inv_pos.mpr hs.pos) hs.inv
  rw [stretch_inv hs.pos,inv_inv] at h₁
  rw [inv_inv] at h₂
  have hk : pair (some T) (stretch k v.1.1) (K W) =
      -pair (some T) (stretch k v.1.1) (dy (dy W)) := by
    simp only [pair,K,Pi.neg_apply,mul_neg,integral_neg]
  rw [angle hs ht,avg hs ht (hw.stretch hs.inv) (angular_pde hs hp) hv,
    ddy_stretch,dy_stretch,pair_smul_right,h₁,pair_smul,pair_smul_right,h₂,hk,← hs.eq]
  field_simp [hs.pos.ne',ht.ne']
  ring

end Tangential.StressGraph
