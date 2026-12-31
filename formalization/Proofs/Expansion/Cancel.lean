module
public import Proofs.Expansion.Limit

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

open Rates
variable {δ : ℝ} {F : Data} {f u v : Field} {n : ℕ}

lemma identify (h : ∀ p, HasFDerivAt f (differential u v p) p) : dx f = u ∧ dy f = v := by
  constructor <;> funext p
  · rw [dx_eq (h p).differentiableAt,(h p).fderiv]
    simp [differential]
  rw [dy_eq (h p).differentiableAt,(h p).fderiv]
  simp [differential]

lemma derivatives (hd : 0 < δ) (hs : ∀ t, ContDiff ℝ ∞ (F t)) (hf : First F f)
    (hx : Series δ (Dx F)) (hy : Series δ (Dy F)) :
    Differentiable ℝ f ∧ First (Dx F) (dx f) ∧ First (Dy F) (dy f) := by
  obtain ⟨u,hu,_⟩ := hx.extract hd
  obtain ⟨v,hv,_⟩ := hy.extract hd
  have he := diff_limit hd hs hf hx hy hu hv
  obtain ⟨rfl,rfl⟩ := identify he
  exact ⟨fun p => (he p).differentiableAt,hu,hv⟩

lemma Series.cancel (h : Series δ (liftBy (n+1) F)) (hd : 0 < δ)
    (he : First (liftBy (n+1) F) 0) : Series δ (liftBy n F) := by
  apply (h.tail hd he).2.congr
  filter_upwards [small_one] with t ht
  simp only [rem,liftBy,sub_zero,pow_succ',mul_smul,inv_smul_smul₀ ht.1.ne']

lemma cancel_poles (hd : 0 < δ) (hs : ∀ t, ContDiff ℝ ∞ (F t)) (h : Series δ F)
    (hx : Series δ (liftBy n (Dx F))) (hy : Series δ (liftBy n (Dy F))) :
    Series δ (Dx F) ∧ Series δ (Dy F) := by
  induction n with
  | zero => simpa using And.intro hx hy
  | succ n ih =>
    have hr (t : ℝ) : ContDiff ℝ ∞ (liftBy (n+1) F t) := (hs t).const_smul (t^(n+1))
    obtain ⟨f,hf,_⟩ := h.extract hd
    have he : First (liftBy (n+1) F) 0 := by
      intro p
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa [liftBy] using (ht.pow (n+1)).smul (hf p)
    have ex : Dx (liftBy (n+1) F) = liftBy (n+1) (Dx F) := by
      funext t
      simp [Dx,liftBy]
    have ey : Dy (liftBy (n+1) F) = liftBy (n+1) (Dy F) := by
      funext t
      simp [Dy,liftBy]
    have ht := derivatives hd hr he (ex.symm ▸ hx) (ey.symm ▸ hy)
    have h₁ : dx 0 = 0 := by funext p; simp [dx]
    have h₂ : dy 0 = 0 := by funext p; simp [dy]
    rw [ex,ey,h₁,h₂] at ht
    exact ih (hx.cancel hd ht.2.1) (hy.cancel hd ht.2.2)

lemma regular (hd : 0 < δ) (h : Series δ F) (k : Higher (Laurent δ) n F) :
    Higher (Series δ) n F := by
  induction n generalizing F with
  | zero => exact ⟨k.1,h⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := k.2.1.base.2
    obtain ⟨j,hj⟩ := k.2.2.base.2
    have hx : Series δ (liftBy (i+j) (Dx F)) := by rw [add_comm,lift_add]; exact hi.lift _
    have hy : Series δ (liftBy (i+j) (Dy F)) := by rw [lift_add]; exact hj.lift _
    have hu := cancel_poles hd k.base.1 h hx hy
    exact ⟨ih h k.1,ih hu.1 k.2.1,ih hu.2 k.2.2⟩

end Tangential.Wall.Expansion
