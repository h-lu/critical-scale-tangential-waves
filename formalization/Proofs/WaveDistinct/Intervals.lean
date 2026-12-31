module
public import Proofs.WaveSignal.Count

/-! Positioning an angular interval and enforcing strict descent despite small endpoint errors. -/
@[expose] public noncomputable section
namespace Tangential.WaveDistinct
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

lemma onto (hf : Continuous f) (hL : 0 < L) (hB : 0 < B) (hp : ∀ t, f (t+L) = f t + B) :
    Function.Surjective f := by
  let F := fun t => f t - t*(B/L)
  have hd : Function.Periodic F L := by
    intro t
    rw [show F (t+L) = _ from rfl]
    dsimp only [F]
    rw [hp,add_mul,mul_div_cancel₀ _ hL.ne']
    ring
  intro a
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hB a (f 0)
  have hv : a-k • B ∈ Icc (f 0) (f L) :=
    ⟨hk.1,hk.2.le.trans_eq (by simpa using (hp 0).symm)⟩
  obtain ⟨t,_,he⟩ := intermediate_value_Icc hL.le hf.continuousOn hv
  have hu := hd.zsmul k t
  refine ⟨t+k • L,?_⟩
  simp only [F,he,zsmul_eq_mul] at hu ⊢
  rw [add_mul,mul_assoc,mul_div_cancel₀ _ hL.ne'] at hu
  linarith

lemma hit (z : Circuit d h 1 I n) (δ : ℝ) :
    Function.Surjective (phase d h 1 I δ) :=
  onto (z.smooth δ).continuous z.length
    (mul_pos (Nat.cast_pos.mpr z.wind) tau_pos) (z.increment δ)

lemma upper (hf : Differentiable ℝ f) (hab : a < b)
    (hb : ∀ t ∈ Ioo a b, deriv f t ≤ e) : f b - f a ≤ e*(b-a) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab hf.continuous.continuousOn
    (fun t _ => (hf t).hasDerivAt)
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp (he.symm.trans_le (hb _ ht))

lemma descent (hf : Differentiable ℝ f) (hab : a < b) (hε : 0 < ε)
    (he : ∀ t ∈ Ioo a b, deriv f t ≤ ε)
    (hm : ∀ t ∈ Ioo ((3*a+b)/4) ((a+3*b)/4), deriv f t ≤ -(3*ε)) :
    f b < f a := by
  have ha := upper hf (show a < (3*a+b)/4 by linarith)
    (fun t ht => he t ⟨ht.1,by linarith [ht.2]⟩)
  have hb := upper hf (show (a+3*b)/4 < b by linarith)
    (fun t ht => he t ⟨by linarith [ht.1],ht.2⟩)
  have hh := upper hf (by linarith : (3*a+b)/4 < (a+3*b)/4) hm
  linarith only [ha,hb,hh,mul_pos hε (sub_pos.mpr hab)]

end Tangential.WaveDistinct
