module
public import Proofs.Layer.Commutator

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Rates
namespace Model
variable {ι : Type*} (b : Model ι) {f : Field}

lemma rescaled (n : ℕ) (hf : ContDiff ℝ ∞ f) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    Higher b.Bound n (fun i => c i • dilate f (b.h i)) := by
  induction n generalizing f c with
  | zero =>
    refine ⟨fun i => (smooth_dilate hf (b.h i)).const_smul (c i),fun K _ hK => ?_⟩
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max 1 M,one_pos.trans_le (le_max_left ..),Holds.univ fun i x hx => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans
      ((hM _ hx).trans (le_max_right ..))
  | succ n ih =>
    have hh (i) : |c i * b.h i| ≤ 1 := by
      rw [abs_mul,abs_of_pos (b.pos i)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (b.one i)).trans (hc i)
    refine ⟨ih hf hc,?_,?_⟩
    · simp only [dx_smul,dx_dilate (hf.differentiable (by simp)),smul_smul]
      exact ih (dx_smooth hf) hh
    simp only [dy_smul,dy_dilate (hf.differentiable (by simp)),smul_smul]
    exact ih (dy_smooth hf) hh

lemma source_bounds (n : ℕ) : Higher b.Bound n b.source :=
  b.rescaled n b.ps (fun i => by rw [abs_of_pos (b.pos i)];exact b.one i)

lemma q_rescaled (n : ℕ) (hf : ContDiff ℝ ∞ f) :
    Higher b.Bound n (fun i => dilate f (b.h i)) := by
  simpa only [one_smul] using b.rescaled n hf (c:=fun _ => 1) (by simp)

lemma q_derivatives (n : ℕ) :
    Higher b.Bound n (fun i => dx (b.Q i)) ∧ Higher b.Bound n (fun i => dy (b.Q i)) := by
  simp only [Q,dx_smul,dy_smul,dx_dilate (b.qs.differentiable (by simp)),
    dy_dilate (b.qs.differentiable (by simp)),inv_smul_smul₀ (b.pos _).ne']
  exact ⟨b.q_rescaled n (dx_smooth b.qs),b.q_rescaled n (dy_smooth b.qs)⟩

lemma q_all (n : ℕ) : Higher b.Growth n b.Q := by
  induction n with
  | zero => exact ⟨b.q_smooth,b.q_growth⟩
  | succ n ih =>
    have h := b.q_derivatives n
    exact ⟨ih,h.1.map (fun _ t => t.growth),h.2.map (fun _ t => t.growth)⟩

lemma lap_u : b.Agree (fun i => lap (b.U i)) (b.U*b.U - b.Q*b.Q - b.source) := by
  intro i x hx
  dsimp only
  rw [b.pde i x hx]
  simp only [Pi.sub_apply,Pi.mul_apply,sq,b.q_eq,source,Pi.smul_apply,smul_eq_mul]
  rfl

lemma lap_control : b.Growth (fun i => lap (b.U i)) := by
  apply b.lap_u.growth
  refine Growth.sub ?_ (b.source_bounds 0).2.growth
  intro K hs hc
  obtain ⟨M,hM,hu⟩ := b.u_growth _ hs hc
  refine ⟨b.C*(M+1),mul_pos b.cp (by positivity),hu.map fun i x hx he => ?_⟩
  have hd := b.size i x (hs hx)
  have hv : |b.U i x + (|b.Q i x|)| ≤ (M+1)*b.W i x := by
    apply (abs_add_le ..).trans
    rw [abs_abs,add_mul,one_mul]
    exact add_le_add he (le_add_of_nonneg_left one_pos.le)
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [← sq,← sq]
  rw [← sq_abs (b.Q i x),sq_sub_sq,abs_mul,mul_assoc]
  exact mul_le_mul hv hd (abs_nonneg _) (mul_pos (by positivity) (b.wpos i x)).le |>.trans
    (mul_comm ..).le

end Model

end Tangential.Wall.Layer
