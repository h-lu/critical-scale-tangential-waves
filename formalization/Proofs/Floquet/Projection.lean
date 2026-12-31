module
public import Proofs.Floquet.Resolution

/-! Finite projections in the actual weak form domain. Completeness
in mass and the lower form bound suffice for the lower min–max estimate. -/
public noncomputable section
namespace Tangential.Floquet.Resolution
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
variable {T β a : ℝ} {U : Field} (r : Resolution T β U) {f : CJet} {x : Space T}
  {ι : Type*} {j : ι → ℕ} {s : Finset ι} {z : ι → ℂ}

lemma inner_projection (hz : ∀ i ∈ s, r.coef x (j i) = z i) :
    (⟪x,r.vecSum j s z⟫_ℂ).re = ∑ i ∈ s, ‖z i‖^2 := by
  rw [vecSum,inner_sum,Complex.re_sum]
  exact Finset.sum_congr rfl (fun i hi => r.inner_sum_term _ _ (hz i hi))

lemma vec_norm (hj : Function.Injective j) (s : Finset ι) (z : ι → ℂ) :
    ‖r.vecSum j s z‖^2 = ∑ i ∈ s, ‖z i‖^2 := by
  have he := r.inner_projection (x:=r.vecSum j s z) (j:=j) (s:=s) (z:=z)
    (fun i hi => r.coef_sum hj z hi)
  rwa [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] at he

lemma E_projection (hf : TwistDomain T β f) (hx : Rep r.k x f.1)
    (hz : ∀ i ∈ s, r.coef x (j i) = z i) :
    E T U f (r.jetSum j s z) = ∑ i ∈ s, r.l (j i) * ‖z i‖^2 := by
  rw [jetSum,E_sum r.matched hf s (fun i _ => (r.dom (j i)).smul _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← cjet_smul,green_weak r.matched hf ((r.mode (j i)).1.smul (z i)) hx ((r.rep _).smul _)]
  rw [r.inner_sum_term _ _ (hz i hi)]

lemma jet_Q (hj : Function.Injective j) (s : Finset ι) (z : ι → ℂ) :
    twistQ T U (r.jetSum j s z) = ∑ i ∈ s, r.l (j i) * ‖z i‖^2 := by
  rw [← E_self r.matched (r.domSum j s z)]
  exact r.E_projection (r.domSum ..) (r.repSum ..) (fun i hi => r.coef_sum hj z hi)

lemma jet_mass (hj : Function.Injective j) (s : Finset ι) (z : ι → ℂ) :
    twistMass T (r.jetSum j s z) = ∑ i ∈ s, ‖z i‖^2 := by
  rw [(r.repSum j s z).mass,r.vec_norm hj]

lemma below_sum [Fintype ι] (hj : Function.Injective j) (ha : ∀ i, r.l (j i) < a)
    (hz : z ≠ 0) : twistBelow T β U a (r.jetSum j Finset.univ z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hp : 0 < ‖z i‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  refine ⟨r.domSum ..,?_,?_⟩
  · rw [r.jet_mass hj]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,hp⟩
  rw [r.jet_Q hj,r.jet_mass hj,Finset.mul_sum]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (ha i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (ha i) hp⟩

lemma partial_bound (hf : TwistDomain T β f) (hx : Rep r.k x f.1)
    (ho : ∀ i, r.l i < a → r.coef x i = 0) {B : ℝ} (hb : ∀ p, -B ≤ 2*U p)
    (s : Finset ℕ) :
    a*‖x‖^2 + (-B-a)*‖x - r.vecSum id s (r.coef x)‖^2 ≤ twistQ T U f := by
  let z := r.coef x
  let y := r.vecSum id s z
  let g := r.jetSum id s z
  have hg := r.domSum id s z
  have hy := r.repSum id s z
  have hR := Q_lower r.matched (hf.sub hg) (hx.sub hy) hb
  rw [Q_sub r.matched hf hg,r.jet_Q Function.injective_id,r.E_projection hf hx
    (z:=z) (j:=id) (s:=s) (fun _ _ => rfl)] at hR
  have he : ‖x-y‖^2 = ‖x‖^2 - ∑ i ∈ s, ‖z i‖^2 := by
    rw [norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,r.inner_projection (j:=id)
      (z:=z) (s:=s) (x:=x) (fun _ _ => rfl),r.vec_norm Function.injective_id]
    ring
  have hA : a*(∑ i ∈ s, ‖z i‖^2) ≤ ∑ i ∈ s, r.l (id i) * ‖z i‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rcases le_or_gt a (r.l i) with h|h
    · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    simp [z,ho i h]
  change a*‖x‖^2 + (-B-a)*‖x-y‖^2 ≤ _
  change -B*‖x-y‖^2 ≤ _ at hR
  linarith only [hR,hA,congrArg (a*·) he]

lemma lower (hf : TwistDomain T β f) (hx : Rep r.k x f.1)
    (ho : ∀ i, r.l i < a → r.coef x i = 0) : a*twistMass T f ≤ twistQ T U f := by
  obtain ⟨B,hB⟩ := r.matched.2.2
  have hb (p : Pt) : -(2*B) ≤ 2*U p := by
    linarith only [(abs_le.mp (hB p trivial)).1,abs_nonneg p.1]
  have ht : Tendsto (fun s => r.vecSum id s (r.coef x)) atTop (𝓝 x) := by
    have hh := r.basis.hasSum_repr x
    simp only [HilbertBasis.repr_apply_apply] at hh
    exact hh
  have hn := tendsto_const_nhds (x:=a*‖x‖^2) |>.add
    (((tendsto_const_nhds (x:=x)).sub ht).norm.pow 2 |>.const_mul (-(2*B)-a))
  rw [hx.mass]
  simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
    le_of_tendsto hn (Eventually.of_forall (r.partial_bound hf hx ho hb))

end Tangential.Floquet.Resolution
