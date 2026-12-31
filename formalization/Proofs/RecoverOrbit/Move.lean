module
public import Proofs.RecoverOrbit.Root

/-! Stability of the rotating profile under a small change of action, without dividing by its radius. -/
@[expose] public noncomputable section
namespace Tangential.RecoverOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma travel (u : Path d h 1 I) (v : Path d h 1 J) (hl : RateBound d h L) (δ t : ℝ) :
    |phase d h 1 I δ t - phase d h 1 J δ t| ≤ L*|I-J| * |t| := by
  have he := line_dist_le (fun t => (u.derivative δ t).sub (v.derivative δ t))
    (fun t => hl (h*t) I u.act J v.act) t 0
  simpa only [Pi.sub_apply,phase_zero,sub_self,sub_zero] using he

lemma root_dist {I J : ℝ} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    (bound I - bound J)^2 ≤ 2*|I-J| := by
  have he : bound I ^ 2 = 2*I := Real.sq_sqrt (by positivity)
  have hf : bound J ^ 2 = 2*J := Real.sq_sqrt (by positivity)
  have ht := sqrt_nonneg (2*I)
  have hu := sqrt_nonneg (2*J)
  change 0 ≤ bound I at ht
  change 0 ≤ bound J at hu
  rcases le_total (bound I) (bound J) with h|h
  · nlinarith only [he,hf,neg_le_abs (I-J),mul_le_mul_of_nonneg_left h ht]
  nlinarith only [he,hf,le_abs_self (I-J),mul_le_mul_of_nonneg_right h hu]

lemma polar_change (I J α β : ℝ) :
    ‖polar I α-polar J β‖ ≤ |bound I-bound J|+bound J*|α-β| := by
  have h₁ : ‖((cos α,sin α) : Pt)‖ ≤ 1 := by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_cos_le_one _,abs_sin_le_one _⟩
  have h₂ : ‖((cos α,sin α) : Pt) - (cos β,sin β)‖ ≤ |α-β| := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_cos_sub_cos_le ..,abs_sin_sub_sin_le ..⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (polar J α) _).trans
  rw [polar,polar,polar,← sub_smul,norm_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h₁) (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _))

lemma move (u : Path d h 1 I) (v : Path d h 1 J)
    (hL : 0 < L) (hl : RateBound d h L) (hK : 0 < K) (hk : ProfileBound d h K)
    (he : 0 < e) (h₁ : 2*|I-J| ≤ e^2) (h₂ : |I-J| ≤ h*e)
    (δ : ℝ) (hx : |x.1| ≤ g.ell/h) :
    |free d h I δ x - free d h J δ x| ≤ K*(1+bound I₀*(L*g.ell))*e := by
  have hr : |bound I-bound J| ≤ e := abs_le.mpr
    (abs_le_of_sq_le_sq' ((root_dist u.act.1 v.act.1).trans h₁) he.le)
  have ht := travel u v hl δ x.1
  have ht' : |phase d h 1 I δ x.1 - phase d h 1 J δ x.1| ≤ L*g.ell*e := by
    have hh := u.pos
    apply ht.trans
    refine le_trans (b:=L*(h*e)*(g.ell/h)) ?_ (by field_simp; exact le_of_eq (by ring))
    gcongr
  rw [free_eq,free_eq]
  apply (hk _ _ _ _ ((zed_act u.act.1 _ _ _ _).trans_le u.act.2)
    ((zed_act v.act.1 _ _ _ _).trans_le v.act.2)).trans
  rw [mul_assoc K,add_mul,one_mul,mul_assoc (bound I₀)]
  refine mul_le_mul_of_nonneg_left ((polar_change ..).trans (add_le_add hr
    (mul_le_mul ?_ ht' (abs_nonneg _) (sqrt_nonneg _)))) hK.le
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left v.act.2 zero_le_two)

end Tangential.RecoverOrbit
