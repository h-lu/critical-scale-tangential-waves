module
public import Proofs.Branch.Equation
public import Proofs.Mixture.Eigenvalue
public import Proofs.Rank.Charge

/-! Strict log-concavity of the positive mode. The signed Wronskian
decreases to zero on the right half-line. -/
@[expose] public noncomputable section
namespace Tangential.Cells
open Set Filter
open scoped Topology ContDiff

def logSlope (c : Cells) : Line := fun s => -(deriv c.φ s / c.φ s)

namespace Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma phi_pos (s : ℝ) : 0 < c.φ s := hc.lower_mode.2.2 s
lemma phi_smooth : ContDiff ℝ ∞ c.φ := hc.lower_mode.1.smooth hc.2.1

lemma wr_phi (s : ℝ) : HasDerivAt (wr c.φ (deriv c.φ))
    (-2*deriv c.lower s*c.φ s^2) s := by
  have h := hc.lower_mode.1
  have he : deriv (deriv c.φ) = fun t => (2*c.lower t-(-c.a))*c.φ t :=
    funext fun _ => (h.dd _).deriv
  have h1 := (hc.2.1.smooth.differentiable (by simp) s).hasDerivAt
  have hd := (((h1.const_mul 2).sub_const ((-c.a))).fun_mul (h.du s))
  rw [← he] at hd
  convert wr_deriv (h.du s).differentiableAt (h.dd s).differentiableAt (h.dd s) hd using 1
  ring

lemma wr_phi_pos (s : ℝ) (hs : 0 ≤ s) : 0 < wr c.φ (deriv c.φ) s := by
  have h := hc.lower_mode.1
  have ht := h.limits hc.lower_confines
  have hd : StrictAntiOn (wr c.φ (deriv c.φ)) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun s _ => (hc.wr_phi s).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    rw [(hc.wr_phi t).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      ((hc.2.2.2.2.2.2.2.1 t ht).2)) (sq_pos_of_pos (hc.phi_pos t))
  exact strictAnti_tendsto_pos hd (wr_lim ht
    ⟨ht.2,(h.second_decay hc.lower_confines hc.2.1).limit⟩) s hs

lemma logSlope_smooth : ContDiff ℝ ∞ c.logSlope :=
  (((show ContDiff ℝ (∞+1) c.φ by simpa using hc.phi_smooth).deriv').div hc.phi_smooth (fun t => (hc.phi_pos t).ne')).neg

lemma phi_center : deriv c.φ 0 = 0 :=
  hc.lower_mode.1.center hc.lower_confines (hc.phi_pos _).ne'
lemma phi_even (t : ℝ) : c.φ (-t) = c.φ t := by
  have hh := hc.lower_mode.1
  obtain ⟨a,ha⟩ := (hh.reflect hc.lower_confines).simple hc.lower_confines hh
  have h1 : a = 1 := by
    apply mul_right_cancel₀ (hc.phi_pos 0).ne'
    simpa using (congrFun ha 0).symm
  rw [h1,one_smul] at ha
  exact congrFun ha t

lemma logSlope_zero : c.logSlope 0 = 0 := by simp [logSlope,hc.phi_center]

lemma logSlope_deriv (t : ℝ) : HasDerivAt c.logSlope
    (wr c.φ (deriv c.φ) t / c.φ t ^ 2) t := by
  have h := hc.lower_mode.1
  convert (((h.dd t).differentiableAt.hasDerivAt).fun_div (h.du t) (hc.phi_pos t).ne').fun_neg
    using 1 <;> try rfl
  unfold wr; ring

lemma logSlope_rising (t : ℝ) (ht : 0 ≤ t) : 0 < deriv c.logSlope t := by
  rw [(hc.logSlope_deriv t).deriv]
  exact div_pos (hc.wr_phi_pos t ht) (sq_pos_of_pos (hc.phi_pos t))

lemma logSlope_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ c.logSlope s := by
  have hm : MonotoneOn c.logSlope (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hc.logSlope_smooth.continuous.continuousOn
      (hc.logSlope_smooth.differentiable (by simp)).differentiableOn
      (fun x hx => (hc.logSlope_rising x (interior_subset hx)).le)
  exact hc.logSlope_zero.ge.trans (hm self_mem_Ici hs hs)

lemma phi_decreasing : AntitoneOn c.φ (Ici 0) := by
  have hd := hc.phi_smooth.differentiable (by simp)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
  intro s hs
  have hh := hc.logSlope_nonneg s (interior_subset hs)
  rw [logSlope,neg_nonneg,div_nonpos_iff] at hh
  exact hh.elim (fun h => ((hc.phi_pos _).not_ge h.2).elim) (fun h => h.1)


lemma logSlope_increasing : StrictMonoOn c.logSlope (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) hc.logSlope_smooth.continuous.continuousOn
    fun t h => hc.logSlope_rising t (interior_subset h)

lemma phi_rapid : Data.RapidLine c.φ := ⟨hc.lower_mode.1.decay hc.lower_confines⟩

end Lines
end Tangential.Cells
