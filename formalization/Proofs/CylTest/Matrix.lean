module
public import Proofs.CylTest.Signal

/-! Green's identity for the matrix of observations of the two moving columns. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}

variable (w : Section d B R)


def entry (v k : Pt) := flux w v * col w k - dual w v * dy (col w k)

lemma derivative_b (hk : k = er ∨ k = et) : Bound B (dy (col w k)) :=
  (w.b.fields _ _ hk).2.2.1

lemma entry_cont (v k : Pt) : Continuous (entry w v k) :=
  (((flux_reg w v).reg.mul (col_reg w k).reg).sub
    ((dual_reg w v).reg.mul (col_reg w k).second.reg)).continuous

lemma entry_bound (hv : v = er ∨ v = et) (hk : k = er ∨ k = et) :
    Bound (B*B+2*B*B) (entry w v k) :=
  ((flux_b w hv).right (col_b w hk).sup).sub ((dual_b w hv).right (derivative_b w hk).sup)

lemma dual_form (hv : v = er ∨ v = et) :
    FormPartial (some (length w)) (0,1) (transverse (wt w)*dual w v)
      (dy (transverse (wt w)*dual w v)) := by
  obtain ⟨C,hC⟩ := (wt_cycle w).bound (period_pos w)
  obtain ⟨D,hD⟩ := (wt_cycle w).der.bound (period_pos w)
  have h₁ : Bound (C*(2*B)) (transverse (wt w)*dual w v) :=
    (dual_b w hv).left fun x => hC x.2
  refine form_y (period_pos w) ((wt_cycle w).smooth.mul (dual_reg w v)) h₁
    (D:=D*(2*B)+C*B) ?_
  rw [dy_mul (wt_cycle w).smooth.diff (dual_reg w v).diff,dy_transverse]
  have h₂ : Bound B (dy (dual w v)) := (w.b.fields _ _ hv).2.2.2
  exact ((dual_b w hv).left fun x => hD x.2).add (h₂.left fun x => hC x.2)

lemma split_test (v : Pt) : test w v =
    dy (transverse (wt w)*dual w v) + transverse (wt w)*flux w v := by
  rw [dy_mul (wt_cycle w).smooth.diff (dual_reg w v).diff,dy_transverse]
  change transverse (wt w)*(dy (dual w v) + flux w v) + transverse (deriv (wt w))*dual w v = _
  ring

lemma matrix (hv : v = er ∨ v = et) (hk : k = er ∨ k = et) :
    obs w v (col w k) =
      ∫ x in region (some (length w)), (transverse (wt w)*entry w v k) x := by
  have hu := dual_form w hv
  have hf := form_y (period_pos w) (col_reg w k) (col_b w hk) (derivative_b w hk)
  have hj := (wt_cycle w).weighted (period_pos w)
    ((flux_b w hv).l2 (flux_reg w v).reg.continuous (length w))
  rw [obs,split_test,pair_add hu.derL2 hj hf.valL2,
    entry,mul_sub,← mul_assoc,← mul_assoc,
    integral_sub' (hj.integrable_mul hf.valL2) (hu.valL2.integrable_mul hf.derL2)]
  have he := CylSize.by_parts hu hf
  simp only [pair,Pi.mul_apply] at he ⊢
  linarith only [he]

lemma entry_le (hv : v = er ∨ v = et) (hk : k = er ∨ k = et)
    (he : ∀ t, cut (entry w v k) t ≤ a) :
    obs w v (col w k) ≤ a := by
  rw [matrix w hv hk]
  exact average_le (period_pos w) (entry_cont w v k) (entry_bound w hv hk) he w.t

end Tangential.CylTest
