module
public import Proofs.CylLow.Control

/-! Choosing the graph bound and the positive shift at the same small parameter. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


theorem controlled (d : Built g c A I₀) :
    ∃ a L C : ℝ, 0 < a ∧ 0 < L ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ ρ I n, Circuit d h ρ I n → ∀ δ,
        ∃ S : System c (g.ell/h) (met d h ρ) (pot d h ρ I δ), Control S a L C := by
  obtain ⟨a,b,L,ha,hb,hl,hu⟩ := uniform_shift d
  let R := 1+(b+2)*a⁻¹
  have hp : 0 < R := by unfold R; positivity
  let r := (R*32)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : R*(16*r) ≤ 1/2 := by unfold r; field_simp; norm_num
  refine ⟨a,L,2*R,ha,hl,by positivity,?_⟩
  filter_upwards [hu,small_metric d hr,small_metric d one_pos,nice d,bg_smooth d,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds d.geo.length)] with h hv hm h1 hn hs ht ρ I n z δ
  have hf := hv ρ I z.toPath δ
  specialize hm ρ z.slope
  obtain ⟨S,heq⟩ := CylForm.exists_system d.act.lines z.length (met_smooth d z.pos ρ)
    (z.pot_smooth (hs ρ z.slope) δ) ha hb hf hm (he.trans_lt (by norm_num))
  refine ⟨S,fun p => ?_,heq,hn ρ z.slope,h1 ρ z.slope,(one_le_div z.pos).mpr ht,
    inv_estimate ha hb (by rwa [heq]) hm he⟩
  rw [System.Z,heq]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (d.act.lines.isUpper.above p.1).le ha.le)
    1).trans (hf p).1

namespace Control
variable (ctl : Control S a L C)
include ctl

lemma W_bound (X : H T) : ‖S.W X‖ ≤ 2*‖X‖ := by
  refine (Wall.mult_norm S.root X).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  refine (BoundedContinuousFunction.norm_le two_pos.le).mpr fun p => ?_
  change ‖√(M p)‖ ≤ (2:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨two_pos.le,by linarith only [(ctl.met p).2]⟩

lemma sup (X : H T) (p : Pt) : |S.frame.B X p| ≤ 3*‖X‖ := by
  refine ((S.frame.B X).norm_coe_le_norm p).trans
    ((S.frame.B_bound X).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num,by linarith [inv_le_one_of_one_le₀ ctl.long]⟩

lemma sup_source (X : H T) (p : Pt) : |(M*(S.frame.B X:Field)) p| ≤ 6*‖X‖ := by
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_mul (mul_bound ctl.met p) (ctl.sup X p) (abs_nonneg _) two_pos.le).trans_eq
    (by ring)

end Control

end Tangential.CylLow
