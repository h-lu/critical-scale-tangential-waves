module
public import Proofs.CylTrack.Power
public import Proofs.Upper.Selection

/-! Continuity of the chosen upper branch from Neumann comparison at two positive scales. -/
@[expose] public noncomputable section
namespace Tangential.CylVary
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ} {u v M V : Field} {S : Set Pt} {X : ℝ → Pt}


open Wall

lemma sub_bound (hg : g.Admissible) (hu : Classical g.Ω u) (hv : Classical g.Ω v)
    (hn : Neumann g.Ω u) (hm : Neumann g.Ω v) (ha : 0 < a) (hh : 0 < h)
    (hB : 0 ≤ B) (hV : ∀ x ∈ g.Ω, a ≤ V x)
    (he : ∀ x ∈ g.Ω, V x*(u x-v x) ≤ h*(lap u x - lap v x) + B) :
    ∀ x ∈ g.closed, u x - v x ≤ B/a := by
  obtain ⟨hc,hd,hl⟩ := (domain hg).shift_const hv hm (B/a)
  have ht := (domain hg).compare hu hc hn hd (div_pos ha hh) (by
    intro x hx hx'
    simp only [Pi.add_apply] at hx' ⊢
    rw [hl _ hx,div_mul_eq_mul_div,div_le_iff₀ hh,mul_comm _ h,mul_sub,mul_add,
      mul_div_cancel₀ _ ha.ne']
    have hf := mul_le_mul_of_nonneg_right (hV x hx) (show 0 ≤ u x - v x from
      sub_nonneg.mpr ((le_add_of_nonneg_right (div_nonneg hB ha.le)).trans hx'.le))
    linarith only [hf,he x hx])
  intro x hx
  exact sub_le_iff_le_add'.mpr (ht x hx)

lemma lap_bound (s : Positive g A h a) : ∃ C > 0, ∀ x ∈ g.Ω, |lap (A h) x| ≤ C := by
  have hh := s.hp
  have hc : ContinuousOn (fun x => ((A h x - g.p x)^2 - (g.q x)^2)/h^3) g.closed :=
    (((s.sol.2.1.1.continuousOn.sub s.geo.smooth_p.continuousOn).pow 2).sub
      (s.geo.smooth_q.continuousOn.pow 2)).div_const _
  obtain ⟨C,hC⟩ := s.geo.compact.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,fun x hx => ?_⟩
  have he : lap (A h) x = ((A h x - g.p x)^2 - (g.q x)^2)/h^3 := by
    rw [eq_div_iff (by positivity)]
    linarith only [s.sol.2.2.2 x hx]
  rw [he,← Real.norm_eq_abs]
  exact (hC x (subset_closure hx)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

lemma branch_bound (s : Positive g A h a) (u : Positive g A t a)
    (hc : 0 < C) (hl : ∀ x ∈ g.Ω, |lap (A h) x| ≤ C) :
    ∀ x ∈ g.closed, |A t x - A h x| ≤ |t^3-h^3| * C / (a*h) := by
  let V := fun x => A t x - g.p x + (A h x - g.p x)
  have hp := mul_pos s.pos s.hp
  have hv (x) (hx : x ∈ g.Ω) : a*h ≤ V x := le_add_of_nonneg_of_le
    ((mul_pos u.pos u.hp).le.trans (u.bh x (subset_closure hx))) (s.bh x (subset_closure hx))
  have he (x) (hx : x ∈ g.Ω) :
      |V x * (A t x - A h x) - t^3*(lap (A t) x - lap (A h) x)| ≤ |t^3-h^3| * C := by
    have hh : V x * (A t x - A h x) - t^3*(lap (A t) x - lap (A h) x) =
        (t^3-h^3)*lap (A h) x := by
      unfold V
      linear_combination u.sol.2.2.2 x hx - s.sol.2.2.2 x hx
    rw [hh,abs_mul]
    exact mul_le_mul_of_nonneg_left (hl x hx) (abs_nonneg _)
  have hb : 0 ≤ |t^3-h^3| * C := by positivity
  intro x hx
  rw [abs_sub_le_iff]
  exact ⟨sub_bound s.geo u.sol.2.1 s.sol.2.1 u.sol.2.2.1 s.sol.2.2.1 hp
    (pow_pos u.hp 3) hb hv (fun x hx => by linarith only [(abs_le.mp (he x hx)).2]) x hx,
    sub_bound s.geo s.sol.2.1 u.sol.2.1 s.sol.2.2.1 u.sol.2.2.1 hp
      (pow_pos u.hp 3) hb hv (fun x hx => by linarith only [(abs_le.mp (he x hx)).1]) x hx⟩

end Tangential.CylVary
