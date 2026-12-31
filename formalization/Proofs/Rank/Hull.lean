module
public import Proofs.Rank.Unit

/-! Linear tests for the convex hull. The supporting line to the quadratic
at the averaged parameter recovers the full rank-one coefficient. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open MeasureTheory Set

def Hull (c : Cells) (g : Line) (z : ℝ) :=
  ∀ u, Weighted u → ∀ a b r : ℝ,
    (∀ f y, Nice f → RankTest c.V f y (1/250) → a*pairing f u ≤ b+r*y) →
    a*pairing g u ≤ b+r*z

variable {c : Cells} {f g : Line} {z y : ℝ}

lemma Hull.param (h : Hull c g z) : z ∈ Icc (1/20:ℝ) (3/2) := by
  have h1 := h e e_weight 0 (-(1/20)) 1 (by
    intro _ _ _ ht; linarith only [ht.1.1])
  have h2 := h e e_weight 0 (3/2) (-1) (by
    intro _ _ _ ht; linarith only [ht.1.2])
  constructor <;> linarith

lemma Hull.first (h : Hull c g z) (hc : c.Lines) (hg : Nice g) :
    lineQ univ (fun x => c.V x - 2*g x) e ≤ 2*κCone*z-κCone^2-1/250 := by
  rw [e_weight.eval hc hg]
  have hb := h e e_weight (-2) (-core c e-κCone^2-1/250) (2*κCone)
  suffices hh : -2*pairing g e ≤ -core c e-κCone^2-1/250+2*κCone*z by linarith
  apply hb
  intro f y hf ht
  have ha : lineQ univ (fun x => c.V x-2*f x) e ≤ _ := ht.2.1
  rw [e_weight.eval hc hf] at ha
  linarith only [ha]

lemma Hull.test (h : Hull c g z) (hc : c.Lines) (hg : Nice g) : RankTest c.V g z (1/250) := by
  refine ⟨h.param,h.first hc hg,?_⟩
  intro u hu he
  have hw := weighted hu
  let M := lineMass univ u
  let p := proj u
  let b := core c u - 1/250*M + κCone^2*p^2 + z^2*(M-p^2)
  let r := 2*κCone*p^2-2*z*(M-p^2)
  have hi : 2*pairing g u ≤ b+r*z := by
    apply h u hw
    intro f y hf ht
    have h1 := ht.2.2 u hu he
    rw [hw.eval hc hf] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr (proj_le hw)) (sq_nonneg (y-z))
    unfold b r M p proj at *
    linarith only [h1,h2]
  rw [hw.eval hc hg]
  unfold b r M p proj at *
  linarith only [hi]

lemma Nice.midpoint (hf : Nice f) (hg : Nice g) : Nice (fun s => (f s+g s)/2) := by
  obtain ⟨M,hM⟩ := hf.bound
  obtain ⟨N,hN⟩ := hg.bound
  refine ⟨(hf.cont.add hg.cont).div_const _,(M+N)/2,fun s => ?_⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add (hM _) (hN _))) (by norm_num)

lemma Hull.midpoint (h1 : Hull c f y) (h2 : Hull c g z) (hf : Nice f) (hg : Nice g) :
    Hull c (fun s => (f s+g s)/2) ((y+z)/2) := by
  intro u hu a b r ha
  have he : pairing (fun s => (f s+g s)/2) u = (pairing f u+pairing g u)/2 := by
    unfold pairing
    simp_rw [div_mul_eq_mul_div,add_mul]
    rw [integral_div,integral_add (hu.mul hf) (hu.mul hg)]
  rw [he]
  linarith only [h1 u hu a b r ha,h2 u hu a b r ha]

end Tangential.Rank
