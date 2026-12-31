module
public import Proofs.Upper.Invert

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry

structure Positive (g : Geometry) (A : ℝ → Field) (h a : ℝ) : Prop where
  geo : g.Admissible
  sol : g.Solution h (A h)
  pos : 0 < a
  gap : ∀ x ∈ g.closed, a ≤ g.Bh A h x

namespace Positive
variable {g : Geometry} {h a : ℝ} {A : ℝ → Field} {u : Field} (s : Positive g A h a)

include s
lemma hp : 0 < h := s.sol.1
lemma dom : Domain g.Ω := domain s.geo

lemma bh (x : Pt) (hx : x ∈ g.closed) : a*h ≤ A h x - g.p x :=
  (le_div_iff₀ s.hp).mp (s.gap x hx)

lemma ordered (hu : g.Solution h u) : ∀ x ∈ g.closed, u x ≤ A h x := by
  have hh := s.hp
  have ha := s.pos
  apply s.dom.compare hu.2.1 s.sol.2.1 hu.2.2.1 s.sol.2.2.1
    (show 0 < a*h/h^3 by positivity)
  intro x hx hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hh _)]
  have ht := s.bh _ (subset_closure hx)
  have he : a*h ≤ u x-g.p x + (A h x-g.p x) := by
    linarith only [ht,hv,mul_pos ha hh]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hv.le),
    s.sol.2.2.2 x hx,hu.2.2.2 x hx]

lemma nonneg (hu : g.Solution h u) (x : Pt) (hx : x ∈ g.closed) :
    0 ≤ deficit A h u x :=
  div_nonneg (sub_nonneg.mpr (s.ordered hu _ hx)) s.hp.le

lemma stable_of_eq (he : g.equal u (A h)) : g.SemiStable h u := by
  intro v _
  apply setIntegral_nonneg s.dom.opened.measurableSet
  intro x hx
  have hy := s.bh _ (subset_closure hx)
  have ht : 0 ≤ g.potential h u x := by
    rw [potential,he (subset_closure hx)]
    exact div_nonneg (mul_nonneg (by norm_num)
      ((mul_pos s.pos s.hp).le.trans hy)) s.hp.le
  exact add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg ht (sq_nonneg _))

lemma stable : g.SemiStable h (A h) := s.stable_of_eq (fun _ _ => rfl)

lemma deficit_cont (hu : g.Solution h u) : ContinuousOn (deficit A h u) g.closed :=
  (s.sol.2.1.1.continuousOn.sub hu.2.1.1.continuousOn).div_const _

lemma sup (hu : g.Solution h u) (x : Pt) (hx : x ∈ g.closed) :
    |deficit A h u x| ≤ g.supNorm (deficit A h u) :=
  le_csSup (s.geo.compact.image_of_continuousOn (s.deficit_cont hu).abs).bddAbove
    (mem_image_of_mem _ hx)

lemma away (hu : g.Solution h u) (hne : ¬ g.equal u (A h)) :
    a ≤ g.supNorm (deficit A h u) := by
  by_contra! ht
  have hw := deficit_solution s.geo s.sol hu
  have hd := s.dom.maximum hw.2.1 hw.2.2.1 (div_pos s.pos (sq_pos_of_pos s.hp))
    (fun x hx hp => by
      have hv := (le_abs_self _).trans ((s.sup hu _ (subset_closure hx)).trans ht.le)
      have hl := s.gap _ (subset_closure hx)
      have hb : a ≤ 2*g.Bh A h x - deficit A h u x := by linarith only [hl,hv]
      have he := hw.2.2.2 x hx
      unfold Geometry.residual at he
      rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos s.hp)]
      linarith only [he,mul_le_mul_of_nonneg_right hb hp.le])
  apply hne
  intro x hx
  have he : A h x - u x ≤ 0 * h := (div_le_iff₀ s.hp).mp (hd x hx)
  linarith only [s.ordered hu _ hx,he]

end Positive

end Tangential.Wall
