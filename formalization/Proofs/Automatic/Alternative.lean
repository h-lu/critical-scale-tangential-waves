module
public import Proofs.Automatic.Far

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {A : ℝ → Field} {a C B d K h : ℝ} {c : Cells} {u : Field}

/-- Exclusion of intermediate deficit sizes. -/
def Gap (g : Geometry) (A : ℝ → Field) (a C B : ℝ) :=
  ∃ t m : ℝ, 0 < t ∧ 0 < m ∧ ∀ b : Peak g A a C, b.h ≤ t → B ≤ b.m → m ≤ b.M

def Dichotomy (g : Geometry) (A : ℝ → Field) (B : ℝ) :=
  ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ Small fun h => ∀ u, g.Solution h u →
    g.supNorm (deficit A h u) < B ∨ g.Far A d K h u

lemma Gap.dichotomy (h : Gap g A a C B) (hg : g.Admissible) (hC : 0 < C)
    (hs : Small fun t => Selected g A t a C) (hB : 0 < B) : Dichotomy g A B := by
  obtain ⟨t,m,ht,hm,hg'⟩ := h
  obtain ⟨s,d,K,hs',hd,hK,hf⟩ := far_of_large (A:=A) (a:=a) hg hC hm
  obtain ⟨r,hr,hb⟩ := hs
  refine ⟨d,K,hd,hK,min r (min t s),lt_min hr (lt_min ht hs'),fun h hh u hu => ?_⟩
  have he := hb h ⟨hh.1,(lt_min_iff.mp hh.2).1⟩
  have hi := lt_min_iff.mp (lt_min_iff.mp hh.2).2
  apply or_iff_not_imp_left.mpr
  intro hn
  have hn' : ¬ g.equal u (A h) := by
    intro heq
    obtain ⟨x,hx,hx',_⟩ := Decay.max_deficit he.toPositive hu
    have hv := hB.trans_le (le_of_not_gt hn)
    rw [← hx',deficit,heq hx,sub_self,zero_div] at hv
    exact (lt_irrefl _ hv)
  let b : Peak g A a C := ⟨h,u,he,hu,hn'⟩
  exact hf b hi.2.le (hg' b hi.1.le (le_of_not_gt hn))

lemma far_excludes (s : Selected g A h a C) (hu : g.Solution h u)
    (hf : g.Far A d K h u) (hd : 0 < d) {r : ℝ} (hr : r ≤ d) :
    ¬g.CloseOrExterior (d/2) r u := by
  obtain ⟨x,hx,_,hm⟩ := Decay.max_deficit s.toPositive hu
  obtain ⟨hi,hu'⟩ := hf.2.2.1 x hx hm
  rintro (hc|hc)
  · have hl := (abs_le.mp (hc x hx)).1
    rw [Pi.sub_apply,Geometry.m] at hl
    linarith only [hu',hd,abs_nonneg (g.q x),hl]
  linarith only [hu',hd,hc _ hx (hr.trans hi)]

theorem automatic_of_gap (hg : g.Admissible) (hb : c.AmplitudeBound) (hC : 0 < C)
    (hs : Small fun h => Selected g A h a C) (hl : g.Localization c A)
    (hh : ∀ B : ℝ, g.Bmax c < B → Gap g A a C B) : g.Automatic c A := by
  intro B hB
  have hp := (Blowup.Bmax_pos hg hb).trans hB
  have hf := (hh B hB).dichotomy hg hC hs hp
  refine ⟨hf,?_⟩
  obtain ⟨d,K,hd,_,ht⟩ := hf
  let r := min d (g.r₀/2)
  have hr : r ∈ Ioo 0 g.r₀ := ⟨lt_min hd (half_pos hg.tubular.1),
    (min_le_right ..).trans_lt (half_lt_self hg.tubular.1)⟩
  have hc : Small fun h => ∀ u, g.Solution h u → g.CloseOrExterior (d/2) r u →
      g.supNorm (deficit A h u) < B := by
    apply small_iff.mpr
    filter_upwards [small_iff.mp ht,small_iff.mp hs] with h he hsel u hu hclose
    exact (he u hu).resolve_right (fun e => far_excludes hsel hu e hd (min_le_left ..) hclose)
  have hreg := (hl.2 B hp).2.1
  constructor
  · refine ⟨d/2,r,half_pos hd,hr,hc,fun M hM => ?_⟩
    obtain ⟨L,hL,hL'⟩ := hreg M hM
    refine ⟨L,hL,small_iff.mpr ?_⟩
    filter_upwards [small_iff.mp hc,small_iff.mp hL',small_iff.mp hs]
      with h he hv hsel u hu hclose
    exact hv u ⟨hu,fun _ hx => (hsel.sup hu _ hx).trans (he u hu hclose).le⟩
  intro H U hH hU he
  have hu : ∀ᶠ n in atTop, g.supNorm (deficit A (H n) (U n)) < B := by
    filter_upwards [hH.eventually (small_iff.mp ht),hU,he d hd] with n hn hs' he'
    exact (hn _ hs').resolve_right (fun e => he'.not_ge e.2.2.2.1)
  refine ⟨hu,fun M hM => ?_⟩
  obtain ⟨L,hL,hL'⟩ := hreg M hM
  refine ⟨L,hL,?_⟩
  filter_upwards [hH.eventually (small_iff.mp hL'),hH.eventually (small_iff.mp hs),hU,hu]
    with n hn hsel hs' he'
  exact hn _ ⟨hs',fun _ hx => (hsel.sup hs' _ hx).trans he'.le⟩

end Tangential.Wall.Automatic
