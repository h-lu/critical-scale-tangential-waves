module
public import Proofs.Localize.Transfer

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Shear
variable {S T O : Set Pt} {u v : Jet} {a : SupField} {η ζ F : Field} {p : Pt}

def chop (η : Field) (u : Jet) : Jet :=
  (η*u.1, η*u.2.1+dx η*u.1, η*u.2.2+dy η*u.1)

lemma Agree.chop (h : Agree S T O) (hη : Cut O η) (hu : HOne S u) :
    HOne T (Wall.chop η u) := by
  obtain ⟨hx,hy⟩ := (weak_iff h.first).mp hu.1
  have ht₁ (f : Field) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
      L S (fun p => fderiv ℝ f p (1,0)) := by
    simp only [← dx_eq (hf.differentiable (by simp) _)]
    exact (dx_smooth hf).continuous.memLp_of_hasCompactSupport
      (Trace.compact_x (hf.of_le (by simp)) hk)
  have ht₂ (f : Field) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
      L S (fun p => fderiv ℝ f p (0,1)) := by
    simp only [← dy_eq (hf.differentiable (by simp) _)]
    exact (dy_smooth hf).continuous.memLp_of_hasCompactSupport
      (Trace.compact_y (hf.of_le (by simp)) hk)
  exact ⟨(weak_iff h.second).mpr
    ⟨h.weak hη hη.x (fun _ => (dx_eq (hη.smooth.differentiable (by simp) _)).symm)
      ht₁ hu.2.1 hu.2.2.1 hx,
    h.weak hη hη.y (fun _ => (dy_eq (hη.smooth.differentiable (by simp) _)).symm)
      ht₂ hu.2.1 hu.2.2.2 hy⟩,
    h.image hη hu.2.1,(h.image hη hu.2.2.1).add (h.image hη.x hu.2.1),
    (h.image hη hu.2.2.2).add (h.image hη.y hu.2.1)⟩

lemma Patch.agree {c : Shear} (h : Patch S c O) (hs : IsOpen S) : Agree (c.dom S) Flat.D O :=
  ⟨c.opened hs,Flat.opened,h.opened,h.side_eq⟩

lemma chop_on (u : Jet) (h : ∀ᶠ q in 𝓝 p, η q = 1) :
    (chop η u).1 p = u.1 p ∧ (chop η u).2.1 p = u.2.1 p ∧ (chop η u).2.2 p = u.2.2 p := by
  obtain ⟨h₁,h₂,h₃⟩ := one_jet h
  simp [chop,h₁,h₂,h₃]

lemma chop_chop (u : Jet) (h : Cut O η) (hp : Padded η ζ) :
    chop η (chop ζ u) = chop η u := by
  refine Prod.ext (funext fun z => ?_) (Prod.ext (funext fun z => ?_) (funext fun z => ?_))
  all_goals
    by_cases hz : z ∈ tsupport η
    · obtain ⟨h₁,h₂,h₃⟩ := one_jet (hp z hz)
      simp [chop,h₁,h₂,h₃]
    obtain ⟨h₁,h₂,h₃⟩ := h.off hz
    simp [chop,h₁,h₂,h₃]

def LocalTest (T : Set Pt) (a : SupField) (u : Jet) (F η : Field) :=
  ∀ v : Jet, HOne T v →
    (∫ p in T, tan a u p * tan a (chop η v) p) +
    (∫ p in T, u.2.2 p * (chop η v).2.2 p) =
    ∫ p in T, (η*F) p * v.1 p

lemma Agree.localize (h : Agree S T O) (hη : Cut O η)
    (hp : Padded η ζ) (he : Eqn S a u F) : LocalTest T a (Wall.chop ζ u) F η := by
  intro v hv
  have hh := he _ (h.symm.chop hη hv)
  have hx (p : Pt) : tan a u p * tan a (Wall.chop η v) p =
      tan a (Wall.chop ζ u) p * tan a (Wall.chop η v) p := by
    by_cases hz : p ∈ tsupport η
    · obtain ⟨h₁,h₂,h₃⟩ := one_jet (hp p hz)
      simp [tan,Wall.chop,h₁,h₂,h₃]
    obtain ⟨h₁,h₂,h₃⟩ := hη.off hz
    simp [tan,Wall.chop,h₁,h₂,h₃]
  have hy (p : Pt) : u.2.2 p * (Wall.chop η v).2.2 p =
      (Wall.chop ζ u).2.2 p * (Wall.chop η v).2.2 p := by
    by_cases hz : p ∈ tsupport η
    · rw [(chop_on u (hp p hz)).2.2]
    obtain ⟨h₁,_,h₃⟩ := hη.off hz
    simp [Wall.chop,h₁,h₃]
  rw [h.transfer _ (fun p hn => ?_),h.transfer _ (fun p hn => ?_),
    h.transfer _ (fun p hn => ?_)] at hh
  · simp only [hx,hy,show ∀ p, F p * (Wall.chop η v).1 p = (η*F) p * v.1 p from
      fun p => by simp [Wall.chop];ring] at hh
    exact hh
  all_goals simp [tan,Wall.chop,hη.zero hn,hη.x.zero hn,hη.y.zero hn]


end Tangential.Wall
