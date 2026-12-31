module
public import Proofs.CylNear.Axis

/-! The full bounded frozen kernel lies in the two limiting moving columns, also at zero. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}

open Wall.Blowup
variable {q : ℕ → Section d B R} {α : ℝ} {z : ℕ → ℝ} {p : ℕ → Pt}


lemma angular_column (d : Built g c A I₀) (hr : ρ ∈ Icc (0:ℝ) 1)
    (hi : I ∈ Icc 0 I₀) (y α : ℝ) (x : Pt) :
    deriv (fun θ => g.Wpath c ρ y x.1 θ I) (g.Kpath c (ρ,y,I)*x.2+α) =
      √(2*I)*leadE d ρ y I α et x := by
  let t := g.Kpath c (ρ,y,I)*x.2+α
  let L : ℝ → WPoint := fun r => (ρ,y,x.1,polar I r)
  have hg : (fun θ => g.Wpath c ρ y x.1 θ I) = d.coeff.W 0 ∘ L :=
    funext fun θ => (d.coeff.leading d.act d.geo d.range.2 hr y x.1 θ hi).symm
  have hu : HasDerivAt L (0,0,0,rot (polar I t)) t :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk (polar_deriv I t)))
  rw [dir_t] at hu
  have hl : L t ∈ wRange I₀ := ⟨hr,(PhaseDisk.act_eq hi.1 _).trans_le hi.2⟩
  have he := ((d.profile.reg 0 _ hl).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hu
  rw [map_smul,smul_eq_mul] at he
  rw [hg]
  exact he.deriv

lemma kernel (d : Built g c A I₀) (hr : ρ ∈ Icc (0:ℝ) 1)
    (hi : I ∈ Icc 0 I₀)
    (hf : BoundedField f ∧ ContDiff ℝ 2 f ∧ ∀ x, -lap f x + frozen g c ρ y I α x*f x = 0) :
    ∃ a b : ℝ, ∀ x, f x = a * leadE d ρ y I α er x + b * leadE d ρ y I α et x := by
  have hv := (d.act.frozen g d.geo ρ hr y I ⟨hi.1,hi.2.trans_lt d.range.2⟩ α f).mp hf
  split at hv
  · obtain ⟨b,hb⟩ := hv
    refine ⟨0,b*√(2*I),fun x => ?_⟩
    rw [hb,angular_column d hr hi,zero_mul,zero_add,mul_assoc]
  next hn =>
    have he := le_antisymm (not_lt.mp hn) hi.1
    subst I
    obtain ⟨u,v,h⟩ := hv
    obtain ⟨m,hm,hh⟩ := axis_columns d hr y α
    refine ⟨(u*cos α-v*sin α)/m,-(u*sin α+v*cos α)/m,fun x => ?_⟩
    rw [h,(hh x).1,(hh x).2,cos_add,sin_add]
    field_simp
    linear_combination -(g.φpath c ρ y x.1 *
      (u * cos (g.Kpath c (ρ,y,0)*x.2) + v * sin (g.Kpath c (ρ,y,0)*x.2))) * sin_sq_add_cos_sq α

theorem Limit.nonzero (H : Limit q s ρ y I α) :
    ∃ (σ : ℕ → ℕ) (a b : ℝ), StrictMono σ ∧
      Follows (fun j => (q (σ j)).sol)
        (a • leadE d ρ y I α er + b • leadE d ρ y I α et) ∧
      (a ≠ 0 ∨ b ≠ 0) := by
  obtain ⟨σ,f,hσ,hf,hk,hs⟩ := H.compact
  obtain ⟨a,b,hab⟩ := kernel d H.slope H.act hk
  refine ⟨σ,a,b,hσ,?_,?_⟩
  · rwa [show a • leadE d ρ y I α er + b • leadE d ρ y I α et = f from (funext hab).symm]
  · by_contra! h
    simp only [hab,h.1,h.2,zero_mul,add_zero] at hs
    exact zero_lt_one.not_ge hs

end Tangential.CylNear
