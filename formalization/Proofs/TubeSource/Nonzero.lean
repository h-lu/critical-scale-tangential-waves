module
public import Proofs.TubeSource.Cancellation

/-! A nonzero smooth representative and the unforced equation beyond the normal support. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

namespace ClassicalMode
variable (k : ClassicalMode g h R V η w f)
include k

lemma outside_band {p : Pt} (hp : p ∈ cover g h) (hh : p.2 ∉ band h) :
    TubeLap.op h V f (chart g h p) = 0 := by
  have hr := TubeLap.base k.setup
  have he := k.inner_equation hp
  have hz : rhs g h R V f p = 0 := by
    simp only [rhs,hr.zero p hh,(hr.velocity k.setup).zero p hh,
      (hr.action k.setup k.potential).zero p hh,mul_zero,add_zero]
  rw [hz,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (factor_pos k.setup.geo hp).ne')

lemma far {x : Pt} (hx : x ∈ g.Ω) (hd : 2 * √h < g.distCurve x) :
    TubeLap.op h V f x = 0 := by
  by_cases ho : x ∈ zone g
  · obtain ⟨p,hp,rfl⟩ := coordinates k.setup.toTube ho
    rw [distance k.setup.geo hp] at hd
    exact k.outside_band hp (fun hm => hd.not_ge (band_bound k.setup.pos hm))
  exact k.exterior hx ho

lemma norm_eq : sqMass g.Ω f = g.mass w.1 :=
  integral_congr_ae (k.val.mono fun _ h => congrArg (· ^ 2) h)

lemma positive (hp : 0 < g.reflectedMass η w) : 0 < sqMass g.Ω f := by
  rw [k.norm_eq]
  by_contra! hz
  have he : g.mass w.1 = 0 := le_antisymm hz (mass_sq_nonneg _ _)
  obtain ⟨_,_,hb⟩ := mass_bound k.setup.geo
  have ht := hb _ _ _ k.setup k.domain
  rw [he,mul_zero] at ht
  have he' : g.mass w.2 = 0 := le_antisymm ht (mass_sq_nonneg _ _)
  rw [Geometry.reflectedMass,he,he',mean,mul_zero,mul_zero,add_zero] at hp
  exact lt_irrefl _ hp

lemma nonzero (hp : 0 < g.reflectedMass η w) : ∃ x ∈ g.Ω, f x ≠ 0 := by
  by_contra! he
  exact (k.positive hp).ne' (setIntegral_eq_zero_of_forall_eq_zero
    fun x hx => by rw [he x hx]; norm_num)

end ClassicalMode

end Tangential.TubeSource
