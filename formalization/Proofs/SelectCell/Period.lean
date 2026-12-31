module
public import Proofs.SelectCell.Identify

/-! One full frozen period averages the kinetic section independently of the translation. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

open PhaseBuild

lemma kinetic_cont (hc : c.Lines) (hw : Matched (c.U W)) : Continuous (kinetic W) := by
  rcases (hc.matched_iff W).mp hw with rfl|hu
  · rw [show kinetic 0 = (0:Line) by ext t; simp [kinetic]]
    exact continuous_const
  obtain ⟨_,_,hy,_,_,hyy⟩ := hu.normals hc.isUpper
  have hd := diff_dy hu.1.1
  have he : NormalDecay (dy (dy W * dy W)) := by
    rw [dy_mul hd hd]
    exact (hyy.prod hy).add (hy.prod hyy)
  rw [show kinetic W = sectionInt (dy W * dy W) by ext; simp [kinetic,sectionInt,pow_two]]
  exact continuous_iff_continuousAt.mpr fun t =>
    ((hy.prod hy).integral_dy he (hd.mul hd) t).continuousAt

lemma period_integral (hc : c.Lines) (hw : Matched (c.U W)) (ht : 0 < t) :
    (∫ z in (0:ℝ)..t, kinetic W z) = sqMass (slab t) (dy W) := by
  rcases (hc.matched_iff W).mp hw with rfl|hu
  · simp [kinetic,sqMass]
  have hi := ((hu.normals hc.isUpper).2.2.1.sq.on_slab t).integrable
  unfold IntegrableOn at hi
  change _ = (∫ x in region (some t), dy W x^2)
  rw [measure_region] at hi ⊢
  rw [integral_prod_symm _ hi,intervalIntegral.integral_of_le ht.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rfl

def duration (c : Cells) (a : ℝ) := if a = c.HStar then 1 else c.L a

lemma duration_pos (d : Built g c A I₀) (ha : a ∈ Ioc 0 c.HStar) : 0 < duration c a := by
  rw [duration]
  split
  · exact one_pos
  next he => exact d.act.lines.LStar_pos.trans (d.act.bij.1 ⟨ha.1,lt_of_le_of_ne ha.2 he⟩)

lemma average (d : Built g c A I₀) (hw : Matched (c.U W)) (he : c.stress W 0 = a)
    (ha : a ∈ Ioc 0 c.HStar) :
    (∫ t in (0:ℝ)..duration c a, kinetic W t) =
      duration c a * (c.k (c.j a) * c.j a) := by
  obtain ⟨hW,hw₀,_⟩ := classify d hw he
  by_cases he' : a = c.HStar
  · rw [hw₀ he',he',d.act.j_end]
    have hz : dy (liftLine c.w₀) = 0 := by ext; simp [dy,liftLine]
    simp [kinetic,hz]
  have hi : a ∈ Ioo 0 c.HStar := ⟨ha.1,lt_of_le_of_ne ha.2 he'⟩
  have ht := duration_pos d ha
  rw [period_integral d.act.lines hw ht,duration,ite_eq_right he',d.act.k_of_stress hi,
    Cells.j_flux hi]
  have hu := d.act.planar.wave (d.act.bij.1 hi)
  obtain ⟨z,rfl⟩ := hW hi
  rw [Cells.WH,(hu.1.core d.act.lines.isUpper hu.2.2.1).mass_rotate hu.2.1 z,Cells.flux]
  field_simp [hu.2.1.ne',tau_pos.ne']

lemma fast_average (d : Built g c A I₀) (hw : Matched (c.U W)) (he : c.stress W 0 = a)
    (ha : a ∈ Ioc 0 c.HStar) (hr : 0 < r) :
    (∫ t in (0:ℝ)..duration c a/r, kinetic W (r*t)) =
      (duration c a/r) * (c.k (c.j a) * c.j a) := by
  rw [intervalIntegral.integral_comp_mul_left (kinetic W) hr.ne',mul_zero,
    mul_div_cancel₀ _ hr.ne',smul_eq_mul,average d hw he ha]
  ring

end Tangential.SelectCell
