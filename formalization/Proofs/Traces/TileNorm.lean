module
public import Proofs.Traces.Wrap

/-! Mass on the symmetric cell is unchanged by adding zero space at
the ends. The statement applies equally to the residual. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin Wrap Set MeasureTheory
variable {f : Field} {L T : ℝ}

def middle (T : ℝ) := {p : Pt | |p.2| ≤ T/2}

lemma middle_meas (T : ℝ) : MeasurableSet (middle T) :=
  measurableSet_le continuous_snd.abs.measurable measurable_const

lemma middle_eq (T : ℝ) :
    volume.restrict (middle T) = volume.restrict (belt (-(T/2)) (-(T/2)+T)) := by
  have he : middle T = univ ×ˢ Icc (-(T/2)) (T/2) := by ext; simp [middle,abs_le]
  have ht : belt (-(T/2)) (-(T/2)+T) = univ ×ˢ Ioc (-(T/2)) (T/2) := by
    ext
    simp [belt,show -(T/2)+T = T/2 by ring]
  rw [he,ht]
  change (volume.prod volume).restrict _ = (volume.prod volume).restrict _
  rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma middle_int (ht : 0 < T) (hp : Period f T) (hi : IntegrableOn f (region (some T))) :
    IntegrableOn f (middle T) ∧
    (∫ p in middle T, f p) = ∫ p in region (some T), f p := by
  rw [IntegrableOn,middle_eq]
  exact hp.from_slab ht hi _

lemma tile_even (ht : 0 < T) (hl : 0 < L) (hL : L ≤ T)
    (hp : Period f L) (he : EvenZ f) : EvenZ (tile ht L f) := by
  intro s z
  let w := toIocMod ht (-(T/2)) z
  have hw : |w| ≤ T/2 := center_point ht _
  have hh := congrFun ((periodic ht (clip axial (L/2) f)).smul_int
    (toIocDiv ht (-(T/2)) z)) (s,-z)
  have hn : -z + toIocDiv ht (-(T/2)) z • T = -w := by
    dsimp [w]
    rw [← self_sub_toIocDiv_zsmul]
    abel
  change tile ht L f (s,-z+_) = tile ht L f (s,-z) at hh
  rw [hn] at hh
  rw [← hh,tile_center ht hl hL hp (s,-w) (by simpa only [abs_neg] using hw)]
  change (if |-w| ≤ L/2 then f (s,-w) else 0) = if |w| ≤ L/2 then f (s,w) else 0
  rw [abs_neg,he]

lemma center_mass (ht : 0 < T) (hp : Period f T) (hi : L2Cell (some T) f) :
    N T f^2 = ∫ p in middle T, f p^2 := by
  rw [N,massNorm_sq,pair_self,sqMass]
  exact (middle_int ht (show Period (fun p => f p^2) T by simp only [sq]; exact hp.mul hp)
    hi.integrable_sq).2.symm

lemma tile_norm (ht : 0 < T) (hl : 0 < L) (hL : L ≤ T) (hp : Period f L)
    (hi : L2Cell (some L) f) (hj : L2Cell (some T) (tile ht L f)) :
    N T (tile ht L f) = N L f := by
  apply (sq_eq_sq₀ (show 0 ≤ N T (tile ht L f) from massNorm_nonneg ..)
    (show 0 ≤ N L f from massNorm_nonneg ..)).mp
  rw [center_mass ht (f:=tile ht L f) (periodic ht _) hj,center_mass hl hp hi]
  have eq : (∫ p in middle T, tile ht L f p ^ 2) =
      ∫ p in middle T, (middle L).indicator (fun x => f x^2) p := by
    refine setIntegral_congr_fun (middle_meas _) fun p hx => ?_
    rw [tile_center ht hl hL hp p hx]
    change (if |p.2| ≤ L/2 then _ else _)^2 = if |p.2| ≤ L/2 then _ else _
    split <;> simp
  have hs : middle L ⊆ middle T := fun p hx =>
    (show |p.2| ≤ L/2 from hx).trans (by linarith)
  rw [eq,setIntegral_indicator (middle_meas L),inter_eq_right.mpr hs]

end Tangential.Certificate
