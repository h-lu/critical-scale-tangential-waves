module
public import Proofs.WaveEnergy.Velocity

/-! The original energy integral in graph and mass coordinates. -/
@[expose] public noncomputable section
namespace Tangential.WaveEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

def energy {S : Set Pt} (D : Wall.Domain S) (h : ℝ) (B : Space S)
    (W : graph S) (w : Space S) :=
  h^2/2 * (⟪X S W,X S W⟫ + ⟪Wall.Y S W,Wall.Y S W⟫) +
    ⟪includeC D (B*w),includeC D w⟫ - ⟪includeC D (w*w),includeC D w⟫/3

lemma integrate {S : Set Pt} (a b c d f : H S) (h : ℝ) :
    (∫ x in S, h^2/2 * (a x * a x + b x * b x) + c x * f x - d x * f x/3) =
      h^2/2 * (⟪a,a⟫ + ⟪b,b⟫) + ⟪c,f⟫ - ⟪d,f⟫/3 := by
  have ha := (Lp.memLp a).integrable_mul (Lp.memLp a)
  have hb := (Lp.memLp b).integrable_mul (Lp.memLp b)
  have hc := (Lp.memLp c).integrable_mul (Lp.memLp f)
  have hd := (Lp.memLp d).integrable_mul (Lp.memLp f)
  erw [integral_sub ((((ha.add hb).const_mul _)).add hc) (hd.div_const _),
    integral_add ((ha.add hb).const_mul _) hc,integral_div,integral_const_mul,
    integral_add ha hb,inner_rep,inner_rep,inner_rep,inner_rep]
  rfl

variable (z : Data d h I n)
include z

lemma formula (δ : ℝ) :
    (waves d).energy g A h n I δ =
      energy (Wall.domain d.geo) h (pack g (g.Bh A h)) (value d h I δ) (curve d h I δ) := by
  let D := Wall.domain d.geo
  let w := curve d h I δ
  let B := pack g (g.Bh A h)
  let W := value d h I δ
  rw [energy,← integrate]
  change (∫ x in g.Ω, h^2/2 * (dx (corrected d h I δ) x ^ 2 +
    dy (corrected d h I δ) x ^ 2) + g.Bh A h x * corrected d h I δ x ^ 2 -
    corrected d h I δ x ^ 3/3) = _
  apply integral_congr_ae
  have hw := value_rep z δ
  filter_upwards [hw.x,hw.y,product D B w,product D w w,inc_ae D w,
    ae_restrict_mem d.geo.isOpen.measurableSet] with p hx hy hc hd hf hp
  change X g.Ω W p = dx (corrected d h I δ) p at hx
  change Wall.Y g.Ω W p = dy (corrected d h I δ) p at hy
  have hB : Wall.extend B p = g.Bh A h p :=
    (extend_apply _ (subset_closure hp)).trans (pack_at z.upper.continuousOn _)
  have hW : Wall.extend w p = corrected d h I δ p :=
    (extend_apply _ (subset_closure hp)).trans (pack_at (z.corrected_reg δ).continuousOn _)
  rw [hx,hy,hc,hd,hf,Pi.mul_apply,Pi.mul_apply,hB,hW]
  ring

lemma smooth : ContDiff ℝ ∞ ((waves d).energy g A h n I) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  let D := Wall.domain d.geo
  let V := includeC D
  have hx := (X g.Ω).contDiff.comp (value_reg z)
  have hy := (Wall.Y g.Ω).contDiff.comp (value_reg z)
  have hu := V.contDiff.comp (curve_reg z)
  have hv := V.contDiff.comp ((contDiff_const (c:=pack g (g.Bh A h))).mul (curve_reg z))
  have hw := V.contDiff.comp ((curve_reg z).mul (curve_reg z))
  rw [show (waves d).energy g A h n I = _ from funext (formula z)]
  exact ((contDiff_const.mul ((hx.inner ℝ hx).add (hy.inner ℝ hy))).add
    (hv.inner ℝ hu)).sub ((hw.inner ℝ hu).div_const _)

end Tangential.WaveEnergy
