module
public import Proofs.ModeIntegral.Read

/-! Convergence of the first projected derivative, for the same moving locations. -/
@[expose] public noncomputable section
namespace Tangential.ModeIntegral
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeBounds ModeChart ModeWindow ModeCompact ModeScale
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {u v : Field} {B M D L : ℝ} {b : ModePeak.Bounds L}

def slope (r u : Field) (t : ℝ) := proj r (dy u) t + proj (dy r) u t

structure Edge (ρ : ℝ) (H : Steps) (F : Solutions) (f : Field) : Prop extends Test ρ H F f where
  tangent : Test ρ H (fun n => dy (F n)) (dy f)
  regular : ContDiff ℝ 1 f

structure Ambient (ρ : ℝ) (H : Steps) (U : Solutions) (u : Field) : Prop extends Background ρ H U u where
  tangent : Background ρ H (fun n => dy (U n)) (dy u)
  regular : ContDiff ℝ 1 u

lemma Edge.ambient (e : Edge ρ H F f) : Ambient ρ H F f :=
  ⟨e.toTest.bg,e.tangent.bg,e.regular⟩

lemma Edge.derivative (e : Edge ρ H F f) (b : Ambient ρ H U u) (hρ : 0 < ρ)
    (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun n => deriv (proj (F n) (U n)) (T n)) atTop (𝓝 (slope f u t)) := by
  have h₁ := e.read b.tangent ht
  have h₂ := e.tangent.read b.toBackground ht
  refine (h₁.add h₂).congr fun n => ?_
  rw [projected_derivative (b.smooth n) (e.smooth n) (e.cut n) hρ]
  have hi := ((e.cut n).mul (dy (U n))).int hρ
    ((b.tangent.smooth n).continuous.mul (e.smooth n).continuous) (T n)
  have hj := ((e.tangent.cut n).mul (U n)).int hρ
    ((b.smooth n).continuous.mul (e.tangent.smooth n).continuous) (T n)
  exact (integral_add hi hj).symm

lemma enters (hH : Tendsto H atTop (𝓝[>] 0)) (s : ℝ) :
    ∀ᶠ n in atTop, s ∈ ReflectLift.band (H n) := by
  have h₀ : Tendsto H atTop (𝓝 0) := hH.mono_right nhdsWithin_le_nhds
  have he : Tendsto (fun n => |s| * √(H n)) atTop (𝓝 0) := by
    simpa using h₀.sqrt.const_mul |s|
  filter_upwards [hH.eventually Wall.Jet.small_one,he.eventually (ge_mem_nhds
    (show (0:ℝ) < 2 by norm_num))] with n hn ht
  exact abs_le.mp ((le_div_iff₀ (sqrt_pos.mpr hn.1)).mpr ht)

lemma Background.strip (b : Background ρ H U u) (hH : Tendsto H atTop (𝓝[>] 0)) (A : ℝ) :
    ∃ M > 0, ∀ p : Pt, |p.2| ≤ A → |u p| ≤ M := by
  obtain ⟨M,hM,he⟩ := b.bound A
  refine ⟨M,hM,fun p hp => le_of_tendsto (b.limit.point p).abs ?_⟩
  filter_upwards [he,enters hH (ρ⁻¹*p.1)] with n hn hs using hn p hs hp

lemma Test.int (e : Test ρ H F f) (b : Background ρ H U u)
    (hH : Tendsto H atTop (𝓝[>] 0)) (t : ℝ) :
    Integrable (fun s => u (s,t)*f (s,t)) := by
  obtain ⟨a,M,ha,hM,he⟩ := e.limit_bound
  obtain ⟨C,hC,hb⟩ := b.strip hH |t|
  apply ((exp_abs_int ha).const_mul (C*M)).mono'
    (((b.cont.comp (continuous_id.prodMk continuous_const)).mul
      (e.cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
  filter_upwards with s
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,mul_assoc]
  exact mul_le_mul (hb (s,t) le_rfl) (he (s,t)) (abs_nonneg _) hC.le

end Tangential.ModeIntegral
