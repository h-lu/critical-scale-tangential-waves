module
public import Proofs.ModeWindow.Compact

/-! Retention of the signed normalizing value and passage of the exact weight inequality. -/
@[expose] public noncomputable section
namespace Tangential.ModeWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeChart ModeCompact Wall Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L t s y S : ℝ} {p q x : Pt} {f V : Field}
  {H Y Z T : Steps} {U W F : Solutions} {X : ℕ → Pt} {b : ModePeak.Bounds L}

variable (P : Layer.Patch g)

variable {τ : ℕ → Line} {m : Steps} {Q : ℕ → Pt}

def base (Q : ℕ → Pt) : Steps := fun n => (Q n).1
def inverse (g : Geometry) (H : Steps) (U : Solutions) (Q : ℕ → Pt) : Steps :=
  fun n => (ModePeak.height g (H n) (U n) (Q n))⁻¹
def normalized (P : Layer.Patch g) (H : Steps) (U : Solutions) (Q : ℕ → Pt) :=
  viewed P H (base Q) (inverse g H U Q) U

structure Peaks (g : Geometry) (H : Steps) (U W : Solutions) {L : ℝ} (b : ModePeak.Bounds L)
    (τ : ℕ → Line) (m : Steps) (Q : ℕ → Pt) : Prop where
  reg : ∀ n, ModePeak.Regular g (H n) (W n) (U n) b
  scale : ∀ n, ModePeak.Scale (τ n) L
  peak : ∀ n, ModePeak.Peak g (H n) (U n) b.a (τ n) (m n) (Q n)
  bound : ∀ n, |(Q n).2| ≤ b.B

namespace Peaks
variable (e : Peaks g H U W b τ m Q)
include e

lemma samples (n : ℕ) : Sample g (H n) (W n) (U n) b (base Q n) (inverse g H U Q n) :=
  sample (e.reg n) (e.scale n) (e.peak n) (e.bound n)

lemma subseq (φ : ℕ → ℕ) :
    Peaks g (H ∘ φ) (U ∘ φ) (W ∘ φ) b (τ ∘ φ) (m ∘ φ) (Q ∘ φ) :=
  ⟨fun n => e.reg (φ n),fun n => e.scale (φ n),fun n => e.peak (φ n),fun n => e.bound (φ n)⟩

lemma value (n : ℕ) : normalized P H U Q n ((Q n).2,0) = 1 := by
  have he : ModeChart.pair (H n) (base Q n) ((Q n).2,0) = Q n := by simp [ModeChart.pair,base]
  have hb : Q n ∈ cover g (H n) := ModePeak.core_mem P.geo (e.peak n).inner _
  change windowed P _ _ _ _ _ = 1
  rw [window_value P (he.symm ▸ hb),he]
  exact inv_mul_cancel₀ (abs_pos.mp (e.peak n).positive)

lemma nonzero (ht : Tendsto (fun n => (Q n).2) atTop (𝓝 s))
    (hf : First (normalized P H U Q) f) : f (s,0) = 1 :=
  tendsto_nhds_unique (hf.value _ _ (ht.prodMk_nhds tendsto_const_nhds))
    (tendsto_const_nhds.congr (fun n => (e.value P n).symm))

lemma transfer (n : ℕ) (hx : x.1 ∈ ModePeak.core g (H n)) :
    |normalized P H U Q n x| ≤
      exp (((ModePeak.cost (τ n) (m n) (base Q n+H n*x.2) -
        ModePeak.cost (τ n) (m n) (base Q n))/H n) + b.a*(b.B-|x.1|)) := by
  have hp : ModeChart.pair (H n) (base Q n) x ∈ cover g (H n) :=
    ModePeak.core_mem P.geo hx _
  change |windowed P (H n) (base Q n) (inverse g H U Q n) (U n) x| ≤ _
  rw [window_value P hp]
  apply ModePeak.divide (e.peak n).positive
  apply ((e.peak n).transfer (z:=ModeChart.pair (H n) (base Q n) x) hx).trans
  apply mul_le_mul_of_nonneg_left _ (e.peak n).positive.le
  exact exp_le_exp.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub (e.bound n) le_rfl) b.apos.le))

lemma limit_le {D : Steps} {a : ℝ} (hH : Tendsto H atTop (𝓝[>] 0))
    (hf : First (normalized P H U Q) f) (x : Pt) (hd : Tendsto D atTop (𝓝 a))
    (hc : ∀ᶠ n in atTop,
      (ModePeak.cost (τ n) (m n) (base Q n+H n*x.2) -
        ModePeak.cost (τ n) (m n) (base Q n))/H n ≤ D n) :
    |f x| ≤ exp (a+b.a*(b.B-|x.1|)) := by
  have hz : Tendsto H atTop (𝓝 0) := hH.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun n => |H n*x.1|) atTop (𝓝 0) := by simpa using (hz.mul_const x.1).abs
  apply le_of_tendsto_of_tendsto (hf.value.point x).abs ((hd.add_const (b.a*(b.B-|x.1|))).rexp)
  filter_upwards [hc,ht.eventually (ge_mem_nhds (half_pos P.geo.tubular.1))] with n hn hs
  exact (e.transfer P n (x:=x) hs).trans (exp_le_exp.mpr (add_le_add hn le_rfl))

end Peaks

end Tangential.ModeWindow
