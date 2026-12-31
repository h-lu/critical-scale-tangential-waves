module
public import Proofs.CaptureFull
public import Proofs.NeumannFull

/-! Uniform power thresholds for the converse and a single captured coordinate map. -/
@[expose] public noncomputable section
namespace Tangential.RecoverOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma reduce (K : ℝ) (hq : m < q) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), K*h^q ≤ h^m := by
  have ht := (Quantized.tendsto_power (sub_pos.mpr hq)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds one_pos),self_mem_nhdsWithin] with h he hh
  have hp := mem_Ioi.mp hh
  rw [show q = q-m+m by ring,Real.rpow_add hp,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) he

lemma scale (K : ℝ) (he : 0 < e) (hq : m < q) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), K*h^q ≤ e*h^m := by
  filter_upwards [reduce (K/e) hq] with h hh
  rwa [div_mul_eq_mul_div,div_le_iff₀' he] at hh

def AllOrders (S : ℝ → ℝ → Prop) :=
  ∀ m : ℝ, 0 < m → ∀ᶠ h in 𝓝[>] (0:ℝ), S (h^m) h

lemma of_flat {S : ℝ → ℝ → Prop} (hs : Flat S)
    (mono : ∀ {a b t}, a ≤ b → S a t → S b t) : AllOrders S := by
  intro m hm
  obtain ⟨C,hC,hb⟩ := hs (m+1) (by positivity)
  filter_upwards [Wall.small_iff.mp hb,reduce C (lt_add_one m)] with h hh ht using mono ht hh

lemma AllOrders.flat {S : ℝ → ℝ → Prop} (hs : AllOrders S) : Flat S := by
  intro m hm
  refine ⟨1,one_pos,Wall.small_iff.mpr ?_⟩
  simpa only [one_mul] using hs m hm

variable (w : Selection d I₁ I₂ B)

def near (h : ℝ) (u : Field) := d.approx.CloseSection g A I₁ B w.ε w.η h u
def initial (h : ℝ) (u : Field) := action (w.Y h u 0)
def arg (h : ℝ) (u : Field) := angle (w.Y h u 0)
def model (h : ℝ) (u : Field) := zed d h (initial w h u) (arg w h u)

lemma projected : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, near w h u →
    d.approx.Projected g h I₀ w.r (deficit A h u) (w.Y h u) := Wall.small_iff.mp w.captured.1

lemma controlled : AllOrders fun e h => ∀ u, near w h u →
    d.approx.DriftBound g h e (deficit A h u) (w.Y h u) :=
  of_flat w.captured.2 fun {_ _ _} he H u hu => drift_mono he (H u hu)

lemma model_start (h : ℝ) (u : Field) : model w h u 0 = w.Y h u 0 := by
  rw [model,zed,phase_zero,initial,arg,represent]

lemma model_end (hh : 0 < h) (u : Field) :
    model w h u (g.ell/h) =
      polar (initial w h u) (d.approx.Dh g h (initial w h u)/h+arg w h u) := by
  rw [model,zed,phase,mul_div_cancel₀ _ hh.ne']
  rfl

end Tangential.RecoverOrbit
