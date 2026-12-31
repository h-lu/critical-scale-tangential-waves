module
public import Proofs.CapTrack.Window

/-! Size and near-maximizing sections of the first component of the projected remainder. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift CapField CapTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

def height (d : Built g c A I₀) (h : ℝ) (f : Field) (z : ℝ → Pt) (x : Pt) :=
  |(gap d h f x.1 (z x.1)).1 x.2|

def amplitude (d : Built g c A I₀) (h : ℝ) (f : Field) (z : ℝ → Pt) :=
  sSup (range (height d h f z))

structure Sample (d : Built g c A I₀) (B h : ℝ) (f : Field) (z : ℝ → Pt) : Prop where
  bounded : Bounded g A B h f
  reg : ContDiffOn ℝ ∞ f g.closed
  projected : ∃ C r I e, CapProject.Control d h C ∧ r ≤ CapProject.radius C ∧
    CapProject.Path d I r e h f z
  unit : ∀ x, height d h f z x ≤ 1

lemma amplitude_le (hd : ∀ x, height d h f z₀ x ≤ e) :
    amplitude d h f z₀ ≤ e :=
  csSup_le (range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hd x)

namespace Sample
variable (w : Sample d B h f z₀)
include w

lemma valid : d.Valid h := by
  obtain ⟨_,_,_,_,hh,_,_⟩ := w.projected
  exact hh.valid

lemma coord : ∃ r, d.approx.Projected g h I₀ r f z₀ := by
  obtain ⟨_,r,_,_,_,_,hz⟩ := w.projected
  exact ⟨r,hz.projected⟩

lemma disk : CapTrack.disk z₀ I₀ := fun t => (w.coord.choose_spec.2.2 t).1.1.le

lemma smooth : ContDiff ℝ ∞ z₀ := w.coord.choose_spec.1

lemma zero (t : ℝ) :
    CapProject.constraint d h (base h t (z₀ t)) (CapProject.read d h f t) = 0 := by
  obtain ⟨_,_,_,_,_,_,hz⟩ := w.projected
  exact hz.zero t

lemma upper : amplitude d h f z₀ ≤ 1 := amplitude_le w.unit

lemma le (t s : ℝ) : |(gap d h f t (z₀ t)).1 s| ≤ amplitude d h f z₀ :=
  le_csSup (show BddAbove (range (height d h f z₀)) from
    ⟨1,by rintro _ ⟨x,rfl⟩; exact w.unit x⟩) (mem_range_self (t,s))

lemma nonneg : 0 ≤ amplitude d h f z₀ := (abs_nonneg _).trans (w.le 0 0)

lemma period (s : ℝ) : Function.Periodic (fun t => height d h f z₀ (t,s)) (g.ell/h) := by
  intro t
  have he : CapField.value d h f (t+g.ell/h,s) = CapField.value d h f (t,s) := by
    simp only [CapField.value,cut,raw,Pi.mul_apply,Function.comp_apply,WaveSpatial.position,
      CylPath.slide g w.valid.1,d.geo.frame.tube_period _ (h*t)]
  simp only [height,gap_first_eq,he,w.coord.choose_spec.2.1 t,CylPath.slide g w.valid.1,d.periodW]

lemma peak (hp : 0 < amplitude d h f z₀) :
    ∃ t s, h*t ∈ Icc 0 g.ell ∧ amplitude d h f z₀/2 ≤ |(gap d h f t (z₀ t)).1 s| := by
  obtain ⟨x,hx⟩ : ∃ x, amplitude d h f z₀/2 < height d h f z₀ x := by
    by_contra! he
    exact (half_lt_self hp).not_ge (amplitude_le he)
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico
    (div_pos d.geo.length w.valid.1) x.1 0
  rw [zero_add] at hi
  refine ⟨_,x.2,⟨mul_nonneg w.valid.1.le hi.1,
    (mul_le_mul_of_nonneg_left hi.2.le w.valid.1.le).trans_eq (mul_div_cancel₀ _ w.valid.1.ne')⟩,?_⟩
  exact hx.le.trans_eq ((w.period x.2).sub_zsmul_eq i).symm

end Sample

def Absorbed (d : Built g c A I₀) (B : ℝ) :=
  ∃ e > 0, ∀ n : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f z, Sample d B h f z →
    amplitude d h f z ≤ e → amplitude d h f z ≤ h^n

end Tangential.CapSample
