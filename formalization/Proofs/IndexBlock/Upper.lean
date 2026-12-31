module
public import Proofs.IndexBlock.Restrict

/-! An upper bound from frozen constraints, with a uniform positive tail and no artificial tangential boundary condition. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

variable {p : Data} {α : ℝ}

structure Comparison (p : Data) (U : Field) (T R δ α : ℝ) : Prop where
  pos : 0 < α
  gap : 0 < δ
  outer : 2*R < p.outer
  shell : ∀ x ∈ rect p.outer 0 T, R ≤ |x.1| →
    0 ≤ p.mx x ∧ 0 ≤ p.my x ∧ α*(δ/2) ≤ p.lo x
  middle : ∀ x ∈ rect (2*R) 0 T, α ≤ p.mx x ∧ α ≤ p.my x ∧ α*(2*U x-δ/2) ≤ p.lo x

lemma cut_zero (H : Chop p.outer R T ε χ ζ) (hx : 2*R ≤ |x.1|) :
    WholeGap.cost δ U (jet (tensor χ ζ*f)) x = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := WaveTube.zero_jet (H.off hx f)
  simp [WholeGap.cost,density,jet,h₁,h₂,h₃]

lemma Comparison.point (h : Comparison p U T R δ α) (hr : 0 < R)
    (H : Chop p.outer R T (δ/2) χ ζ) (hf : ContDiffOn ℝ ∞ f (band p.outer))
    (hx : x ∈ rect p.outer 0 T) :
    α * WholeGap.cost δ U (jet (tensor χ ζ*f)) x ≤ p.E p.lo f x := by
  rcases lt_or_ge |x.1| (2*R) with h₀|h₀
  case inr =>
    rw [cut_zero H h₀,mul_zero]
    obtain ⟨h₁,h₂,h₃⟩ := h.shell _ hx (by linarith)
    have h₄ := (mul_pos h.pos (half_pos h.gap)).le.trans h₃
    unfold Data.E
    positivity
  obtain ⟨hm,hy,hV⟩ := h.middle _ ⟨h₀,hx.2⟩
  obtain ⟨h₁,h₂,h₃⟩ := H.local_eq hf hx
  have he : α*(δ/2) + (α*(2*U x-δ))*χ x.1^2 ≤ p.lo x := by
    rcases lt_or_ge |x.1| R with hR|hR
    · have hh : x.1 ∈ Icc (-(2*R)+R) (2*R-R) :=
        ⟨by linarith [(abs_lt.mp hR).1],by linarith [(abs_lt.mp hR).2]⟩
      rw [(H.window.value hh).1,one_pow,mul_one]
      linarith only [hV]
    have hl := (h.shell _ hx hR).2.2
    linarith only [mul_le_mul_of_nonneg_right hV (sq_nonneg (χ x.1)),
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (H.window.sq x.1))]
  have hd := mul_le_mul_of_nonneg_left (H.window.cost x.1 (dx f x) (f x)) h.pos.le
  have hk := mul_le_mul_of_nonneg_left (sq_shrink (v:=dy f x) (H.window.sq x.1)) h.pos.le
  simp only [WholeGap.cost,density,jet,h₁,h₂,h₃,Data.E]
  linarith only [hd,hk,mul_le_mul_of_nonneg_right he (sq_nonneg (f x)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (dx f x)),
    mul_le_mul_of_nonneg_right hy (sq_nonneg (dy f x))]

lemma Comparison.upper (h : Comparison p U T R δ α) (hr : 0 < R)
    (hw : Window (-(2*R)) (2*R) R (δ/2) χ) (hu : Matched U)
    (hk : IndexStrip.Rank T U δ n) : p.Upper 0 T n := by
  obtain ⟨ζ,H⟩ := Chop.exists_chop hw h.outer T
  obtain ⟨L,hL⟩ := hk
  obtain ⟨J,hJ⟩ := H.linear
  refine ⟨L.comp J,fun f hf hi hz => ?_⟩
  let w := jet (tensor χ ζ*f)
  have hv : StripTest (slab T) w := H.strip hf
  have hl : L w = 0 := (congrArg L (hJ f hf).symm).trans hz
  have ha := hv.2.int_density hu
  have hb := hv.2.1.integrable_mass
  have hq : 0 ≤ ∫ x in slab T, WholeGap.cost δ U w x := by
    rw [WholeGap.integral_cost ha hb]
    exact sub_nonneg.mpr (hL _ hv hl)
  have hs : rect p.outer 0 T ⊆ slab T := fun _ hh => hh.2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (Ends.slab_o T).measurableSet hs
    (fun x hx => cut_zero H (h.outer.le.trans (le_of_not_gt (fun ht => hx.2 ⟨ht,hx.1⟩))))] at hq
  have hh : IntegrableOn (WholeGap.cost δ U w) (slab T) := ha.sub (hb.const_mul _)
  have hm := mul_nonneg h.pos.le hq
  rw [← integral_const_mul] at hm
  exact hm.trans (setIntegral_mono_on ((hh.mono_set hs).const_mul _) hi
    (rect_open ..).measurableSet (fun _ hx => h.point hr H hf hx))

end Tangential.IndexBlock
