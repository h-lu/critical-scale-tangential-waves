module
public import Proofs.CapClose.Pointwise

/-! Finite order derivative interpolation on a closed interval using two one-sided estimates. -/
@[expose] public noncomputable section
namespace Tangential.CapInterp
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CapField CapOrbit WaveTubeJets Wall

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {l η : ℝ} {V : ℕ → Line} {H : ℕ → ℝ} {b₀ : Bool}

def Chain (V : ℕ → Line) := ∀ i x, HasDerivAt (V i) (V (i+1) x) x

def top (V : ℕ → Line) (i : ℕ) := sSup ((fun t => |V i t|) '' Icc 0 1)

lemma Chain.le (hv : Chain V) (i : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    |V i t| ≤ top V i := by
  have hc : Continuous (V i) := continuous_iff_continuousAt.mpr fun t =>
    (hv i t).continuousAt
  exact le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨t,ht,rfl⟩

lemma Chain.nonneg (hv : Chain V) (i : ℕ) : 0 ≤ top V i :=
  (abs_nonneg _).trans (hv.le i (left_mem_Icc.mpr zero_le_one))

lemma top_le (h : ∀ t ∈ Icc (0:ℝ) 1, |V i t| ≤ B) : top V i ≤ B :=
  csSup_le (Nonempty.image _ (nonempty_Icc.mpr zero_le_one)) (by
    rintro _ ⟨x,hx,rfl⟩; exact h x hx)

lemma Chain.forward (hv : Chain V) (i : ℕ) (hl : 0 < l) (ht : 0 ≤ t) (hr : t+l ≤ 1) :
    |V (i+1) t| ≤ top V (i+2)*l + 2*top V i/l := by
  have h (j : ℕ) (x : ℝ) : HasDerivAt (fun s => V j (t+s)) (V (j+1) (t+x)) x := by
    simpa using! (hv j (t+x)).comp x ((hasDerivAt_id' x).const_add t)
  have he (x : ℝ) (hx : x ∈ Icc 0 l) : t+x ∈ Icc 0 1 := by
    constructor <;> linarith [hx.1,hx.2]
  have hh := PhaseDecay.short (B:=top V i) (M:=top V (i+2)) hl one_pos le_rfl
    (fun x _ => h i x) (fun x hx => ⟨_,h (i+1) x,hv.le _ (he _ hx)⟩)
    (fun x hx => by rw [one_pow,mul_one]; exact hv.le i (he _ hx)) (hv.nonneg _)
  simpa only [add_zero,mul_one] using hh

lemma Chain.reverse (hv : Chain V) (i : ℕ) (hl : 0 < l) (ht : l ≤ t) (hr : t ≤ 1) :
    |V (i+1) t| ≤ top V (i+2)*l + 2*top V i/l := by
  have h (j : ℕ) (x : ℝ) : HasDerivAt (fun s => V j (t-s)) (-V (j+1) (t-x)) x := by
    simpa using! (hv j (t-x)).comp x ((hasDerivAt_id' x).const_sub t)
  have he (x : ℝ) (hx : x ∈ Icc 0 l) : t-x ∈ Icc 0 1 := by
    constructor <;> linarith [hx.1,hx.2]
  have hh := PhaseDecay.short (B:=top V i) (M:=top V (i+2)) hl one_pos le_rfl
    (fun x _ => h i x) (fun x hx => ⟨_,(h (i+1) x).neg,by simpa using hv.le (i+2) (he _ hx)⟩)
    (fun x hx => by rw [one_pow,mul_one]; exact hv.le i (he _ hx)) (hv.nonneg _)
  simpa only [sub_zero,mul_one,abs_neg] using hh

lemma Chain.recurrence (hv : Chain V) (i : ℕ) (hl : 0 < l) (hu : l ≤ 1/2) :
    top V (i+1) ≤ top V (i+2)*l + 2*top V i/l := by
  apply top_le
  intro t ht
  rcases le_total l t with hx|hx
  · exact hv.reverse i hl hx ht.2
  exact hv.forward i hl ht.1 (by linarith)

end Tangential.CapInterp
