module
public import Proofs.SectionBlend.Assembly

/-! The blend has exactly the same local limit as the frozen samples on moving windows. -/
@[expose] public noncomputable section
namespace Tangential.SectionBlend
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionJets Deformation Rates

open SmoothLimit
variable {F : ℕ → ℝ → Field} {a h : Steps} {r : Field}

def center (h a : Steps) (n : ℕ) := a n / h n

lemma node_limit (ht : Tracks F h a r) (hh : ∀ᶠ n in atTop, 0 < h n) (p : Pt)
    (x : Steps) (hx : ∀ n, |p.2+center h a n-x n| ≤ 1) :
    Tendsto (fun n => shift (node (h n) (x n) (F n)) (center h a n) p)
      atTop (𝓝 (r p)) := by
  let d n := x n-center h a n
  have hd : ∀ᶠ n in atTop, |d n| ≤ |p.2|+1 := by
    refine Eventually.of_forall fun n => ?_
    rw [show d n = p.2-(p.2+center h a n-x n) by unfold d; ring]
    exact (abs_sub _ _).trans (add_le_add_right (hx n) _)
  apply (ht p d ⟨_,hd⟩).congr'
  filter_upwards [hh] with n hn
  have he : a n+h n*d n = h n*x n := by
    rw [show d n = x n-a n/h n from rfl,mul_sub,mul_div_cancel₀ _ hn.ne']
    ring
  rw [he,shift,node_apply]
  simp only [d]
  congr 2
  ring

lemma combine {u v b : Steps} {l : ℝ} (hu : Tendsto u atTop (𝓝 l))
    (hv : Tendsto v atTop (𝓝 l)) (hb : ∀ n, b n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => u n+b n*(v n-u n)) atTop (𝓝 l) := by
  have ht := hv.sub hu
  rw [sub_self] at ht
  have hd : Tendsto (fun n => b n*(v n-u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun n => abs_nonneg _) _ (show Tendsto (fun n => |v n-u n|) _ _ by
      simpa only [abs_zero] using ht.abs)
    intro n
    rw [abs_mul,abs_of_nonneg (hb n).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb n).2
  simpa only [add_zero] using hu.add hd

lemma blend_limit (ht : Tracks F h a r) (hh : ∀ᶠ n in atTop, 0 < h n) (m : ℕ → Mesh) :
    Points (fun n => shift (blend (m n) (h n) (F n)) (center h a n)) r := by
  intro p
  let t n := p.2+center h a n
  let x n := (m n).anchor (t n)
  have hx (n) : x n ≤ t n ∧ t n < x n+(m n).w := (m n).interval _
  have h₀ := node_limit ht hh p x (fun n => abs_le.mpr
    (by change -1 ≤ t n-x n ∧ t n-x n ≤ 1; constructor <;> linarith [(hx n).1,(hx n).2,(m n).upper]))
  have h₁ := node_limit ht hh p (fun n => x n+(m n).w) (fun n => abs_le.mpr (by
    change -1 ≤ t n-(x n+(m n).w) ∧ t n-(x n+(m n).w) ≤ 1
    constructor <;> linarith [(hx n).1,(hx n).2,(m n).upper]))
  exact combine h₀ h₁ (b:=fun n => weight (x n) (p.1,t n)) (fun _ => weight_mem)

end Tangential.SectionBlend
