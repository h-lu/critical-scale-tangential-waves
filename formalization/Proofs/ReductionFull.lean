module
public import Proofs.Plane.Slide

/-! The full reduction lemma in R2, including symmetry, strict normal
monotonicity and arbitrary uniform exponential derivative estimates. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped ContDiff Topology

namespace Moving
variable {V : Line} {W : Field} (h : PositiveCell V W) (hV : IsUpper V)
include h hV

lemma reflected : PositiveCell V (affineX W (-1) 0) := by
  obtain ⟨B,hB⟩ := h.2.1
  refine ⟨⟨smooth_affineX h.1.1 _ _,fun x => ?_⟩,
    ⟨B,fun x _ => hB _ trivial⟩,fun x => h.2.2 _⟩
  rw [lap_affineX h.1.1 (by norm_num : (-1:ℝ)^2 = 1)]
  simpa [affineX,hV.even] using h.1.2 (-x.1,x.2)

lemma even : ∀ s z, W (-s,z) = W (s,z) := by
  have aux : ∀ s z, 0 ≤ s → W (-s,z) = W (s,z) := by
    intro s z hs
    have h1 := all_good h hV self_mem_Ici (s,z) hs
    have h2 := all_good (reflected h hV) hV self_mem_Ici (s,z) hs
    rw [err_eq,sub_nonpos] at h1 h2
    simp only [affineX,ref,mul_zero,zero_sub,neg_one_mul,add_zero,neg_neg] at h1 h2
    exact le_antisymm h2 h1
  intro s z
  rcases le_total 0 s with hs|hs
  · exact aux s z hs
  simpa using (aux (-s) z (neg_nonneg.mpr hs)).symm

lemma strict {a : ℝ} (ha : 0 < a) {x : Pt} (hx : a < x.1) : err W a x < 0 := by
  have hg := all_good h hV (mem_Ici.mpr ha.le)
  refine (hg x hx.le).lt_of_ne fun he => ?_
  have hm : IsLocalMax (err W a) x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (in_right hx)] with y hy
    exact (hg y hy).trans he.ge
  have hn := lap_nonpos (err_reg h a).continuous.continuousAt hm
  rw [lap_err h,he,mul_zero,zero_add] at hn
  exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
    (sub_pos.mpr (gap_pos hV ha hx))) (h.2.2 (ref a x))).not_ge hn

lemma slope {a : ℝ} (ha : 0 < a) (z : ℝ) : dx W (a,z) < 0 := by
  let y := (a+1,z)
  let p := (a,z)
  let M := 2*V (a+2)
  have hg := all_good h hV (mem_Ici.mpr ha.le)
  have hp : 0 < M := mul_pos (by norm_num) (hV.pos _)
  have he : rad2 y p = 1 := by unfold p y rad2; dsimp; ring
  have hr (x : Pt) (hx : rad2 y x ≤ rad2 y p) : a ≤ x.1 ∧ x.1 ≤ a+2 := by
    rw [he] at hx
    change (x.1-(a+1))^2+(x.2-z)^2 ≤ 1 at hx
    constructor <;> nlinarith [sq_nonneg (x.2-z)]
  have hs (x : Pt) (hx : rad2 y x < rad2 y p) : a < x.1 := by
    rw [he] at hx
    change (x.1-(a+1))^2+(x.2-z)^2 < 1 at hx
    nlinarith [sq_nonneg (x.2-z)]
  have hf := err_reg h a
  have hhop : 0 < fderiv ℝ (-(err W a)) p (y-p) := by
    apply hopf hp (show ContDiff ℝ 2 (-err W a) from hf.neg)
    · rw [Pi.neg_apply,err_zero W a p rfl,neg_zero]
    · exact fun h => by rw [h,rad2_self] at he; norm_num at he
    · exact fun x hx => neg_nonneg.mpr (hg x (hr x hx).1)
    · exact fun x hx => neg_pos.mpr (strict h hV ha (hs x hx))
    · intro x hx
      have ht := hs x hx
      have hh := hV.mono.monotoneOn (mem_Ici.mpr (ha.trans ht).le)
        (mem_Ici.mpr (show 0 ≤ a+2 by linarith)) (hr x hx.le).2
      have h1 : 2*V x.1-W x-W (ref a x) ≤ M := by
        unfold M
        linarith [h.2.2 x,h.2.2 (ref a x)]
      have h2 := mul_le_mul_of_nonpos_right h1 (hg x ht.le)
      have h3 := mul_pos (sub_pos.mpr (gap_pos hV ha ht)) (h.2.2 (ref a x))
      rw [lap_neg,Pi.neg_apply,Pi.neg_apply,lap_err h]
      nlinarith
  have hdiff := hf.differentiable (by decide)
  rw [show y-p = ((1:ℝ),0) by ext <;> simp [p,y],← dx_eq (f := -err W a) (hdiff.neg p)] at hhop
  have hn : dx (-err W a) = -dx (err W a) := funext fun _ => deriv.neg
  rw [hn,Pi.neg_apply,err,dx_sub (h.1.1.differentiable (by decide))
    ((smooth_affineX h.1.1 _ _).differentiable (by decide)),dx_affineX
    (h.1.1.differentiable (by decide))] at hhop
  simp only [p,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,affineX,neg_one_mul,
    show -a+2*a = a by ring] at hhop
  linarith

end Moving

theorem PositiveCell.normal {V : Line} {W : Field} (h : PositiveCell V W) (hV : IsUpper V) :
    NormalShape W :=
  ⟨h.2.2,Moving.even h hV,fun _ z hs => Moving.slope h hV hs z⟩

theorem Cells.Lines.reduction {c : Cells} (hc : c.Lines) : c.Reduction :=
  ⟨hc.matched_iff,fun _ h => ⟨h.normal hc.isUpper,h.smooth hc.isUpper⟩,hc.isUpper.uniform_mixed⟩

theorem exists_lines_reduction :
    ∃ (V U : Line) (a μ : ℝ) (φ φplus : Line),
      ∀ (Q : Field) (W : ℝ → Field) (B₂ : ℝ) (L k : Line),
        let c : Cells := ⟨V,U,a,μ,φ,φplus,Q,W,B₂,L,k⟩
        c.Lines ∧ c.Reduction := by
  obtain ⟨V,U,a,μ,φ,φplus,h⟩ := exists_lines
  exact ⟨V,U,a,μ,φ,φplus,fun Q W B₂ L k => ⟨h Q W B₂ L k,(h Q W B₂ L k).reduction⟩⟩

namespace Support

theorem line_states_and_reduction : ∃ c : Cells, c.Lines ∧ c.Reduction := by
  obtain ⟨V,U,a,μ,φ,φplus,h⟩ := exists_lines_reduction
  -- These two predicates do not constrain the five remaining slots. The stronger
  -- result above allows inserting the actual family later without changing any line data.
  exact ⟨_,h 0 0 0 0 0⟩

end Support
end Tangential

