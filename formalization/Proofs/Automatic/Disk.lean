module
public import Proofs.Automatic.CapGradient

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {x z : Pt} {f : Field} {r B : ℝ}

lemma disk_coords (hr : 0 < r) (hx : rad2 z x ≤ r^2) :
    |x.1-z.1| ≤ r ∧ |x.2-z.2| ≤ r := by
  unfold rad2 at hx
  constructor <;> apply le_of_sq_le_sq _ hr.le <;> rw [sq_abs] <;>
    linarith only [hx,sq_nonneg (x.1-z.1),sq_nonneg (x.2-z.2)]

lemma disk_peak (hr : 0 < r) (hf : ContDiff ℝ ∞ f) (hz : 0 < f z)
    (hb : ∀ x, rad2 z x ≤ r^2 → f x ≤ B) :
    ∃ x, rad2 z x < r^2 ∧ f z ≤ f x ∧ lap f x ≤ 4*(B/r^2) := by
  have hm : z ∈ {x | rad2 z x ≤ r^2} := by simp [sq_nonneg]
  have hp := hz.trans_le (hb _ hm)
  let p := (B/r^2) • rad2 z
  have hc : ContDiff ℝ ∞ p := (smooth_rad2 z).const_smul (B/r^2)
  obtain ⟨x,hx,he⟩ := (compact_rad2 z (r^2)).exists_isMaxOn ⟨z,hm⟩
    (hf.sub hc).continuous.continuousOn
  have hv : f z ≤ f x - (B/r^2) * rad2 z x := by
    simpa [p] using he hm
  change rad2 z x ≤ r^2 at hx
  have hi := hx.lt_of_ne (by
    intro ht
    rw [ht,div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'] at hv
    linarith only [hv,hb x hx,hz])
  refine ⟨x,hi,hv.trans (sub_le_self _ (mul_nonneg (by positivity) (rad2_nonneg _ _))),?_⟩
  have hn : {y | rad2 z y ≤ r^2} ∈ 𝓝 x :=
    (smooth_rad2 z).continuous.continuousAt (ge_mem_nhds hi)
  have hl := lap_nonpos (hf.sub hc).continuous.continuousAt (he.isLocalMax hn)
  change lap (f-p) x ≤ 0 at hl
  rw [lap_sub (c2 hf).contDiffAt (c2 hc).contDiffAt,show p = (B/r^2) • rad2 z from rfl,lap_smul,
    Pi.smul_apply,smul_eq_mul,lap_rad2] at hl
  linarith only [hl]

def margin : ℝ := 1/4096
lemma margin_pos : 0 < margin := by norm_num [margin]
def Edge (z : Pt) := |z.1| ≤ 1/16 ∧ |z.2| ≤ 1 ∧ 1+8*margin ≤ level z

lemma edge_disk (hz : Edge z) (hx : rad2 z x ≤ margin^2) :
    x ∈ innerBox ∧ 1+margin ≤ level x := by
  obtain ⟨hh,hk⟩ := disk_coords margin_pos hx
  have ht := abs_le.mp hh
  have hy := abs_le.mp hk
  obtain ⟨h₁,h₂,h₃⟩ := hz
  have ho := abs_le.mp h₁
  have hp := abs_le.mp h₂
  have hi : x ∈ innerBox := by
    unfold margin at *
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have ht' : |x.1+z.1| ≤ 2 := by rw [abs_le];constructor <;> linarith [hi.1.1,hi.1.2]
  have hy' : |x.2+z.2| ≤ 3 := by rw [abs_le];constructor <;> linarith [hi.2.1,hi.2.2]
  have h₄ := mul_le_mul hh ht' (abs_nonneg _) margin_pos.le
  have h₅ := mul_le_mul hk hy' (abs_nonneg _) margin_pos.le
  rw [← abs_mul] at h₄ h₅
  refine ⟨hi,?_⟩
  simp only [level,bend] at h₃ ⊢
  linarith only [h₃,ht.1,(abs_le.mp h₄).2,(abs_le.mp h₅).1,margin_pos]

end Tangential.Wall.Automatic
