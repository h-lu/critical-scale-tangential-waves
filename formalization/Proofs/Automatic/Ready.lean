module
public import Proofs.Automatic.Disk

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {z : Pt} {K δ ε : ℝ} {v F : Field}

def rate (K : ℝ) := (1/100)/K
lemma rate_pos (h : 0 < K) : 0 < rate K := div_pos (by norm_num) h
lemma rate_le (h : 1 ≤ K) : rate K ≤ 1/100 :=
  div_le_self (by norm_num) h
lemma rate_eq (h : 0 < K) : rate K * K = 1/100 := div_mul_cancel₀ _ h.ne'

structure Ready (K δ ε : ℝ) (v F : Field) : Prop extends Cap K δ ε v F where
  tight : δ ≤ margin/8
  short : ε ≤ 1/8
  value_cost : ε^2 * (4*((K+2)/margin^2)) < margin/4
  slope_cost : ε * (4*((cost K+1)/margin^2)) < 1/8

lemma Cap.diff (b : Cap K δ ε v F) (hz : z ∈ innerBox) :
    -(ε^2)*lap (dx v) z =
      dx weight z * v z^2 + 2 * weight z * v z * dx v z - dx F z := by
  have he : (-(ε^2) • lap v) =ᶠ[𝓝 z] weight*(v*v)-F := by
    filter_upwards [inner_in hz] with y hy
    simpa only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,sq] using b.pde _ hy
  have hv := b.reg.differentiable (by simp)
  have hw := weight_reg.differentiable (by simp)
  have hl := local_dx he
  rw [dx_smul,Pi.smul_apply,smul_eq_mul,dx_sub (hw.mul (hv.mul hv))
    (b.smooth.differentiable (by simp)),dx_mul hw (hv.mul hv),dx_mul hv hv] at hl
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply] at hl
  rw [lap_dx b.reg]
  linarith only [hl]

namespace Ready
variable (b : Ready K δ ε v F)
include b

lemma edge_datum (hz : Edge z) {x} (hx : rad2 z x ≤ margin^2) : x ∈ innerBox ∧ v x ≤ 0 := by
  obtain ⟨hi,he⟩ := edge_disk hz hx
  exact ⟨hi,b.outer x (inner_sub hi) (by linarith only [he,b.tight,margin_pos])⟩

lemma value (hz : Edge z) : v z + level z ≤ margin := by
  by_contra! h
  have hp : 0 < (v+level) z := margin_pos.trans h
  obtain ⟨x,hx,he,hl⟩ := disk_peak (f:=v+level) (B:=K+2) margin_pos (b.reg.add level_reg) hp
    (fun x hx => by
      have hi := inner_sub (edge_disk hz hx).1
      exact add_le_add ((le_abs_self _).trans (b.bound x hi)) (level_bound hi).2)
  obtain ⟨hi,hv⟩ := b.edge_datum hz hx.le
  have hi' := inner_sub hi
  have ha : margin < v x+level x := h.trans_le he
  have hk : 1/2 ≤ level x-v x := by linarith only [hv,(level_bound hi').1]
  have hh := mul_le_mul (weight_bound hi').1 hk (by norm_num) (by linarith [(weight_bound hi').1])
  have ht := mul_le_mul hh ha.le margin_pos.le (by linarith only [hh])
  rw [lap_add (c2 b.reg).contDiffAt (c2 level_reg).contDiffAt,level_lap,add_zero] at hl
  have h₁ := (abs_le.mp (b.approx x hi')).1
  rw [source,Pi.mul_apply,Pi.mul_apply] at h₁
  linarith only [ht,b.pde x hi',h₁,b.tight,b.value_cost,
    mul_le_mul_of_nonneg_left hl (sq_nonneg ε),margin_pos]

lemma slope_bound (hz : Edge z) : dx v z ≤ -rate K := by
  by_contra! h
  let f : Field := dx v + fun _ => rate K
  have hf : ContDiff ℝ ∞ f := (dx_smooth b.reg).add contDiff_const
  have hp : 0 < (ε • f) z := mul_pos b.ep (by
    change 0 < dx v z + rate K
    linarith only [h])
  obtain ⟨x,hx,he,hl⟩ := disk_peak (f:=ε • f) (B:=cost K+1) margin_pos
    (hf.const_smul ε) hp (fun x hx => by
      have hh := (b.grad b.short (edge_disk hz hx).1).1
      have hn := mul_le_mul b.short (rate_le b.kp) (rate_pos b.pos).le (by norm_num)
      change ε * (dx v x + rate K) ≤ _
      linarith only [hn,hh,mul_le_mul_of_nonneg_left (le_abs_self (dx v x)) b.ep.le])
  obtain ⟨hi,hv⟩ := b.edge_datum hz hx.le
  have hi' := inner_sub hi
  have hd : 0 < dx v x + rate K := pos_of_mul_pos_right (hp.trans_le he) b.ep.le
  have hb : -v x ≤ K := (neg_le_abs _).trans (b.bound _ hi')
  have hw := weight_bound hi'
  have h₁ := mul_le_mul_of_nonneg_left hd.le (neg_nonneg.mpr hv)
  have h₂ := mul_le_mul_of_nonneg_left hb (rate_pos b.pos).le
  have h₃ : v x * dx v x ≤ 1/100 := by linarith only [h₁,h₂,rate_eq b.pos]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by linarith only [hw] : 0 ≤ weight x)
  have h₅ := mul_nonpos_of_nonpos_of_nonneg (weight_slope hi').2 (sq_nonneg (v x))
  rw [lap_smul,Pi.smul_apply,smul_eq_mul,show f = dx v + (fun _ => rate K) from rfl,
    lap_add (c2 (dx_smooth b.reg)).contDiffAt contDiffAt_const,
    lap_const,Pi.zero_apply,add_zero] at hl
  linarith only [b.diff hi,b.slope _ hi',h₄,h₅,hw.2,
    mul_le_mul_of_nonneg_left hl b.ep.le,b.slope_cost]

end Ready

end Tangential.Wall.Automatic
