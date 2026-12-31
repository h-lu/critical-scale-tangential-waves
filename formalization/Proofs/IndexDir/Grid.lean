module
public import Proofs.IndexStrip.Crude
public import Proofs.Repeat.Count

/-! The translation Jacobi field and the resonant sine have the same grid of simple nodal domains. -/
@[expose] public noncomputable section
namespace Tangential.IndexDir
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Repeat Nodal

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U Y : Field} {i j m : ℕ} {C B T M K l ε : ℝ}

structure Grid (c : Cells) (W Y : Field) (T l : ℝ) (n : ℕ) : Prop where
  lines : c.Lines
  cell : PositiveCell c.upper W
  allowed : Allowed (some T) W
  pos : 0 < l
  length : T = ((n+2:ℕ):ℝ)*l
  mode : StrongMode (some T) (c.U W) 0 Y
  sides : ∀ i, i < n+2 → Side (arc T l i) Y

lemma wave_grid (hc : c.Lines) (hw : Wave c.upper W P) (ht : T = m*P)
    (hn : n+2 = 2*m) :
    Grid c W (dy W) T (P/2) n := by
  have hp := hw.2.1
  have hm : 0 < m := by omega
  have ha : Allowed (some T) W := ⟨by rw [ht]; positivity,repeat_period hw.2.2.1 ht⟩
  have he : T = ((n+2:ℕ):ℝ)*(P/2) := by rw [ht,hn]; push_cast; ring
  exact ⟨hc,hw.1,ha,half_pos hp,he,hw.1.dy_mode hc.isUpper ha ha.1,
    fun _ hi => side hc hw ha he hi⟩

lemma arc_mode (hm : StrongMode (some T) U 0 Y) (hl : 0 < l) (he : T = (n:ℝ)*l)
    (hf : ∀ s z, Y (s,z) = 0 ↔ Real.sin (π/l*z) = 0) (hi : i < n) :
    Side (arc T l i) Y := by
  have ha := hm.allowed
  have hp (x : Pt) (k : ℤ) : Y (x.1,x.2-k • T) = Y x :=
    ((ha.2.smul_int k).fiber x.1).sub_eq x.2
  refine ⟨hm.smooth.of_le (by decide),opened ..,?_,?_⟩
  · intro x hx
    obtain ⟨k,j,hj⟩ := boundary ha.1 hl he hi hx
    rw [← hp x k,hj,hf,show π/l*((j:ℝ)*l) = j*π by field_simp,sin_nat_mul_pi]
  rintro x ⟨k,hk⟩
  rw [← hp x k,Ne,hf]
  let z := x.2-k • T
  let t := π/l*(z-i*l)
  have h₁ : 0 < t := mul_pos (div_pos pi_pos hl) (sub_pos.mpr hk.1)
  have h₂ : t < π := by
    have hz : z < (i:ℝ)*l+l := by simpa only [Nat.cast_succ,add_mul,one_mul] using hk.2
    rw [show π = π/l*l from (div_mul_cancel₀ _ hl.ne').symm]
    exact mul_lt_mul_of_pos_left (by linarith : z-i*l < l) (div_pos pi_pos hl)
  rw [show π/l*(x.2-k • T) = t+i*π by unfold t z; field_simp; ring,sin_add_nat_mul_pi]
  exact mul_ne_zero (by positivity) (sin_pos_of_pos_of_lt_pi h₁ h₂).ne'

lemma flat_grid (hc : c.Lines) (ht : T = m*c.LStar) (hn : n+2 = 2*m) :
    ∃ Y, Grid c (liftLine c.w₀) Y T (c.LStar/2) n := by
  have hp := hc.LStar_pos
  have hm : 0 < m := by omega
  have hT : 0 < T := by rw [ht]; positivity
  let j := -(m:ℤ)
  have hfr : Angle.freq T j = -c.kStar := by
    rw [Angle.freq,div_eq_iff hT.ne',ht,← hc.critical_period]
    unfold j
    push_cast
    ring
  have hq : π/(c.LStar/2) = c.kStar := by
    rw [div_eq_iff (half_pos hp).ne']
    linarith [show c.kStar*c.LStar = 2*π from hc.critical_period]
  let Y := tensor c.φ (Angle.q T j)
  have hY : StrongMode (some T) (c.U (liftLine c.w₀)) 0 Y := by
    rw [Cells.U_w₀]
    have h := hc.lower_mode.1.tensor_mode hc.lower_confines hc.2.1 hT j
    rw [hfr,neg_sq,hc.kStar_sq,neg_add_cancel] at h
    exact h
  have he : T = ((n+2:ℕ):ℝ)*(c.LStar/2) := by rw [ht,hn]; push_cast; ring
  refine ⟨Y,hc,hc.positive_line,⟨hT,rfl⟩,half_pos hp,he,hY,fun i hi =>
    arc_mode hY (half_pos hp) he ?_ hi⟩
  intro s z
  have hj : ¬ 0 ≤ j := by unfold j; omega
  simp only [Y,tensor,Angle.q,Angle.raw,ite_eq_right hj,Angle.s,hfr,hq,neg_mul,sin_neg,
    mul_eq_zero,div_eq_zero_iff,(Angle.positive hT j).ne',(hc.lower_mode.2.2 s).ne',
    neg_eq_zero,false_or,or_false]

end Tangential.IndexDir
