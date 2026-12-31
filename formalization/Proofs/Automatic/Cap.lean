module
public import Proofs.Automatic.Transformed

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Data on the fixed chart, with a small tolerance δ. The variable
v is (p-u)/D, and the lower bound follows from ordering by the upper branch. -/
structure Cap (K δ ε : ℝ) (v F : Field) : Prop where
  kp : 1 ≤ K
  dp : 0 < δ
  du : δ ≤ 1
  ep : 0 < ε
  reg : ContDiff ℝ ∞ v
  smooth : ContDiff ℝ ∞ F
  pde : ∀ z ∈ box, -(ε^2)*lap v z = weight z*v z^2 - F z
  bound : Uniform box v K
  approx : ∀ z ∈ box, |F z - source z| ≤ δ
  slope : ∀ z ∈ box, 1/4 ≤ dx F z
  lower : ∀ z ∈ box, -level z - δ ≤ v z
  outer : ∀ z ∈ box, 1+δ ≤ level z → v z ≤ 0
  high : 0 ≤ v 0

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ}
namespace OuterScale
variable (s : OuterScale g A a C)

lemma v_bounds {n : ℕ} {z : Pt} (hz : s.point n z ∈ s.d.O) :
    -|s.Q n z|-C*((s.b n).h/s.D n) ≤ s.v n z ∧ s.v n z ≤ s.L := by
  let b := s.b n
  let x := s.point n z
  have hx : x ∈ g.closed := subset_closure (s.d.inside hz)
  have ht : A b.h x - b.u x ≤ s.L * s.D n := by
    obtain ⟨_,_,_,_,he⟩ := b.data
    exact (he x hx).trans (s.bound n)
  have hb : A b.h x - g.p x ≤ |g.q x| + C*b.h := b.bound hx
  have hp : 0 < A b.h x - g.p x := (mul_pos b.ap b.hp).trans_le (b.gap x hx)
  rw [s.v_eq hz,s.q_abs hz,← mul_div_assoc,← neg_div,← sub_div,
    div_le_div_iff_of_pos_right (s.dp n),div_le_iff₀ (s.dp n)]
  change -|g.q x|-C*b.h ≤ g.p x - b.u x ∧ g.p x-b.u x ≤ _
  constructor <;> linarith only [ht,hb,b.ordered x hx,hp]

lemma exterior {n : ℕ} {z : Pt} (hz : s.point n z ∈ s.d.O) (hq : 1 < s.Q n z) :
    s.v n z ≤ 0 := by
  have hb := hq.trans_le (le_abs_self _)
  rw [s.q_abs hz,one_lt_div (s.dp n)] at hb
  rw [s.v_eq hz,div_nonpos_iff]
  exact Or.inr ⟨sub_nonpos.mpr (le_of_not_ge fun h =>
    hb.not_ge ((s.out n).last _ (subset_closure (s.d.inside hz)) h)),(s.dp n).le⟩

lemma caps {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    ∀ᶠ n in atTop, Cap (s.L+3) δ (s.ε n) (s.v n) (s.coef n) := by
  have hc := s.ratio.const_mul C
  rw [mul_zero] at hc
  filter_upwards [s.inside,s.increasing,s.coef_slope.val.approx source_reg.continuous hd,
    s.Q_val.approx level_reg.continuous (half_pos hd),hc.eventually (ge_mem_nhds (half_pos hd))]
    with n hn hi ha hq he
  have hl (z) (hz : z ∈ box) : -level z-δ ≤ s.v n z := by
    have ht := (abs_sub_abs_le_abs_sub _ _).trans (hq z hz)
    rw [abs_of_pos (by linarith [(level_bound hz).1] : 0 < level z)] at ht
    have hx : C*((s.b n).h/s.D n) ≤ δ/2 := he
    linarith only [ht,hx,(s.v_bounds (hn z hz)).1]
  refine ⟨by linarith [s.lp],hd,hu,s.ep n,s.reg n,s.coef_slope.reg n,fun _ hz =>
    s.equation (hn _ hz),?_,ha,hi,hl,?_,?_⟩
  · intro z hz
    rw [abs_le]
    constructor <;> linarith only [hu,s.lp,(level_bound hz).2,hl z hz,(s.v_bounds (hn z hz)).2]
  · intro z hz h
    exact s.exterior (hn z hz) (by linarith only [(abs_le.mp (hq z hz)).1,h,hd])
  rw [s.v_eq (hn 0 (by exact ⟨⟨by norm_num,by norm_num⟩,by norm_num,by norm_num⟩)),s.point_zero]
  exact div_nonneg (sub_nonneg.mpr (s.out n).low) (s.dp n).le

end OuterScale

end Tangential.Wall.Automatic
