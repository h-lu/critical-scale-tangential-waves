module
public import Proofs.Blowup.Focus

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {H : ℕ → ℝ} {X : ℕ → Pt} {y t C : ℝ} {U : ℕ → Field}

def scan (g : Geometry) (H : ℕ → ℝ) (X : ℕ → Pt) (U : ℕ → Field) (n : ℕ) : Field :=
  fun z => (U n (move (X n) (H n) z) - g.p (move (X n) (H n) z))/H n

namespace Focus
variable (b : Focus g H X y t)
include b

lemma q_control : Limited (fun n z => g.q (move (X n) (H n) z)/H n) := by
  obtain ⟨d⟩ := Layer.patch_exists b.geo
  have hq := d.mul_smooth d.geo.smooth_q
  obtain ⟨L,hL⟩ := hq.smooth.lipschitzWith_of_hasCompactSupport hq.compact (by simp)
  intro K hc
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  refine ⟨|t|+1+L*|D|,by positivity,?_⟩
  have ho := b.offset.abs.eventually (gt_mem_nhds (show |t| < |t|+1 by linarith))
  filter_upwards [b.moves_uniform hc b.tube_nhds,b.center.eventually b.tube_nhds,ho]
    with n hn hx ht z hz
  have he := hL.dist_le_mul (move (X n) (H n) z) (X n)
  change dist (d.q _) (d.q _) ≤ _ at he
  rw [d.q_eq (d.band (hn z hz)),d.q_eq (d.band hx),Real.dist_eq,dist_eq_norm,move,
    add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (b.pos n)] at he
  refine (sub_le_iff_le_add'.mp (abs_sub_abs_le_abs_sub _ (g.q (X n)/H n))).trans (add_le_add (le_of_lt ht) ?_)
  rw [← sub_div,abs_div,abs_of_pos (b.pos n),div_le_iff₀ (b.pos n),mul_assoc,mul_comm |D|]
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hD _ hz).trans (le_abs_self D)) (b.pos n).le) L.coe_nonneg)

lemma values (hC : 0 < C) (hu : ∀ n, g.Size (U n-g.m) (C*H n)) :
    Limited (scan g H X U) := by
  intro K hc
  obtain ⟨D,hD,hd⟩ := b.q_control K hc
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hd,b.moves_uniform hc b.tube_nhds] with n hn hm z hz
  let x := move (X n) (H n) z
  have hs : |g.q x/H n| ≤ D := hn z hz
  have ht : |U n x - g.m x| ≤ C*H n := hu n _ (hm z hz).1
  rw [abs_div,abs_of_pos (b.pos n),div_le_iff₀ (b.pos n)] at hs
  rw [Geometry.m,sub_add_eq_sub_sub] at ht
  change |(U n x-g.p x)/H n| ≤ _
  rw [abs_div,abs_of_pos (b.pos n),div_le_iff₀ (b.pos n),add_mul,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,hs,abs_nonneg (g.q x)]

end Focus

end Tangential.Wall.Blowup
