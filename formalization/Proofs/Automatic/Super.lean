module
public import Proofs.Automatic.Ratio

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def radius := width/2
def test (v : Field) := diff v (-width)
def potential (v : Field) : Field := fun z => 2*weight z*v z

lemma radius_pos : 0 < radius := half_pos width_pos
lemma radius_small : radius ≤ 1/16 := by norm_num [radius,width]
lemma first_in : -width ∈ strip := ⟨le_rfl,neg_le_self width_pos.le⟩

variable {z : Pt} {v F : Field} {K δ ε : ℝ}

lemma disk_in (hz : rad2 0 z ≤ radius^2) :
    z ∈ region (-width) ∧ radius ≤ z.1-(-width) := by
  have h := disk_coords radius_pos hz
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero] at h
  have hl := abs_le.mp h.1
  have hy := abs_le.mp h.2
  change (z ∈ Icc (-width) width ×ˢ Icc (-1) 1) ∧ _
  unfold radius width at *
  exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,by linarith⟩

namespace Ready
variable (b : Ready K δ ε v F)
include b

lemma test_pos (hz : rad2 0 z ≤ radius^2) : 0 < test v z :=
  (mul_pos (rate_pos b.pos) (radius_pos.trans_le (disk_in hz).2)).trans_le
    (b.strict first_in (b.sliding first_in) z (disk_in hz).1)

lemma test_upper (hz : rad2 0 z ≤ radius^2) : test v z ≤ 2*K := by
  have hi := (disk_in hz).1
  rw [test,diff_value]
  linarith only [(abs_le.mp (b.bound _ (inner_sub (region_in first_in hi)))).1,
    (abs_le.mp (b.bound _ (inner_sub (reflected_in first_in hi)))).2]

lemma test_strict (hz : rad2 0 z ≤ radius^2) :
    radius/2 ≤ lin ε (potential v) (test v) z := by
  obtain ⟨hi,ht⟩ := disk_in hz
  have hp := (weight_bound (inner_sub (region_in first_in hi))).1
  have he := b.reflected first_in hi (lt_of_sub_pos (radius_pos.trans_le ht))
  rw [diff_value] at he
  rw [lin,potential,test,diff_value]
  linarith only [ht,he,mul_nonneg (by linarith only [hp] : 0 ≤ weight z)
    (sq_nonneg (v (reflect (-width) z)-v z))]

lemma plus (hz : z ∈ box) : lin ε (potential v) (v+level) z ≤ δ := by
  have hp := (weight_bound hz).1
  have ht := (abs_le.mp (b.approx _ hz)).1
  rw [source,Pi.mul_apply,Pi.mul_apply] at ht
  rw [lin,potential,lap_add (c2 b.reg).contDiffAt (c2 level_reg).contDiffAt,level_lap,add_zero,
    b.pde _ hz,Pi.add_apply]
  linarith only [ht,mul_nonneg (by linarith only [hp] : 0 ≤ weight z) (sq_nonneg (v z+level z))]

end Ready

end Tangential.Wall.Automatic
