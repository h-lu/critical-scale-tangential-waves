module
public import Proofs.Automatic.Peak

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {A : ℝ → Field} {a C : ℝ} {x : Pt}
namespace Peak
variable (b : Peak g A a C)

lemma pde (x : Pt) (hx : x ∈ g.Ω) :
    b.r^2 * lap b.w x = (b.P x - b.w x) * b.w x := by
  have hh := b.hp
  have hm := b.mp
  have hn := b.geo.isOpen.mem_nhds hx
  rw [b.r_sq,b.w_val,b.p_val,w,lap_smul,Pi.smul_apply,smul_eq_mul,
    lap_sub (b.sel.sol.2.1.2.contDiffAt hn) (b.sol.2.1.2.contDiffAt hn),p,Pi.sub_apply]
  field_simp
  linarith only [b.sel.sol.2.2.2 _ hx,b.sol.2.2.2 _ hx]

lemma state : State g.Ω b.r b.P b.w := by
  have hw := b.dom.neumann_sub b.sel.sol.2.1 b.sol.2.1 b.sel.sol.2.2.1 b.sol.2.2.1
  refine ⟨b.dom,b.rp,b.smooth,continuousOn_const.smul b.ps.continuousOn,
    b.dom.neumann_mul _ (classical_sub b.sel.sol.2.1 b.sol.2.1) hw,b.pos,b.unit,?_,b.pde⟩
  intro x hx
  rw [b.p_val]
  exact (div_pos (mul_pos two_pos ((mul_pos b.ap b.hp).trans_le (b.gap _ hx))) b.mp).le

lemma at_max (hx : x ∈ g.closed)
    (hm : ∀ y ∈ g.closed, deficit A b.h b.u y ≤ deficit A b.h b.u x) :
    b.w x = 1 := by
  obtain ⟨z,hz,_,he,hq⟩ := b.data
  have hi : A b.h x - b.u x = b.M :=
    le_antisymm (hq x hx) (he.ge.trans ((div_le_div_iff_of_pos_right b.hp).mp (hm z hz)))
  rw [b.w_val,hi,div_self b.mp.ne']

lemma peak_values (hx : x ∈ g.closed) (hw : b.w x = 1) :
    2*b.p x ≤ b.M ∧ b.u x ≤ g.p x - b.M/2 ∧ |g.q x| ≤ b.M/2+C*b.h := by
  have he := b.state.max_value hx hw
  rw [b.p_val,div_le_one b.mp] at he
  rw [b.w_val,div_eq_iff b.mp.ne',one_mul] at hw
  refine ⟨he,?_,?_⟩
  · change 2*(A b.h x-g.p x) ≤ b.M at he
    linarith only [he,hw]
  linarith only [he,(abs_le.mp (b.diff x hx)).1]

lemma bound (hx : x ∈ g.closed) : b.p x ≤ |g.q x| + C*b.h := by
  linarith only [(abs_le.mp (b.diff _ hx)).2]

lemma scale : b.r^2 * b.M = b.h^3 := by rw [b.r_sq,div_mul_cancel₀ _ b.mp.ne']

lemma cubic (x : Pt) : (A b.h x - b.u x)^3 = b.M^3 * b.w x^3 := by
  rw [b.w_val,← mul_pow,mul_div_cancel₀ _ b.mp.ne']

end Peak

end Tangential.Wall.Automatic
