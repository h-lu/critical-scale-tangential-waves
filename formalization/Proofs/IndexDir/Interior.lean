module
public import Proofs.IndexDir.Grid

/-! The interior pieces are isotropic and independent modulo the weak kernel. Both end pieces are reserved for localization. -/
@[expose] public noncomputable section
namespace Tangential.IndexDir
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Repeat Nodal

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U Y : Field} {i j m : ℕ} {C B T M K l ε : ℝ}

def ends (T l : ℝ) := {p ∈ slab T | p.2 < l ∨ T-l < p.2}

lemma ends_sub : ends T l ⊆ slab T := fun _ hx => hx.1
lemma ends_meas : MeasurableSet (ends T l) :=
  (Ends.slab_o T).measurableSet.inter
    ((measurableSet_lt measurable_snd measurable_const).union
      (measurableSet_lt measurable_const measurable_snd))

namespace Grid
variable (G : Grid c W Y T l n)

def piece (T l : ℝ) (Y : Field) (i : Fin n) := part (arc T l (i.val+1)) Y

include G

lemma hu : Matched (c.U W) := (G.lines.matched_iff _).mpr (.inr G.cell)

lemma form (i : Fin n) : CellForm (some T) (piece T l Y i) :=
  (G.sides _ (by omega)).form (repeated T _ _) G.mode.form

lemma apart (i j : Fin n) (h : i ≠ j) :
    Disjoint (arc T l (i.val+1)) (arc T l (j.val+1)) :=
  Repeat.disjoint G.allowed.1 G.pos G.length (by omega) (by omega)
    (fun he => h (Fin.ext (Nat.succ.inj he)))

lemma neutral (i j : Fin n) :
    energy (some T) (c.U W) (piece T l Y i) (piece T l Y j) = 0 := by
  by_cases h : i = j
  · subst j
    rw [energy_self]
    exact part_zero G.mode (G.form i)
  exact Nodal.disjoint (G.apart i j h) _ _ _

lemma vanishes (i : Fin n) (hx : x ∈ ends T l) : (piece T l Y i).1 x = 0 := by
  apply indicator_of_notMem
  intro h
  have he := local_arc G.allowed.1 G.pos G.length (k:=0) (hi:=show i.val+1 < n+2 by omega)
    (by rw [zero_smul,sub_zero]; exact hx.1) h
  rw [zero_smul,sub_zero] at he
  rcases hx.2 with hh|hh
  · have hh' : 1 ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos i.val
    exact hh.not_ge ((le_mul_of_one_le_left G.pos.le hh').trans he.1.le)
  have h₁ : ((i.val+1+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : i.val+1+1 ≤ n+1)
  have h₂ := he.2.trans_le (mul_le_mul_of_nonneg_right h₁ G.pos.le)
  rw [G.length] at hh
  push_cast at hh h₂
  linarith

lemma independent (a : Fin n → ℝ) (hn : ∀ w, CellForm (some T) w →
    energy (some T) (c.U W) (∑ i, a i • piece T l Y i) w = 0) : a = 0 := by
  let y := ∑ i, a i • piece T l Y i
  have hy : CellForm (some T) y := CellForm.sum G.allowed _ (fun i _ => (G.form i).smul _)
  have he (x : Pt) : y.1 x = ∑ i, a i * (piece T l Y i).1 x := by
    simp only [y,fst_jet_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hcont : Continuous y.1 := by
    rw [show y.1 = _ from funext he]
    exact continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (G.sides (i.val+1) (by omega)).continuous)
  have hk := G.lines.weak_kernel G.cell G.allowed.2 hy hcont hn
  have hz : y.1 = 0 := by
    apply G.lines.kernel_zero G.lines.rank_bounds G.cell hk (a:=l/2)
    filter_upwards [isOpen_Ioo.mem_nhds (show l/2 ∈ Ioo 0 l from
      ⟨half_pos G.pos,half_lt_self G.pos⟩)] with z hz s
    rw [he]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (G.vanishes i ?_)
    have h₁ : l ≤ T := G.length.symm ▸ le_mul_of_one_le_left G.pos.le
      (show (1:ℝ) ≤ ((n+2:ℕ):ℝ) by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact ⟨⟨hz.1,hz.2.trans_le h₁⟩,.inl hz.2⟩
  ext i
  let p : Pt := (0,((i.val+1:ℕ):ℝ)*l+l/2)
  have hp : p ∈ arc T l (i.val+1) := midpoint T G.pos (i.val+1)
  have h₀ := congrFun hz p
  rw [he,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj
    exact mul_eq_zero_of_right _ (indicator_of_notMem
      (disjoint_left.mp (G.apart i j hj.symm) hp) _))] at h₀
  change a i * (arc T l (i.val+1)).indicator Y p = 0 at h₀
  rw [indicator_of_mem hp] at h₀
  exact (mul_eq_zero.mp h₀).resolve_right ((G.sides _ (by omega)).interior _ hp)

end Grid

end Tangential.IndexDir
