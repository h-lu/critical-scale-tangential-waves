module
public import Proofs.IndexDir.Unit

/-! Mass convergence controls bounded potential and end terms. Projection only decreases the positive reference energy. -/
@[expose] public noncomputable section
namespace Tangential.IndexDir
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Repeat Nodal

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U Y : Field} {i j m : ℕ} {C B T M K l ε : ℝ}

open Galerkin

variable {V : Fin n → Jet} {z : Coef n} {α : ℕ → Coef n}

lemma combo_form (ha : Allowed (some T) W) (hv : ∀ i, CellForm (some T) (V i))
    (a : Coef n) : CellForm (some T) (combo V a) :=
  CellForm.sum ha _ (fun i _ => (hv i).smul _)

def project (b : Frame c T) (s : Finset Index) (ha : Allowed (some T) W)
    (hv : ∀ i, CellForm (some T) (V i)) : Coef n →ₗ[ℝ] Field where
  toFun a := b.proj s (combo V a).1
  map_add' a a' := by
    rw [map_add,Prod.fst_add,Frame.proj,Frame.proj,Frame.proj,← map_add]
    congr 1
    ext i
    exact pair_add (combo_form ha hv a).l2 (combo_form ha hv a').l2 (b.basis.l2 _)
  map_smul' r a := by
    rw [map_smul,Prod.smul_fst,Frame.proj,Frame.proj,← map_smul]
    congr 1
    ext i
    exact pair_smul _ r _ _

lemma combo_energy (ha : Allowed (some T) W) (hu : Matched U)
    (hv : ∀ i, CellForm (some T) (V i)) (hz : Tendsto α atTop (𝓝 z)) :
    Tendsto (fun k => cellQ (some T) U (combo V (α k))) atTop
      (𝓝 (cellQ (some T) U (combo V z))) := by
  have he (a : Coef n) : cellQ (some T) U (combo V a) =
      ∑ i, a i * ∑ j, a j * energy (some T) U (V j) (V i) := by
    rw [← energy_self,show energy (some T) U (combo V a) (combo V a) = _ from energy_linear hu a hv (combo_form ha hv a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [energy_comm]
    exact congrArg (a i * ·) (energy_linear hu a hv (hv i))
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hz i).mul
    (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hz j).mul_const _)

def correction (T l K : ℝ) (W f : Field) :=
  K * pair (some T) f ((ends T l).indicator f) - 2 * pair (some T) (W*f) f

lemma split_bil (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : CellForm (some T) v) :
    bil T l K (c.U W) v v =
      cellQ (some T) (liftLine c.upper) v + correction T l K W v.1 := by
  rw [bil,← energy_self,hc.shift_pairing hw hv hv,pair_smul,correction]
  ring

lemma correction_limit {F : ℕ → Field} (hw : PositiveCell c.upper W)
    (h : InMass (some T) F f) :
    Tendsto (fun k => correction T l K W (F k)) atTop (𝓝 (correction T l K W f)) := by
  obtain ⟨B,hB⟩ := hw.2.1
  have hm : InMass (some T) (fun k => W * F k) (W*f) :=
    h.mul_bounded (G:=fun _ => W) (fun _ => hw.1.1.continuous) (fun _ x => hB x trivial)
      (by rw [Metric.tendstoUniformly_iff]; intro ε hε; simp [hε])
  exact ((h.pair (mass_ends h)).const_mul K).sub ((hm.pair h).const_mul 2)

lemma strict (ha : Allowed (some T) W) (hu : Matched U)
    (hv : ∀ i, CellForm (some T) (V i))
    (hh : ∀ i j, bil T l K U (V i) (V j) = if i = j then -2 else 0) (hz : z ≠ 0) :
    bil T l K U (combo V z) (combo V z) < 0 := by
  have h (i : Fin n) : bil T l K U (V i) (combo V z) = z i * (-2) := by
    rw [comm,show bil T l K U (combo V z) (V i) = _ from linear hu z hv (hv i)]
    simp [hh]
  rw [show bil T l K U (combo V z) (combo V z) = _ from linear hu z hv (combo_form ha hv z)]
  simp_rw [h,← mul_assoc,← pow_two]
  rw [← Finset.sum_mul]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  exact mul_neg_of_pos_of_neg (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩) (by norm_num)

end Tangential.IndexDir
