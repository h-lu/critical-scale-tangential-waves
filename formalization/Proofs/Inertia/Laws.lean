module
public import Proofs.DeformMove.Gap

/-! Algebra for counting directions on representatives, including the mass-zero subspace. -/
@[expose] public noncomputable section
namespace Tangential.Inertia
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap

variable {K E : Type} [RCLike K] [AddCommGroup E] [Module K E] {D : E → Prop}
  {m q : E → ℝ} {v w : E} {n k : ℕ} {a : ℝ}

structure Laws (K : Type) [RCLike K] [Module K E] (D : E → Prop) (m q : E → ℝ) : Prop where
  add : ∀ {v w}, D v → D w → D (v+w)
  scalar : ∀ {v}, D v → ∀ z : K, D (z • v)
  mass : ∀ {v}, D v → ∀ z : K, m (z • v) = ‖z‖^2 * m v
  form : ∀ {v}, D v → ∀ z : K, q (z • v) = ‖z‖^2 * q v
  positive : ∀ {v}, D v → q v < 0 → 0 < m v

def Null (D : E → Prop) (q : E → ℝ) (v : E) := D v ∧ ∀ u, D u → q (u+v) = q u

lemma Null.add (h : Null D q v) (k : Null D q w)
    (ha : ∀ {v w}, D v → D w → D (v+w)) : Null D q (v+w) := by
  refine ⟨ha h.1 k.1,fun u hu => ?_⟩
  rw [← add_assoc,k.2 _ (ha hu h.1),h.2 _ hu]

lemma one_dir {P : E → Prop} (h : ∀ z : K, z ≠ 0 → P (z • v)) : Directions K P 1 := by
  refine ⟨fun _ => v,fun z hz => ?_⟩
  rw [Fin.sum_univ_one]
  exact h _ (fun he => hz (funext fun i => by fin_cases i; exact he))

lemma empty_dir (K : Type) [RCLike K] [Module K E] (P : E → Prop) : Directions K P 0 :=
  ⟨fun _ => 0,fun _ hz => (hz (funext (fun i => Fin.elim0 i))).elim⟩

namespace Laws
variable (h : Laws K D m q)
include h

lemma sub (hv : D v) (hw : D w) : D (v-w) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using h.add hv (h.scalar hw (-1))

lemma zero (hv : D v) : D 0 ∧ q 0 = 0 ∧ m 0 = 0 := by
  simpa using And.intro (h.scalar hv 0) (And.intro (h.form hv 0) (h.mass hv 0))

lemma neg (hv : D v) (hq : q v < 0) : Below D m q 0 v :=
  ⟨hv,h.positive hv hq,by rwa [zero_mul]⟩

lemma neg_dir (hv : D v) (hq : q v < 0) : Directions K (Below D m q 0) 1 := by
  refine one_dir (v:=v) fun z hz => h.neg (h.scalar hv z) ?_
  rw [h.form hv z]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) hq

lemma null_zero (hv : Null D q v) : q v = 0 := by
  have he := hv.2 _ (h.zero hv.1).1
  rwa [zero_add,(h.zero hv.1).2.1] at he

lemma null_smul (hv : Null D q v) (z : K) : Null D q (z • v) := by
  refine ⟨h.scalar hv.1 _,fun u hu => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hx := h.scalar hu z⁻¹
  have he := h.form (h.add hx hv.1) z
  rw [smul_add,smul_inv_smul₀ hz,hv.2 _ hx,← h.form hx,smul_inv_smul₀ hz] at he
  exact he

lemma of_kernel (hv : kernel D m q v) : Null D q v := by
  have he := hv.2.2 v hv.1
  rw [← two_smul K,h.form hv.1,RCLike.norm_two] at he
  have hz : q v = 0 := by linarith
  exact ⟨hv.1,fun u hu => by rw [hv.2.2 u hu,hz,add_zero]⟩

lemma to_kernel (hv : Null D q v) (hm : 0 < m v) : kernel D m q v :=
  ⟨hv.1,hm,fun u hu => by rw [hv.2 u hu,h.null_zero hv,add_zero]⟩

lemma null_dir (hv : kernel D m q v) : Directions K (kernel D m q) 1 := by
  refine one_dir (v:=v) fun z hz => h.to_kernel (h.null_smul (h.of_kernel hv) z) ?_
  rw [h.mass hv.1]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) hv.2.1

lemma span (hv : kernel D m q v) (hw : kernel D m q w)
    (hn : ¬ Directions K (kernel D m q) 2) : ∃ z : K, m (v - z • w) ≤ 0 := by
  by_contra! hne
  apply hn
  refine ⟨![v,w],fun t ht => ?_⟩
  rw [Fin.sum_univ_two]
  change kernel D m q (t 0 • v + t 1 • w)
  apply h.to_kernel ((h.null_smul (h.of_kernel hv) _).add (h.null_smul (h.of_kernel hw) _) h.add)
  by_cases h0 : t 0 = 0
  · have h1 : t 1 ≠ 0 := fun he => ht (funext (fun i => by fin_cases i <;> assumption))
    rw [h0,zero_smul,zero_add,h.mass hw.1]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1)) hw.2.1
  let z := -(t 1 / t 0)
  have he : t 0 • v + t 1 • w = t 0 • (v - z • w) := by
    rw [smul_sub,smul_smul,show t 0 * z = -t 1 by unfold z; field_simp,neg_smul,sub_neg_eq_add]
  rw [he,h.mass (h.sub hv.1 (h.scalar hw.1 _))]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)) (hne _)

end Laws

end Tangential.Inertia

