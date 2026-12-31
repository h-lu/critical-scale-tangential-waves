module
public import Proofs.Rectangle.Approx

/-! Finite orthogonal projection with the actual inverse mode masses.
The finite indexing need only be injective on the chosen set. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Finset Set
variable {ι : Type} {s : Finset ι} {r : ι → Idx} {f : Field} {k : ℝ}

def comb (s : Finset ι) (r : ι → Idx) (u : ι → ℝ) : Field :=
  ∑ i ∈ s, u i • e (r i)

def coef (r : ι → Idx) (f : Field) (i : ι) := (wt (r i):ℝ) * M (e (r i)) f
def proj (s : Finset ι) (r : ι → Idx) (f : Field) := comb s r (coef r f)

lemma comb_smooth (s : Finset ι) (r : ι → Idx) (u : ι → ℝ) : ContDiff ℝ 2 (comb s r u) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [comb,sum_empty]; exact contDiff_const
  | @insert i s hi ih =>
    rw [comb,sum_insert hi]
    exact ((smooth (r i)).const_smul (u i)).add ih

lemma proj_smooth (s : Finset ι) (r : ι → Idx) (f : Field) :
    ContDiff ℝ 2 (proj s r f) := comb_smooth ..

lemma M_comb (s : Finset ι) (r : ι → Idx) (u : ι → ℝ) (hf : Continuous f) :
    M (comb s r u) f = ∑ i ∈ s, u i * M (e (r i)) f := by
  rw [comb,M_sum _ (fun i _ => (cont _).const_smul (u i)) hf]
  simp only [M_smul]

lemma K_comb (s : Finset ι) (r : ι → Idx) (u : ι → ℝ) (hf : ContDiff ℝ 2 f) (k : ℝ) :
    K k (comb s r u) f = ∑ i ∈ s, u i * (val k (r i) * M (e (r i)) f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comb,K]
  | @insert i s hi ih =>
    rw [comb,sum_insert hi,← comb,K_add (f:=u i • e (r i)) ((smooth (r i)).const_smul (u i))
      (comb_smooth ..) hf,K_smul,green hf,ih,sum_insert hi]

lemma M_axis (hr : InjOn r s) (u : ι → ℝ) {i : ι} (hi : i ∈ s) :
    M (e (r i)) (comb s r u) = u i * (wt (r i):ℝ)⁻¹ := by
  classical
  rw [M_sym,M_comb _ _ _ (cont _),sum_eq_single_of_mem i hi]
  · rw [e_norm]
  intro j hj hji
  have h : r j ≠ r i := fun e => hji (hr hj hi e)
  rw [orth,ite_eq_right h,mul_zero]

lemma M_proj (hr : InjOn r s) (f : Field) {i : ι} (hi : i ∈ s) :
    M (e (r i)) (proj s r f) = M (e (r i)) f := by
  rw [proj,M_axis hr _ hi,coef]
  have hh := wt_pos (r i)
  field_simp

lemma M_rem (hr : InjOn r s) (hf : Continuous f) {i : ι} (hi : i ∈ s) :
    M (e (r i)) (f-proj s r f) = 0 := by
  rw [M_sym,M_sub hf (proj_smooth ..).continuous (cont _),M_sym f,M_sym (proj s r f),
    M_proj hr f hi,sub_self]

lemma M_perp (hr : InjOn r s) (hf : Continuous f) (u : ι → ℝ) :
    M (comb s r u) (f-proj s r f) = 0 := by
  rw [M_comb _ _ _ (hf.sub (proj_smooth ..).continuous)]
  exact sum_eq_zero (fun i hi => by rw [M_rem hr hf hi,mul_zero])

lemma K_perp (hr : InjOn r s) (hf : ContDiff ℝ 2 f) (u : ι → ℝ) :
    K k (comb s r u) (f-proj s r f) = 0 := by
  rw [K_comb _ _ _ (f:=f-proj s r f) (hf.sub (proj_smooth ..)) k]
  exact sum_eq_zero (fun i hi => by rw [M_rem hr hf.continuous hi,mul_zero,mul_zero])

lemma M_comb_sq (hr : InjOn r s) (u : ι → ℝ) :
    M (comb s r u) (comb s r u) = ∑ i ∈ s, u i^2 * (wt (r i):ℝ)⁻¹ := by
  rw [M_comb _ _ _ (comb_smooth ..).continuous]
  exact sum_congr rfl fun i hi => by rw [M_axis hr u hi]; ring

lemma K_comb_sq (hr : InjOn r s) (u : ι → ℝ) (k : ℝ) :
    K k (comb s r u) (comb s r u) =
      ∑ i ∈ s, u i^2 * (wt (r i):ℝ)⁻¹ * val k (r i) := by
  rw [K_comb _ _ _ (comb_smooth ..) k]
  exact sum_congr rfl fun i hi => by rw [M_axis hr u hi]; ring

end Tangential.Rect
