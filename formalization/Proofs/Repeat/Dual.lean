module
public import Proofs.Repeat.Upper

/-! Linear algebra on the raw weak jets, including jets that are
zero almost everywhere. Independence is checked against the form
pairing, so choices of representatives cannot affect the count. -/
@[expose] public noncomputable section
namespace Tangential.Repeat
open Set MeasureTheory
variable {t : Option ℝ} {U W : Field} {d : ℕ}

def domain (t : Option ℝ) {W : Field} (ha : Allowed t W) : Submodule ℝ Jet where
  carrier := {v | CellForm t v}
  zero_mem' := CellForm.zero ha
  add_mem' := CellForm.add
  smul_mem' := fun a _ h => CellForm.smul h a

lemma onto {E : Type} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] (Fin d → ℝ))
    (h : ∀ a : Fin d → ℝ, (∀ v, ∑ i, a i * f v i = 0) → a = 0) :
    Function.Surjective f := by
  rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro g hg
  let a (i : Fin d) := g (Pi.single i 1)
  have he (y : Fin d → ℝ) : g y = ∑ i, a i * y i := by
    have hh : (∑ i, y i • (Pi.single i (1:ℝ) : Fin d → ℝ)) = y := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      g y = g (∑ i, y i • (Pi.single i (1:ℝ) : Fin d → ℝ)) := congrArg _ hh.symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm,a]
  have hz := h a (fun v => (he _).symm.trans (LinearMap.congr_fun hg v))
  apply LinearMap.ext
  intro y
  rw [he,hz]
  simp

lemma dual_vectors (hu : Matched U) (ha : Allowed t W) {v : Fin d → Jet}
    (hv : ∀ i, CellForm t (v i))
    (hn : ∀ a : Fin d → ℝ, (∀ w, CellForm t w →
      energy t U (∑ i, a i • v i) w = 0) → a = 0) :
    ∃ u : Fin d → Jet, (∀ i, CellForm t (u i)) ∧
      ∀ i j, energy t U (v i) (u j) = if i = j then 1 else 0 := by
  let f : domain t ha →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun w i => energy t U w (v i)
      map_add' := fun x y => funext fun i => energy_add hu x.property y.property (hv i)
      map_smul' := fun a w => funext fun i => energy_smul _ _ _ _ _ }
  have hs : Function.Surjective f := by
    apply onto f
    intro a hh
    apply hn
    intro w hw
    rw [energy_linear hu a hv hw]
    simp_rw [energy_comm _ _ _ w]
    exact hh ⟨w,hw⟩
  choose u h using fun j : Fin d => hs (Pi.single j 1)
  refine ⟨fun i => u i,fun i => (u i).property,fun i j => ?_⟩
  rw [energy_comm,← Pi.single_apply]
  exact congrFun (h j) i

lemma negative_gram (hu : Matched U) (ha : Allowed t W) {w : Fin d → Jet}
    (hw : ∀ i, CellForm t (w i))
    (he : ∀ i j, energy t U (w i) (w j) = if i = j then -2 else 0) :
    Directions ℝ (Negative t U) d := by
  refine ⟨w,fun a h => ?_⟩
  let v := ∑ i, a i • w i
  have hv : CellForm t v := CellForm.sum ha _ (fun i _ => (hw i).smul _)
  have hh (i : Fin d) : energy t U (w i) v = a i * (-2) := by
    unfold v
    rw [energy_comm,energy_linear hu _ hw (hw i)]
    simp [he]
  have hn : cellQ t U v < 0 := by
    rw [← energy_self,show energy t U v v = _ from energy_linear hu a hw hv]
    simp_rw [hh,← mul_assoc,← pow_two]
    rw [← Finset.sum_mul]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact mul_neg_of_pos_of_neg (Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩) (by norm_num)
  exact ⟨hv,hv.mass_pos_of_neg hn,by rw [zero_mul]; exact hn⟩

end Tangential.Repeat
