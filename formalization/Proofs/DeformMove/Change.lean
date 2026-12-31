module
public import Proofs.DeformGap.Dimension

/-! Linear changes of variables preserving the energy and rescaling mass. Kernel tests are transported against the entire domain. -/
@[expose] public noncomputable section
namespace Tangential.DeformMove
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open WholeGap DeformGap Deformation

variable {K E : Type} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
  {D D' D'' P P' : E → Prop} {m m' m'' q q' q'' : E → ℝ} {r s a : ℝ} {n : ℕ}
  {e g : E ≃ₗ[K] E}

structure Change (e : E ≃ₗ[K] E) (D : E → Prop) (m q : E → ℝ)
    (D' : E → Prop) (m' q' : E → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  dom : ∀ v, D' (e v) ↔ D v
  mass : ∀ v, D v → m' (e v) = r * m v
  form : ∀ v, D v → q' (e v) = q v

lemma along (e : E ≃ₗ[K] E) (h : ∀ v, P' (e v) ↔ P v) :
    Directions K P' n ↔ Directions K P n := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => e.symm (v i),fun z hz => (h _).mp ?_⟩
    simpa only [map_sum,map_smul,LinearEquiv.apply_symm_apply] using hv z hz
  · rintro ⟨v,hv⟩
    refine ⟨fun i => e (v i),fun z hz => ?_⟩
    simpa only [map_sum,map_smul] using (h _).mpr (hv z hz)

lemma along_count (e : E ≃ₗ[K] E) (h : ∀ v, P' (e v) ↔ P v) :
    Count K P' n ↔ Count K P n := and_congr (along e h) (not_congr (along e h))

namespace Change
variable (h : Change e D m q D' m' q' r)
include h

lemma trans (k : Change g D' m' q' D'' m'' q'' s) :
    Change (e.trans g) D m q D'' m'' q'' (s*r) := by
  refine ⟨mul_pos k.pos h.pos,fun v => (k.dom _).trans (h.dom v),fun v hv => ?_,fun v hv => ?_⟩
  · rw [LinearEquiv.trans_apply,k.mass _ ((h.dom _).mpr hv),h.mass v hv,mul_assoc]
  · exact (k.form _ ((h.dom _).mpr hv)).trans (h.form v hv)

lemma below (a : ℝ) (v : E) :
    Below D' m' q' a (e v) ↔ Below D m q (a*r) v := by
  rw [Below,Below,h.dom]
  by_cases hv : D v
  · rw [h.mass v hv,h.form v hv,mul_pos_iff_of_pos_left h.pos,mul_assoc]
  · simp [hv]

lemma gap (hn : ¬ Directions K (Below D m q (a*r)) n) :
    ¬ Directions K (Below D' m' q' a) n :=
  mt (along e (h.below a)).mp hn

lemma negative : Count K (Below D' m' q' 0) n ↔ Count K (Below D m q 0) n := by
  simpa only [zero_mul] using (along_count (n:=n) e (h.below 0))

lemma null (ha : ∀ {u v}, D u → D v → D (u+v)) (v : E) :
    kernel D' m' q' (e v) ↔ kernel D m q v := by
  by_cases hv : D v
  · simp only [kernel,h.dom,h.mass v hv,mul_pos_iff_of_pos_left h.pos,h.form v hv]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
    · intro he u hu
      have hh := he (e u) ((h.dom _).mpr hu)
      rwa [← map_add,h.form _ (ha hu hv),h.form _ hu] at hh
    intro he u hu
    obtain ⟨w,rfl⟩ := e.surjective u
    have hw := (h.dom _).mp hu
    rw [← map_add,h.form _ (ha hw hv),h.form _ hw,he _ hw]
  · simp only [kernel,h.dom,hv,false_and]

lemma nullity (ha : ∀ {u v}, D u → D v → D (u+v)) :
    Count K (kernel D' m' q') n ↔ Count K (kernel D m q) n :=
  along_count e (h.null ha)

end Change

end Tangential.DeformMove

