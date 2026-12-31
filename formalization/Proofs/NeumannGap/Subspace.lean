module
public import Proofs.NeumannGap.Attain

/-! Even profiles and the single mass-space constraint. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

def turn : H →L[ℝ] H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => -x)
    (Measure.measurePreserving_neg (volume : Measure ℝ))).toContinuousLinearMap

lemma turn_ae (u : H) : ⇑(turn u) =ᵐ[volume] fun t => u (-t) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg _)

def pairs (A : Weight) : Submodule ℝ (graph A) :=
  (turn.comp (J A) - J A).ker ⊓ (turn.comp (D A) + D A).ker

instance (A : Weight) : CompleteSpace (pairs A) :=
  ((turn.comp (J A) - J A).isClosed_ker.inter
    (turn.comp (D A) + D A).isClosed_ker).completeSpace_coe

variable {A : Weight} {f g : Line} {u : graph A}

lemma mem_pairs : u ∈ pairs A ↔ turn (J A u) = J A u ∧ turn (D A u) = -D A u := by
  change (turn (J A u) - J A u = 0 ∧ turn (D A u) + D A u = 0) ↔ _
  rw [sub_eq_zero,add_eq_zero_iff_eq_neg]

lemma of_sym (hj : ⇑(J A u) =ᵐ[volume] f) (hd : ⇑(D A u) =ᵐ[volume] g)
    (he : ∀ t, f (-t) = f t) (ho : ∀ t, g (-t) = -g t) : u ∈ pairs A := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  apply mem_pairs.mpr
  constructor
  · apply Lp.ext
    filter_upwards [turn_ae (J A u),hn.ae hj,hj] with x h₁ h₂ h₃
    exact h₁.trans (h₂.trans ((he x).trans h₃.symm))
  · apply Lp.ext
    filter_upwards [turn_ae (D A u),hn.ae hd,hd,Lp.coeFn_neg (D A u)] with x h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans ((ho x).trans (by rw [h₄,Pi.neg_apply,h₃])))

lemma rep_even (h : u ∈ pairs A) (t : ℝ) : rep u (-t) = rep u t := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have he : (fun x => rep u (-x)) =ᵐ[volume] rep u := by
    have he := turn_ae (J A u)
    rw [(mem_pairs.mp h).1] at he
    filter_upwards [hn.ae (rep_ae u),rep_ae u,he] with x hx hy hz
    exact hx.symm.trans (hz.symm.trans hy)
  exact congrFun (((rep_cont u).comp continuous_neg).ae_eq_iff_eq volume (rep_cont u) |>.mp he) t

lemma grad_odd (h : u ∈ pairs A) : ∀ᵐ t, D A u (-t) = -D A u t := by
  have he := turn_ae (D A u)
  rw [(mem_pairs.mp h).2] at he
  exact he.symm.trans (Lp.coeFn_neg _)

def Constrained (K : H) (u : graph A) := u ∈ pairs A ∧ ⟪K,J A u⟫ = 0

def Gap (A : Weight) (d : ℝ) (K : H) :=
  ∃ κ : ℝ, d < κ ∧ ∀ u : graph A, Constrained K u → κ * ‖J A u‖^2 ≤ ‖u‖^2

theorem restrict_attain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℝ} {L : E →L[ℝ] H} (hc : IsCompactOperator L) (S : Submodule ℝ E)
    [CompleteSpace S] (hx : ¬ ∃ κ : ℝ, d < κ ∧ ∀ u ∈ S, κ * ‖L u‖^2 ≤ ‖u‖^2) :
    ∃ (κ : ℝ) (u : E), κ ≤ d ∧ u ∈ S ∧ L u ≠ 0 ∧
      ∀ v ∈ S, ⟪u,v⟫ = κ * ⟪L u,L v⟫ := by
  have hn : ¬ ∃ κ : ℝ, d < κ ∧ ∀ u : S, κ * ‖L u.val‖^2 ≤ ‖u‖^2 := by
    rintro ⟨κ,hκ,hb⟩
    exact hx ⟨κ,hκ,fun v hv => hb ⟨v,hv⟩⟩
  obtain ⟨κ,hκ,u,hu,he⟩ := attain (L:=L.comp S.subtypeL) (hc.comp_clm S.subtypeL) d hn
  exact ⟨κ,u.val,hκ,u.property,hu,fun v hv => he ⟨v,hv⟩⟩

lemma multiplier_on {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Submodule ℝ V)
    (a b : V →ₗ[ℝ] ℝ) (h : ∀ v ∈ s, b v = 0 → a v = 0) :
    ∃ t : ℝ, ∀ v ∈ s, a v = t * b v := by
  obtain ⟨t,ht⟩ := multiplier (a.comp s.subtype) (b.comp s.subtype) (fun v => h v v.property)
  exact ⟨t,fun v hv => ht ⟨v,hv⟩⟩

theorem failure_on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : E →L[ℝ] H} (P : Submodule ℝ E) (hp : IsClosed (P : Set E))
    {d : ℝ} {K : H} (hc : IsCompactOperator L)
    (h : ¬ ∃ κ : ℝ, d < κ ∧ ∀ u : E, u ∈ P ∧ ⟪K,L u⟫ = 0 → κ * ‖L u‖^2 ≤ ‖u‖^2) :
    ∃ (κ : ℝ) (u : E) (t : ℝ), κ ≤ d ∧ (u ∈ P ∧ ⟪K,L u⟫ = 0) ∧ L u ≠ 0 ∧
      ∀ v : E, v ∈ P → ⟪u,v⟫ - κ * ⟪L u,L v⟫ = t * ⟪K,L v⟫ := by
  let b := (innerSL ℝ K).comp (L)
  let S := P ⊓ b.ker
  let : CompleteSpace S := (hp.inter b.isClosed_ker).completeSpace_coe
  have hb (v : E) : b v = ⟪K,L v⟫ := by
    simp only [b,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  have hs (v : E) : v ∈ S ↔ (v ∈ P ∧ ⟪K,L v⟫ = 0) := by
    change (v ∈ P ∧ b v = 0) ↔ _
    rw [hb]
  have hn : ¬ ∃ κ : ℝ, d < κ ∧ ∀ u ∈ S, κ * ‖L u‖^2 ≤ ‖u‖^2 := by
    simp only [hs]
    exact h
  obtain ⟨κ,u,hκ,hu,hj,he⟩ := restrict_attain hc S hn
  let a := (innerSL ℝ u) - κ • (innerSL ℝ (L u)).comp (L)
  have ha (v : E) : a v = ⟪u,v⟫ - κ * ⟪L u,L v⟫ := by
    simp only [a,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,smul_eq_mul]
  have hm : ∀ v ∈ P, b v = 0 → a v = 0 :=
    fun v hv hh => (ha v).trans (sub_eq_zero.mpr (he v ⟨hv,hh⟩))
  obtain ⟨t,ht⟩ := multiplier_on (P) a.toLinearMap b.toLinearMap hm
  refine ⟨κ,u,t,hκ,(hs u).mp hu,hj,fun v hv => ?_⟩
  rw [← ha,← hb]
  exact ht v hv

theorem failure {d : ℝ} {K : H} (hc : IsCompactOperator (J A)) (h : ¬ Gap A d K) :
    ∃ (κ : ℝ) (u : graph A) (t : ℝ), κ ≤ d ∧ Constrained K u ∧ J A u ≠ 0 ∧
      ∀ v : graph A, v ∈ pairs A → ⟪u,v⟫ - κ * ⟪J A u,J A v⟫ = t * ⟪K,J A v⟫ := by
  have hp : IsClosed (pairs A : Set (graph A)) :=
    (turn.comp (J A) - J A).isClosed_ker.inter (turn.comp (D A) + D A).isClosed_ker
  unfold Gap Constrained at h
  unfold Constrained
  exact failure_on (E:=graph A) (L:=J A) (d:=d) (K:=K) (pairs A) hp hc h

end Tangential.NeumannGap

