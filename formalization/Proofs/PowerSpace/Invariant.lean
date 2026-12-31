module
public import Proofs.PowerSpace.Rank

/-! For a constant line cell the scalar subspace reduces the full form, so both cuts may coincide. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

variable {S₀ : Submodule ℝ M}

def Reduces (m A : Form M) (a : ℝ) (S₀ : Submodule ℝ M) :=
  (∀ x, ∃ y ∈ S₀, Perp m S₀ (x-y)) ∧
  ∀ x, Perp m S₀ x → Perp A S₀ x ∧ a*m x x ≤ A x x

lemma projection_exists (hm : Metric m) (h : ∀ x, ∃ y ∈ S₀, Perp m S₀ (x-y)) :
    ∃ P : M →ₗ[ℝ] M, (∀ x, P x ∈ S₀) ∧ ∀ x, Perp m S₀ (x-P x) := by
  choose p hp hq using h
  have unique (x y) (hy : y ∈ S₀) (h₁ : ∀ v ∈ S₀, m x v = m y v) : p x = y := by
    have h₂ := hq x _ (S₀.sub_mem (hp x) hy)
    rw [map_sub m,LinearMap.sub_apply,h₁ _ (S₀.sub_mem (hp x) hy)] at h₂
    exact sub_eq_zero.mp (hm.definite _ (by rw [map_sub m,LinearMap.sub_apply]; linarith only [h₂]))
  have he (x v) (hv : v ∈ S₀) : m x v = m (p x) v := by
    have hh := hq x v hv
    rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
  refine ⟨{ toFun := p, map_add' := ?_, map_smul' := ?_ },hp,hq⟩
  · intro x y
    refine unique _ _ (S₀.add_mem (hp x) (hp y)) fun v hv => ?_
    simp only [map_add,LinearMap.add_apply,he x v hv,he y v hv]
  intro s x
  refine unique _ _ (S₀.smul_mem _ (hp x)) fun v hv => ?_
  simp only [map_smul,LinearMap.smul_apply,he x v hv,RingHom.id_apply]

lemma extend_split (hm : Metric m) (hA : Metric A)
    (p : Split m A a S L) (hs : S ≤ E) (hp : S ≤ S₀)
    (he : ∀ x ∈ E, ∃ y ∈ S, Perp m S₀ (x-y))
    (hr : Reduces m A a S₀) : Split m A a E L := by
  have decomp (x : M) (hx : x ∈ E) (ho : Perp m L x) :
      ∃ y ∈ S, Perp m L y ∧ Perp m S₀ (x-y) := by
    obtain ⟨y,hy,h⟩ := he x hx
    refine ⟨y,hy,fun v hv => ?_,h⟩
    have ht := h v (hp (p.sub hv))
    rw [map_sub,LinearMap.sub_apply,ho _ hv,zero_sub,neg_eq_zero] at ht
    exact ht
  refine ⟨p.sub.trans hs,p.low,fun x hx ho => ?_,fun x hx ho v hv => ?_⟩
  · obtain ⟨y,hy,ht,hq⟩ := decomp x hx ho
    obtain ⟨hi,hg⟩ := hr.2 _ hq
    have add (F : Form M) (hF : Metric F) (h : Perp F S₀ (x-y)) :
        F x x = F (x-y) (x-y) + F y y := by
      have hz := h _ (hp hy)
      rw [map_sub,LinearMap.sub_apply] at hz
      simp only [map_sub,LinearMap.sub_apply,hF.symm y x]
      linarith only [hz]
    rw [add m hm hq,add A hA hi,mul_add]
    exact add_le_add hg (p.high _ hy ht)
  obtain ⟨y,hy,ht,hq⟩ := decomp x hx ho
  have hh := (hr.2 _ hq).1 v (hp (p.sub hv))
  rwa [map_sub,LinearMap.sub_apply,p.cross _ hy ht _ hv,sub_zero] at hh

theorem invariant (hm : Metric m) (hA : Metric A) (hd : ∀ x, m x x ≤ A x x)
    (hk : 0 < k) (ha : k < a) (ht : a < d) (hr : Reduces m A a S₀) :
    Ready m A k d S₀ := by
  obtain ⟨P,hP,hh⟩ := projection_exists hm hr.1
  refine ⟨a,a,1,hm,hA,hd,hk,ha,hk.trans ha,ht,zero_le_one,?_⟩
  intro E₀ D₀ hE hD hs
  let S := E₀.map P ⊔ D₀
  have hp : S ≤ S₀ := sup_le (by rintro _ ⟨x,_,rfl⟩; exact hP x) hs
  obtain ⟨L,p⟩ := cut hm hA S a
  refine ⟨E₀ ⊔ S,S,L,L,inferInstance,le_sup_left,le_sup_right,le_sup_right,hp,
    extend_split hm hA p le_sup_right hp ?_ hr,p,fun x hx => ⟨x,hx,rfl,by rw [one_mul]⟩⟩
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨P u + v,S.add_mem ((show E₀.map P ≤ S from le_sup_left) (show P u ∈ E₀.map P from ⟨u,hu,rfl⟩)) hv,?_⟩
  rw [add_sub_add_right_eq_sub]
  exact hh _

end Tangential.PowerSpace
