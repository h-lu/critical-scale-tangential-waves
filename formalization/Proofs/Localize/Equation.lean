module
public import Proofs.Localize.Remainder

public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Flat
variable {O : Set Pt} {u w : V} {a : SupField} {η F : Field} {b : Jet} {f : M}

lemma high_zero (u : V) : High 0 u := by
  rw [High,Nat.cast_zero,contDiff_zero]
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht (v : M) : Tendsto (fun t => ‖T t v - T s v‖^2) (𝓝 s) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
      ((T_cont v).continuousAt (x:=s)).tendsto).pow 2
  have hh := ((ht (j u)).add ((ht (x u)).add (ht (y u)))).sqrt
  simp only [add_zero,Real.sqrt_zero] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Real.sqrt_sq (norm_nonneg (liftT t u - liftT s u)),graph_norm,map_sub,map_sub,map_sub]
  simp only [j_shift,x_shift,y_shift]

lemma local_pair (hO : IsOpen O) (h : Cut O η) (hu : Rep u b) (hf : ⇑f =ᵐ[μ D] η*F)
    (he : LocalTest D a b F η) (v : V) :
    ⟪tangent a u,mult h.weight (tangent a v) + mult (first a h) (j v)⟫ +
      ⟪y u,mult h.weight (y v) + mult h.y.weight (j v)⟫ = ⟪f,j v⟫ := by
  have ha : Agree D D O := ⟨opened,opened,hO,rfl⟩
  obtain ⟨q,hq⟩ := encode (ha.chop h (represents v).form)
  rw [← tan_chop a h (represents v) hq,← y_chop h (represents v) hq,
    inner_eq (rep_tangent a hu) (rep_tangent a hq),inner_eq hu.y hq.y,
    inner_eq hf (represents v).val]
  exact he _ (represents v).form

lemma problem (hO : IsOpen O) (h : Cut O η) (hu : Rep u b) (hw : Rep w (chop η b))
    (hf : ⇑f =ᵐ[μ D] η*F) (he : LocalTest D a b F η) :
    Problem a w (ordinary a h u f) (gx a h u) (gy a h u) := by
  intro v
  have hi := local_pair hO h hu hf he v
  rw [inner_add_right,inner_add_right,← mult_pair,← mult_pair,← mult_pair,← mult_pair] at hi
  rw [form_pair,j_chop h hu hw,tan_chop a h hu hw,y_chop h hu hw,
    inner_add_left,inner_add_left]
  have hh : ⟪mult (first a h) (j u),tangent a v⟫ =
      ⟪gx a h u,x v⟫ - ⟪mult (a*first a h) (j u),y v⟫ := by
    rw [tangent_apply,inner_sub_right,← mult_pair a,mult_mul];rfl
  rw [hh]
  simp only [ordinary,gy,second,map_sub,sub_apply,inner_sub_left,inner_add_left]
  linarith only [hi]

lemma local_gain {n : ℕ} (hO : IsOpen O) (h : Cut O η) (hu : Rep u b)
    (hw : Rep w (chop η b)) (hf : ⇑f =ᵐ[μ D] η*F) (he : LocalTest D a b F η)
    (ha : ContDiff ℝ ∞ (move a)) (hh : High n u) (hr : Reg n f) :
    High (n+1) w := by
  obtain ⟨h₁,h₂,h₃⟩ := loads h ha hh hr
  exact (problem hO h hu hw hf he).gain ha h₁ h₂ h₃

end Flat

end Tangential.Wall
