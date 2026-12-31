module
public import Proofs.GrowingAxis.Gap

/-! The orthogonal normal bound and nonempty threshold set for the second level. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation LineForm
open scoped RealInnerProductSpace
open NeumannGap

variable {c : Cells} {V φ : Line} {a b : ℝ}

lemma axis_eq (c : Cells) (φ : Line) :
    axis c φ = (√(√c.v₀))⁻¹ • stretch c.unitScale φ := by
  ext s
  simp only [axis,stretch,Cells.unitScale,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  rw [mul_comm s,mul_comm]

lemma axis_l2 (hc : c.Lines) (h : LineMode V a φ) : MemLp (axis c φ) 2 := by
  rw [axis_eq]
  exact (redo hc h).2.1.const_smul _

lemma functional (h : MemLp φ 2) :
    ∃ L : LineJet →ₗ[ℝ] ℝ, ∀ u, LineDomain univ u → L u = ∫ s, φ s * u.1 s := by
  let p : Submodule ℝ LineJet :=
    { carrier := {u | MemLp u.1 2 volume}
      zero_mem' := MemLp.zero
      add_mem' := fun {v w} hv hw => MemLp.add hv hw
      smul_mem' := fun t v hv => MemLp.const_smul hv t }
  let m : p →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ s, φ s * u.val.1 s
      map_add' := by
        intro u v
        have hu : MemLp u.val.1 2 := u.property
        have hv : MemLp v.val.1 2 := v.property
        change (∫ s, φ s * (u.val.1 s + v.val.1 s)) = _
        simp only [mul_add]
        exact integral_add (h.integrable_mul hu) (h.integrable_mul hv)
      map_smul' := by
        intro t v
        change (∫ s, φ s * (t * v.val.1 s)) = t * ∫ s, φ s * v.val.1 s
        simp only [mul_left_comm (φ _) t,integral_const_mul] }
  obtain ⟨L,hL⟩ := m.exists_extend
  exact ⟨L,fun u hu => DFunLike.congr_fun hL (⟨u,(Rank.weighted hu).mass⟩ : p)⟩

lemma orthogonal (hc : c.Lines) (hs : Separated c c.upper c.φplus (c.μ^2) b)
    {u : LineJet} (hu : LineDomain univ u) (ho : (∫ s, axis c c.φplus s*u.1 s) = 0) :
    b*lineMass univ u ≤ lineQ univ c.V u := by
  obtain ⟨A,h⟩ := upper_shift hc
  obtain ⟨v,hj,h1,h2⟩ := graph_repr h hu
  obtain ⟨ι,B,κ,w,hb,he,_⟩ := GrowingAxis.basis (NeumannGap.compact h.lower)
  suffices h0 : ∀ i, b+1 ≤ κ i ∨ ⟪B i,J A v⟫ = 0 by
    have hh := GrowingAxis.rayleigh B hb he v h0
    rw [h1,h2] at hh
    linarith only [hh]
  intro i
  refine or_iff_not_imp_left.mpr (fun hn => ?_)
  have hw := (he i).mode (by rw [hb]; exact B.orthonormal.1 _) (V:=scaled c c.upper) (d:=1)
    (fun t => by rw [h.square,Cells.V,scaled,mul_div_assoc])
  obtain ⟨_,r,hr⟩ := hs.2.2 hw.1 (by linarith only [not_le.mp hn])
  rw [← hb,inner_ae (rep_ae _) hj,hr]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,ho,mul_zero]

lemma two_tests (hc : c.Lines) :
    TrialWeak.TwoTests (LineDomain univ) (lineMass univ) (lineQ univ c.V) := by
  obtain ⟨u,v,t,ht⟩ := TrialWeak.line_tests hc.V_even.smooth.continuous
  refine ⟨lift u,lift v,t,fun x y hxy => ?_⟩
  have h : x • lift u + y • lift v = lift (x • u + y • v) := by
    ext s <;> simp only [lift,ev,od,NeumannGap.right,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,indicator] <;>
      split_ifs <;> ring
  rw [h]
  obtain ⟨hw,hm,hq⟩ := ht x y hxy
  have hp := lifted hw
  refine ⟨hp,?_,?_⟩
  · rw [mass_lift hw]; positivity
  rw [cost_lift hc.V_even.even ((Rank.weighted hp).pot hc) hw,mass_lift hw]
  linarith only [hq]

theorem level_lower (hc : c.Lines) (hs : Separated c c.upper c.φplus (c.μ^2) b) :
    b ≤ level (LineDomain univ) (lineMass univ) (lineQ univ c.V) 2 := by
  obtain ⟨L,hL⟩ := functional (axis_l2 hc hc.upper_mode.1)
  exact TrialWeak.second (two_tests hc) L
    (fun u hu ho => orthogonal hc hs hu ((hL u hu).symm.trans ho))

end Tangential.GrowingAxis

