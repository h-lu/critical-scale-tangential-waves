module
public import Proofs.Iteration.Contract

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration.Pair
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h : ℝ} (b : Pair g h)


lemma weak_fixed {w : b.Box} (hw : solve b.one b.d (b.load w) = w.val) :
    ∃ (v : graph g.Ω) (f : H g.Ω), Poisson v f ∧
      ⇑(J g.Ω v) =ᵐ[μ g.Ω] extend w.val ∧
      ⇑f =ᵐ[μ g.Ω] poly (source₀ g h) (source₁ g h) (source₂ h) (J g.Ω v) := by
  let r := b.d.includeMass (b.load w)
  let v := lift g.Ω b.one r
  have he : ⇑(J g.Ω v) =ᵐ[μ g.Ω] extend w.val := by
    rw [← hw]; exact solve_ae b.one b.d (b.load w)
  refine ⟨v,r - b.A • J g.Ω v,lift_poisson b.one r,he,?_⟩
  apply (Lp.coeFn_sub ..).trans
  have hh : ⇑r =ᵐ[μ g.Ω] extend (b.load w) := b.d.ae_include _
  filter_upwards [he,hh,Lp.coeFn_smul b.A (J g.Ω v),ae_restrict_mem b.d.opened.measurableSet]
    with x hv hx hs hp
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,poly,source₀,source₁,
    source₂,hs,hv,hx,extend_apply _ (subset_closure hp),smul_eq_mul]
  simp only [load,ContinuousMap.coe_mk,response]
  ring

theorem answer : ∃ u, g.Solution h u ∧ ∀ x ∈ g.closed, b.l x ≤ u x ∧ u x ≤ b.v x := by
  obtain ⟨w,hw⟩ := b.fixed
  obtain ⟨v,f,he,hv,hf⟩ := b.weak_fixed hw
  obtain ⟨u,hu,hs,hn,hp⟩ := b.d.regular he (smooth₀ b.geo) (smooth₁ b.geo)
    (t:=source₂ h) contDiffOn_const hf
  refine ⟨u,⟨b.pos,classical_of_smooth hs,hn,fun p hm =>
    (source_iff b.pos p).mp (hp p hm)⟩,fun x hx => ?_⟩
  have hh : EqOn u (extend w.val) g.closed := eq_on_closure b.d.opened hs.continuousOn
    (extend_cont w.val) (hu.val.symm.trans hv)
  rw [hh hx,extend_apply _ hx]
  exact b.bounds w ⟨x,hx⟩

end Tangential.Wall.Iteration.Pair
