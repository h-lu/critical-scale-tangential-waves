module
public import Proofs.Branch.Profile

/-! All nearby even solutions with nonzero displacement have a unique
signed parameter. -/
public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Set
open scoped Topology
variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ : ℝ}
  (hg : b.Branch g)
include hg

lemma Branch.nearby :
    ∀ᶠ p in 𝓝 ((1,0) : PairSpace c), p.2 ≠ 0 →
      b.act .reverse (b.linePoint+p.2) = b.linePoint+p.2 →
      b.equationMap p.1 (b.linePoint+p.2) = 0 →
      let t := b.phaseCoeff 1 p.2
      t ≠ 0 ∧ p.2 = t • g t ∧ p.1^2 = 1+t*b.tune (g t) := by
  have ht : Tendsto (fun p : PairSpace c => b.phaseCoeff 1 p.2) (𝓝 (1,0)) (𝓝 0) := by
    simpa [Function.comp_def] using (((b.phaseCoeff 1).continuous.comp continuous_snd :
      Continuous (fun p : PairSpace c => b.phaseCoeff 1 p.2)).tendsto (1,0))
  filter_upwards [b.dividing_unit,(ht.prodMk_nhds b.divided_limit).eventually hg.unique]
    with p hu hh hn he heq
  let t := b.phaseCoeff 1 p.2
  have hv : p.2 = t • b.divided p := b.divide_solution hu he heq
  have hne : t ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hv
    exact hn hv
  obtain ⟨hc,hr⟩ := b.divide_chart hne (by rw [← hv]) (by rw [← hv]; exact b.no_sine he)
    (by rw [← hv]; exact heq)
  have hx : g t = b.divided p := hh hc
  exact ⟨hne,by change p.2 = t • g t; rw [hx,hv.symm],by
    change p.1^2 = 1+t*b.tune (g t); rw [hx,hr]⟩

theorem Branch.nearby_family (h : b.Law g d γ) (hb : Parameter c d γ β) :
    ∀ᶠ p in 𝓝 ((c.kStar,0) : PairSpace c), p.2 ≠ 0 →
      EvenZ (b.angles (b.linePoint+p.2)) → AnglePDE c.upper (b.angles (b.linePoint+p.2)) p.1 →
      p.1 < c.kStar ∧
      (b.angles (b.linePoint+p.2) = b.family g β p.1 ∨
       b.angles (b.linePoint+p.2) = shift (b.family g β p.1) Real.pi) := by
  let a := fun p : PairSpace c => b.phaseCoeff 1 p.2 / c.normalizer
  let R := fun p : PairSpace c => (p.1/c.kStar,p.2)
  have h0 : R (c.kStar,0) = (1,0) := Prod.ext (div_self b.lines.kStar_pos.ne') rfl
  have ht : Tendsto R (𝓝 (c.kStar,0)) (𝓝 (1,0)) := h0 ▸
    (show Continuous R by unfold R; fun_prop).tendsto (c.kStar,0)
  have ha : Tendsto a (𝓝 (c.kStar,0)) (𝓝 0) := by
    simpa [a] using (show Continuous a by unfold a; fun_prop).tendsto (c.kStar,0)
  have hq := ha.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hq
  have hfst : Tendsto Prod.fst (𝓝 ((c.kStar,0) : PairSpace c)) (𝓝 c.kStar) := continuousAt_fst
  filter_upwards [ht.eventually hg.nearby,ha.eventually h.data,hq.eventually hb.unique,
    hfst.eventually (h.sign hb),ha.abs.eventually (by simpa using hg.profile_half)]
    with p hn hd hu hs hhalf hy he heq
  obtain ⟨hp,hs⟩ := hs
  have hh := hn hy ((b.angles_even _).mp he) ((b.angles_eqn hp _).mp heq)
  have hmul : c.normalizer*a p = b.phaseCoeff 1 p.2 :=
    mul_div_cancel₀ _ b.lines.normalizer_pos.ne'
  have hne : a p ≠ 0 := div_ne_zero hh.1 b.lines.normalizer_pos.ne'
  have he' : p.1^2 = c.a+(a p)^2*d ((a p)^2) := by
    have hr := (b.ratio_iff g (a p) p.1).mp (by rw [hmul]; exact hh.2.2)
    rw [hr,hd,sq,mul_assoc]
  have hv := hu p.1 he'
  have hw : b.angles (b.linePoint+p.2) = b.profile g (a p) := by
    rw [profile,signedPoint,wavePoint,hmul,← hh.2.1]
  refine ⟨hs.mp (hv.symm ▸ sq_pos_of_ne_zero hne),?_⟩
  rw [hw,family,hv,Real.sqrt_sq_eq_abs]
  rcases hne.lt_or_gt with hl|hl
  · right
    rw [← hhalf,abs_of_neg hl,neg_neg]
  exact Or.inl (by rw [abs_of_pos hl])

end Tangential.Galerkin.Frame
