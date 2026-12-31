module
public import Proofs.ModePeak.Normalized

/-! Selection of a peak of uniformly bounded normal coordinate for every mark and every admissible scale. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

variable {T : Line} {m t : ℝ}

theorem select (hg : g.Admissible) (hc : 0 < c) (hC : 0 < C) (ha : 0 < a)
    (hK : 0 < K) (hL : 0 < L) :
    ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {R V η w f}, ClassicalMode g h R V η w f →
      0 < g.reflectedMass η w → Walls g h V c C → Source g h V f a K →
      ∀ {T}, Scale T L → ∀ m, ∃ p : Pt, Peak g h f a T m p ∧ |p.2| ≤ B := by
  obtain ⟨d,N,hd,hN,hb⟩ := coefficients hg
  have he := hg.length
  have hr := hg.tubular.1
  have ho := exterior hg hc C (show 0 < g.r₀/4 by positivity)
    (show 0 < L*g.ell+a*g.r₀+1 by positivity)
  refine ⟨radius c C d N (exp (L+a)) (K*exp (L*2+a)),by unfold radius; positivity,?_⟩
  filter_upwards [step hg,Wall.Jet.small_one,ho] with h b hh hu R V η w f v hm hv hs T u m
  obtain ⟨p,t⟩ := top hg b.pos v.smooth a u m
  have he := t.collar hg b.pos ha hL u (hu v hv) v.smooth (v.nonzero hm)
  have e : Peak g h f a T m p := ⟨t,he.1,he.2⟩
  exact ⟨p,e,e.bound b hc ha hL hK hd hN (hb h hh) u hs hv v.smooth⟩

variable {A : ℝ → Field} {cell : Cells} {l : Steps} {U W F : Solutions}

lemma sections_subseq (hr : g.Sections cell A l U F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    g.Sections cell A (l ∘ φ) (U ∘ φ) (F ∘ φ) := by
  refine ⟨hφ.tendsto_atTop.eventually hr.1,fun i j => ?_,fun ψ hψ =>
    hr.2.2 (φ ∘ ψ) (hφ.comp hψ)⟩
  obtain ⟨a,C,ha,hC,he⟩ := hr.2.1 i j
  exact ⟨a,C,ha,hC,hφ.tendsto_atTop.eventually he⟩

lemma bundle_eventually (hg : g.Admissible) (hl : Tendsto l atTop (𝓝[>] 0))
    (hr : g.Sections cell A l U F) (hC : 0 < C)
    (hv : ∀ᶠ n in atTop, Walls g (l n) (W n) c C) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ᶠ n in atTop, Bundle g (l n) (F n) (W n) a K := by
  obtain ⟨N,ht⟩ := eventually_atTop.1 (((hl.eventually (small_step hg)).and hr.1).and hv)
  let φ : ℕ → ℕ := fun n => n+N
  have hm : StrictMono φ := fun _ _ h => Nat.add_lt_add_right h N
  have hs (n : ℕ) := ht (φ n) (Nat.le_add_left N n)
  have hb (n : ℕ) : Setup g (l (φ n)) (F (φ n)) :=
    ⟨⟨hg,(hs n).1.1.pos⟩,(hs n).1.2⟩
  obtain ⟨a,K,ha,hK,he⟩ := bundle (W:=W ∘ φ) hg (fun n => (hs n).1.1) hb
    (sections_subseq hr hm) (fun n => (hs n).2) hC
  obtain ⟨M,hb'⟩ := eventually_atTop.1 he
  refine ⟨a,K,ha,hK,eventually_atTop.2 ⟨M+N,fun n hn => ?_⟩⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show N ≤ n by omega)
  exact hb' k (by omega)

end Tangential.ModePeak
