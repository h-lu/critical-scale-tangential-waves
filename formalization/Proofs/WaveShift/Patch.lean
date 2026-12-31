module
public import Proofs.WaveShift.Flux

/-! A common neighborhood and a phase-dependent first-order system up to the wall. -/
@[expose] public noncomputable section
namespace Tangential.WaveShift
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable {E G L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y B : ℝ → ℝ → E} {Z : ℝ → ℝ → G} {m : ℕ}
    {w r : ℝ → V} {q b l : ℝ → M} {U : ℝ → SupField}

open WaveLocal WaveOps WaveResidual
variable {g : Geometry} {F₀ u₀ : ℝ → Field} {s₁ s₂ : Field}

namespace Family
variable (d : Family g F₀ u₀ s₁ s₂) (h : Patch g.Ω c O)
include d h

lemma patch (hz : z ∈ O) :
    ∃ P : Set Pt, ∃ hP : IsOpen P, z ∈ P ∧ P ⊆ O ∧
      ∃ U Q : ℝ → SupField, (∀ n, Uniform n U) ∧ (∀ n, Uniform n Q) ∧
      (∀ t, EqOn (u₀ t ∘ c.φ) (U t) (rim P)) ∧
      ∀ t, FirstOrder P hP c.a (U t) (Q t)
        (shiftedPoly (F₀ t ∘ c.φ) (s₁ ∘ c.φ) (s₂ ∘ c.φ)) := by
  obtain ⟨η,hη,h₁⟩ := cut_at (h.opened.mem_nhds hz)
  obtain ⟨P,he,hP,hm⟩ := mem_nhds_iff.mp (h₁.and
    (show ∀ᶠ z in 𝓝 z, z ∈ O from h.opened.mem_nhds hz))
  have hs : P ⊆ O := fun _ hz => (he hz).2
  have ho : ∀ z ∈ P, ∀ᶠ q in 𝓝 z, η q = 1 := fun _ hz =>
    (hP.eventually_mem hz).mono fun _ hh => (he hh).1
  obtain ⟨ζ,hζ,hp⟩ := hη.pad h.opened
  let w := d.localField h hη
  let v := d.localField h hζ
  let q := fun t => ordinary c.a hη (v t) (d.localLoad h hη t)
  let b := fun t => gx c.a hη (v t)
  let l := fun t => gy c.a hη (v t)
  have hw : ∀ n, Form n w := d.high h hη
  have hu (n) := WaveShift.loads hη c.moving (d.high h hζ n) (d.high_load h hη n)
  have hq : ∀ n, Mass n q := fun n => (hu n).1
  have hb : ∀ n, Mass n b := fun n => Slice.down (hu n).2.1
  have hl : ∀ n, Mass n l := fun n => Slice.down (hu n).2.2
  refine ⟨P,hP,hm,hs,fun t => Flat.read (w t),fun t => flux c.a (w t) (q t) (b t) (l t),
    fun n => (hw (n+1)).uniform,flux_uniform c.moving hw hq hb hl,?_,?_⟩
  · intro t
    have h₀ := h.smaller hP hs
    apply eq_on_rim hP ((d.cont t).comp c.φ.continuous.continuousOn h₀.rim_map)
      (Flat.read (w t)).continuous.continuousOn
    apply (h₀.ae d.geo.isOpen (d.value t)).symm.trans
    filter_upwards [on_side P ((d.rep h hη t).val.symm.trans ((hw 1).high t).read),
      ae_restrict_mem (side_open hP).measurableSet] with p hh hd
    exact (chop_on (d.flatJet c t) (ho p hd.2)).1.symm.trans hh
  intro t
  have hr : Rich (w t) := fun i => (hw i).high t
  have core := law_core (a:=c.a) hP hs (d.flat_law h t) hη ho (d.rep h hζ t) hp
    (d.rep h hη t) hr (d.load_rep h hη t)
  exact first_order (d.problem h hη hζ hp t) hP c.moving c.coeff.contDiffOn hr
    (fun i => (hq i).reg t) (fun i => (hb i).reg t) (fun i => (hl i).reg t) core

end Family

end Tangential.WaveShift
