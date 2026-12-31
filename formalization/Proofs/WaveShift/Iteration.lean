module
public import Proofs.WaveShift.Family

/-! Iteration of horizontal regularity for the localized nonlinear family. -/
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

lemma mass (hc : Cut O η) (hd : Cut O ζ) (hp : Padded η ζ)
    (hw : Form n (d.localField h hd)) : Mass n (d.localLoad h hc) := by
  cases n with
  | zero => exact Mass.start (d.load_smooth h hc)
  | succ n =>
    obtain ⟨A,hA,eA⟩ := clip_coeff h.opened hc (d.flat_law h 0).linear
    obtain ⟨B,hB,eB⟩ := clip_coeff h.opened hc (d.flat_law h 0).quadratic
    let w := d.localField h hd
    let q := term d.geo h hc (fun t => F₀ t ∘ c.φ)
    have he : d.localLoad h hc = (fun t => q t + Wall.mult A (j (w t)) +
        Wall.mult B (Wall.mult (Flat.read (w t)) (j (w t)))) := by
      funext t
      have hu : ⇑(j (w t)) =ᵐ[μ Flat.D] ζ*(d.flatJet c t).1 := (d.rep h hd t).val
      have hq : ⇑(q t) =ᵐ[μ Flat.D] η * (F₀ t ∘ c.φ) := term_ae d.geo h hc (d.pull_smooth c) t
      apply Lp.ext
      refine (d.load_rep h hc t).trans (EventuallyEq.trans ?_ ((Lp.coeFn_add ..).trans
        (((Lp.coeFn_add ..).trans (hq.add (Wall.mult_rep A hu))).add
          (Wall.mult_rep B (Wall.mult_rep _ hu)))).symm)
      have hh := cut_congr h.opened hc (d.flat_law h t).eq
      have hr : (Flat.read (w t) : Field) =ᵐ[μ Flat.D] ζ*(d.flatJet c t).1 :=
        (hw.high t).read.symm.trans hu
      apply hh.trans
      filter_upwards [ae_restrict_mem opened.measurableSet,hr] with p hm hr'
      simp only [Pi.add_apply,Pi.mul_apply,poly] at hr' ⊢
      rw [eA hm,eB hm,hr']
      by_cases hz : p ∈ tsupport η
      · simp only [Pi.mul_apply,(hp p hz).self_of_nhds]
        ring
      simp only [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hz]
      ring
    rw [he]
    exact (((term_mass d.geo h hc (d.pull_smooth c) (n+1)).add
      (hw.mass.mult hA)).add (hw.square.mult hB))

lemma high (hc : Cut O η) (n : ℕ) : Form n (d.localField h hc) := by
  induction n generalizing η with
  | zero => exact Form.start (d.field_smooth h hc)
  | succ n ih =>
    obtain ⟨ζ,hd,hp⟩ := hc.pad h.opened
    have hw := ih hd
    have he := d.mass h hc hd hp hw
    obtain ⟨hu,hx,hy⟩ := WaveShift.loads hc c.moving hw he
    exact gain (d.problem h hc hd hp) c.moving hu hx hy

lemma high_load (hc : Cut O η) (n : ℕ) : Mass n (d.localLoad h hc) := by
  obtain ⟨ζ,hd,hp⟩ := hc.pad h.opened
  exact d.mass h hc hd hp (d.high h hd n)

end Family

end Tangential.WaveShift
