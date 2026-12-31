module
public import Proofs.Nodal.Kernel

/-! Equality in the rank-one stabilized quadratic form. A null direction
orthogonal to the mass constraint annihilates every test. -/
public noncomputable section
namespace Tangential
open MeasureTheory Filter Galerkin Data
open scoped Topology
variable {T a : ℝ} {f g W U : Field} {v u : Jet} {c : Cells} {t : Option ℝ}

lemma cellQ_linear (hu : Matched U) (hv : CellForm t v) (hw : CellForm t u) (a : ℝ) :
    cellQ t U (a • v + u) =
      a^2 * cellQ t U v + 2*a * energy t U v u + cellQ t U u := by
  rw [← energy_self,energy_add hu (hv.smul _) hw (hv.smul _ |>.add hw),energy_comm _ _ (a • v),
    energy_comm _ _ u,energy_add hu (hv.smul _) hw (hv.smul _),
    energy_add hu (hv.smul _) hw hw,energy_smul,energy_comm _ _ v,
    energy_smul,energy_comm _ _ u,energy_smul,energy_self,energy_self]
  ring

lemma affine_slope_zero {m r : ℝ} (h : ∀ a : ℝ, 0 ≤ a*m + r) : m = 0 := by
  by_contra hn
  have hh := h ((-r-1)/m)
  rw [div_mul_cancel₀ _ hn] at hh
  linarith

lemma Variational.equality (h : Variational c.upper T W) (hc : c.Lines)
    (hv : CellForm (some T) v) (hf : Continuous v.1)
    (hz : cellQ (some T) (c.U W) v = 0) (ho : pair (some T) v.1 (W*W) = 0) :
    CellKernel (some T) (c.U W) v.1 := by
  have hu := (hc.matched_iff _).mpr (.inr h.cell)
  apply hc.weak_kernel h.cell h.allowed.2 hv hf
  intro u hu'
  have hh : 2*cubic T W*energy (some T) (c.U W) v u = 0 := by
    apply affine_slope_zero (r := cubic T W * cellQ (some T) (c.U W) u +
      pair (some T) u.1 (W*W)^2)
    intro a
    have he := h.second _ ((hv.smul a).add hu')
    change 0 ≤ cubic T W * cellQ (some T) (c.U W) (a • v + u) +
      pair (some T) (a • v.1 + u.1) (W*W) ^ 2 at he
    rw [cellQ_linear hu hv hu',hz,pair_add (hv.l2.const_smul _) hu'.l2 (h.norms hc).2,
      pair_smul,ho] at he
    linarith only [he]
  exact (mul_eq_zero.mp hh).resolve_left (mul_pos zero_lt_two h.pos).ne'

lemma Cells.Lines.kernel_zero (hc : c.Lines) (hr : c.RankBounds) (hw : PositiveCell c.upper W)
    (hv : CellKernel t (c.U W) f) (he : ∀ᶠ z in 𝓝 a, ∀ s, f (s,z) = 0) : f = 0 := by
  obtain ⟨ν,hν,hd⟩ := hc.two_data hr
  have hu := hc.normalized hw
  have hD := (hc.kernel_field hw hv).enlarge hν.le
  have hz : c.DifferenceField (c.normalized W) (c.normalized W) ν 0 := by
    simpa only [sub_self] using hD.sub hD
  let r := Real.sqrt c.v₀
  have hp : 0 < r := Real.sqrt_pos.mpr hc.v₀_pos
  have h1 (s : ℝ) : (fun z => c.normalized f (s,z)) =ᶠ[𝓝 (a*r)] (fun _ => (0:ℝ)) := by
    have ht : Tendsto (fun z => z/r) (𝓝 (a*r)) (𝓝 a) := by
      simpa only [id_eq,mul_div_cancel_right₀ _ hp.ne'] using
        (continuous_id.div_const r).tendsto (a*r)
    filter_upwards [ht.eventually he] with z h
    exact (congrArg (· / c.v₀) (h (s/r))).trans (zero_div _)
  have hh : c.normalized f = 0 := by
    apply (hd _ _ hu hu (a*r)).1 _ _ hD hz
    have hm (s : ℝ) : c.normalized f (s,a*r) = 0 := (h1 s).eq_of_nhds
    have hk (s : ℝ) : dy (c.normalized f) (s,a*r) = 0 :=
      (h1 s).deriv_eq.trans (deriv_const _ _)
    simp [sectionData,hm,hk]
  rw [← hc.unscale_normalized f,hh]
  ext x
  simp [unscale,dilate]

end Tangential

