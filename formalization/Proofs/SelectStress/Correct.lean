module
public import Proofs.SelectStress.Integrate

/-! Local stress with a constant dilation coefficient, and its exact source in arclength. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

def stressAt (h β : ℝ) (M V u : Field) :=
  M * density M V u + (h*β) • moment M u

def boundary (h β : ℝ) (M V u : Field) :=
  flux M u + (h*β) • current M V u

def source (h β : ℝ) (M V u : Field) : Field := fun x =>
  dx M x / h * density M V u x + M x * (dx V x / h) * u x^2 +
  dx u x * (force M V u x / h) +
  β * (5 * M x * density M V u x + 4 * M x * momentum M u x^2 -
    M x * (2 * V x + x.2 * dy V x) * u x^2 -
    x.2 * dy M x * density M V u x - dilate u x * force M V u x)

lemma reg_all (hm : ContDiff ℝ ∞ M) (hv : ContDiff ℝ ∞ V) (hu : Slab R u)
    (hp : ∀ x, M x ≠ 0) :
    Slab R (M * density M V u) ∧ Slab R (moment M u) ∧
    Slab R (flux M u) ∧ Slab R (current M V u) := by
  have hx := hu.time.smooth
  have hy := hu.space.smooth
  have hs := hu.smooth
  have hk : ContDiff ℝ ∞ (momentum M u) := hx.div hm hp
  have hd : ContDiff ℝ ∞ (dilate u) :=
    (contDiff_const.mul hs).add (contDiff_snd.mul hy)
  have ht : ContDiff ℝ ∞ (pot V u) :=
    (((hy.pow 2).div_const 2).add (hv.mul (hs.pow 2))).sub ((hs.pow 3).div_const 3)
  have ha : ContDiff ℝ ∞ (density M V u) :=
    ht.sub ((hk.pow 2).div_const 2)
  have he (x : Pt) (hx : R < |x.2|) :
      ∀ᶠ y in 𝓝 x, u y = 0 ∧ dx u y = 0 ∧ dy u y = 0 :=
    (hu.off _ hx).and ((hu.time.off _ hx).and (hu.space.off _ hx))
  refine ⟨⟨hm.mul ha,?_⟩,⟨hk.mul hd,?_⟩,⟨hx.mul (hm.mul hy),?_⟩,⟨?_,?_⟩⟩
  · intro x hx
    filter_upwards [he x hx] with y hy
    simp [density,pot,momentum,hy.1,hy.2.1,hy.2.2]
  · intro x hx
    filter_upwards [he x hx] with y hy
    simp [moment,momentum,hy.2.1]
  · intro x hx
    filter_upwards [he x hx] with y hy
    simp [flux,hy.2.1]
  · exact (((hm.mul hy).mul hd).neg).add (contDiff_snd.mul (hm.mul
      (ht.add ((hk.pow 2).div_const 2))))
  intro x hx
  filter_upwards [he x hx] with y hy
  simp [current,pot,momentum,hy.1,hy.2.1,hy.2.2]

lemma source_eq (hm : ContDiff ℝ ∞ M) (hv : ContDiff ℝ ∞ V) (hu : Slab R u)
    (hp : ∀ x, M x ≠ 0) (hh : 0 < h) (β : ℝ) :
    source h β M V u =
      h⁻¹ • (dx (stressAt h β M V u) - dy (boundary h β M V u)) := by
  obtain ⟨hq,hr,hf,hg⟩ := reg_all hm hv hu hp
  have hd := fun {v} (w : Slab R v) => w.smooth.differentiable (by simp)
  rw [stressAt,boundary,dx_add (hd hq) (hd (hr.smul _)),dy_add (hd hf) (hd (hg.smul _)),
    dx_smul,dy_smul]
  funext x
  simp only [source,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,balance hm hv hu.smooth hp,
    dilation hm hv hu.smooth hp,Pi.mul_apply]
  field_simp
  ring

lemma source_rule (hm : ContDiff ℝ ∞ M) (hv : ContDiff ℝ ∞ V) (hu : Slab R u)
    (hp : ∀ x, M x ≠ 0) (hh : 0 < h) (β y : ℝ) :
    Slab R (stressAt h β M V u) ∧ Slab R (source h β M V u) ∧
    HasDerivAt (fun z => sumLine (stressAt h β M V u) (z/h))
      (sumLine (source h β M V u) (y/h)) y := by
  obtain ⟨hq,hr,hf,hg⟩ := reg_all hm hv hu hp
  have ht : Slab R (stressAt h β M V u) := hq.add (hr.smul _)
  have hb : Slab R (boundary h β M V u) := hf.add (hg.smul _)
  rw [source_eq hm hv hu hp hh]
  refine ⟨ht,(ht.time.sub hb.space).smul _,?_⟩
  rw [sum_smul,ht.time.sum_sub hb.space,hb.cancel,sub_zero,mul_comm]
  simpa only [one_div] using! (ht.derivative (y/h)).comp y ((hasDerivAt_id' y).div_const h)

end Tangential.SelectStress
