module
public import Proofs.WaveLocal.Factor

/-! Continuous localization of the Neumann resolvent and its tangential derivative. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η)
include hs h hc

def pull (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η) : H S →L[ℝ] M :=
  (mass_map hs h hc).choose

lemma pull_ae {e : H S} (he : ⇑e =ᵐ[μ S] u) :
    ⇑(pull hs h hc e) =ᵐ[μ Flat.D] η*(u ∘ c.φ) :=
  ((mass_map hs h hc).choose_spec _).trans (cut_congr h.opened hc (h.ae hs he))

lemma local_map : ∃ R : graph S →L[ℝ] V,
    ∀ e, j (R e) = pull hs h hc (J S e) := by
  choose w hw using (fun e : graph S =>
    encode ((h.agree hs).chop hc (c.lift_form hs (Wall.represents e).form)))
  have he (e : graph S) : j (w e) = pull hs h hc (J S e) :=
    Lp.ext ((hw e).val.trans (pull_ae hs h hc (Wall.represents e).val).symm)
  obtain ⟨R,hr⟩ := upgrade ((pull hs h hc).comp (J S)) j (J_injective opened) w he
  exact ⟨R,fun e => by rw [hr,he]⟩

def localize (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η) : graph S →L[ℝ] V :=
  (local_map hs h hc).choose

lemma local_mass (e : graph S) :
    j (localize hs h hc e) = pull hs h hc (J S e) :=
  (local_map hs h hc).choose_spec e

lemma local_rep {b : Jet} {e : graph S} (he : Rep e b) :
    Rep (localize hs h hc e) (chop η (c.lift b)) := by
  obtain ⟨w,hw⟩ := encode ((h.agree hs).chop hc (c.lift_form hs he.form))
  have hi : localize hs h hc e = w := by
    apply J_injective opened
    rw [local_mass]
    exact Lp.ext ((pull_ae hs h hc he.val).trans hw.val.symm)
  rwa [hi]

lemma local_high (e : H S) :
    High 1 (localize hs h hc (Wall.inverse S e)) := by
  have hr := Wall.represents (Wall.inverse S e)
  have hw := (poisson_iff hr EventuallyEq.rfl).mp (inverse_poisson e)
  exact (h.data hs hr.form (Lp.memLp _) hw).once hc (local_rep hs h hc hr)

lemma derivative_map : ∃ R : H S →L[ℝ] V,
    ∀ e, R e = diff (localize hs h hc (Wall.inverse S e)) :=
  upgrade (x.comp ((localize hs h hc).comp (Wall.inverse S))) j (J_injective opened)
    _ (fun e => (local_high hs h hc e).j_diff)

def horizontal (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η) : H S →L[ℝ] V :=
  (derivative_map hs h hc).choose

lemma horiz_mass (e : H S) :
    j (horizontal hs h hc e) = x (localize hs h hc (Wall.inverse S e)) := by
  rw [horizontal,(derivative_map hs h hc).choose_spec]
  exact (local_high hs h hc e).j_diff

end Tangential.WaveLocal
