module
public import Proofs.WaveGerm.Jets

/-! Operator products and fixed maps on polynomial and rapidly decreasing inputs. -/
@[expose] public noncomputable section
namespace Tangential.WaveGerm
open Set Filter Switching.Low
open scoped ContDiff Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type} {s t a b r C : ℝ} {f u : ι → ℝ → E} {v : ι → ℝ → F} {i j n : ℕ}


namespace Regime
variable {d : Regime ι} {q p : Bool}


variable {A : ι → ℝ → (E →L[ℝ] F)} {B : ι → ℝ → (F →L[ℝ] G)}

lemma Grade.eval (hA : d.Grade q n A) (hf : d.Grade p n f) :
    d.Grade (q || p) n (fun z t => A z t (f z t)) :=
  hA.pair (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hf

lemma Jets.eval (hA : d.Jets q A) (hf : d.Jets p f) :
    d.Jets (q || p) (fun z t => A z t (f z t)) :=
  fun n => (hA n).eval (hf n)

lemma Grade.comp (hB : d.Grade q n B) (hA : d.Grade p n A) :
    d.Grade (q || p) n (fun z t => (B z t).comp (A z t)) :=
  hB.pair (ContinuousLinearMap.compL ℝ E F G) hA

lemma Jets.comp (hB : d.Jets q B) (hA : d.Jets p A) :
    d.Jets (q || p) (fun z t => (B z t).comp (A z t)) :=
  fun n => (hB n).comp (hA n)

lemma const_jet (d : Regime ι) {v : ι → E} (hv : d.Rate q (fun z _ => v z)) :
    d.Jets q (fun z _ => v z) := by
  intro n
  refine ⟨Eventually.of_forall fun _ => contDiff_const,fun i _ => ?_⟩
  cases i with
  | zero => rwa [jet_zero]
  | succ i =>
    have he (x : E) : iteratedDeriv (i+1) (fun _ : ℝ => x) = fun _ => 0 := by
      induction i with
      | zero => rw [iteratedDeriv_one]; ext; simp
      | succ i ih => rw [iteratedDeriv_succ,ih (by omega)]; ext; simp
    have hb (r : ℝ) : d.Bound (jet (fun z _ => v z) (i+1)) r := by
      refine ⟨1,one_pos,d.pos.mono fun z hz t => ?_⟩
      rw [jet,he,norm_zero,one_mul]
      exact (Real.rpow_pos_of_pos hz r).le
    cases q
    · exact Rate.poly_iff.mpr ⟨0,hb 0⟩
    exact Rate.tiny_iff.mpr hb

lemma constant (d : Regime ι) (x : E) : d.Jets false (fun _ _ => x) := by
  apply const_jet d (v:=fun _ => x)
  exact Rate.poly_iff.mpr ⟨0,‖x‖+1,by positivity,Eventually.of_forall fun _ _ => by simp⟩

lemma Grade.map (L : E →L[ℝ] F) (hf : d.Grade q n f) :
    d.Grade q n (fun z t => L (f z t)) := by
  simpa only [Bool.false_or] using ((d.constant L) n).eval hf

lemma Jets.map (L : E →L[ℝ] F) (hf : d.Jets q f) :
    d.Jets q (fun z t => L (f z t)) := fun n => (hf n).map L

lemma Grade.neg (hf : d.Grade q n f) : d.Grade q n (fun z t => -f z t) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

lemma Jets.neg (hf : d.Jets q f) : d.Jets q (fun z t => -f z t) := fun n => (hf n).neg

lemma Jets.sub (hf : d.Jets q f) (hu : d.Jets q u) :
    d.Jets q (fun z t => f z t - u z t) := by
  simpa only [sub_eq_add_neg] using hf.add hu.neg

lemma Jets.poly (hf : d.Jets q f) : d.Jets false f :=
  fun _ => ⟨hf.reg,fun i _ => Rate.poly_iff.mpr (hf.bound i).exists⟩

lemma Jets.vanish (hf : d.Jets true f) : d.Vanish f :=
  (Rate.tiny_iff.mp hf.base 1).vanish

end Regime

end Tangential.WaveGerm
