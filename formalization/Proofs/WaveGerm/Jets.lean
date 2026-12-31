module
public import Proofs.WaveGerm.Rate
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Finite and infinite orders of uniform phase differentiation. -/
@[expose] public noncomputable section
namespace Tangential.WaveGerm
open Set Filter Switching.Low
open scoped ContDiff Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type} {s t a b r C : ℝ} {f u : ι → ℝ → E} {v : ι → ℝ → F} {i j n : ℕ}


namespace Regime
variable {d : Regime ι} {q p : Bool}


def D (f : ι → ℝ → E) (z : ι) := deriv (f z)
def jet (f : ι → ℝ → E) (i : ℕ) (z : ι) := iteratedDeriv i (f z)

lemma jet_zero (f : ι → ℝ → E) : jet f 0 = f := funext fun _ => iteratedDeriv_zero
lemma jet_succ (f : ι → ℝ → E) (n : ℕ) : jet f (n+1) = jet (D f) n :=
  funext fun _ => iteratedDeriv_succ'

structure Grade (d : Regime ι) (q : Bool) (n : ℕ) (f : ι → ℝ → E) : Prop where
  reg : d.Smooth f
  bound : ∀ i, i ≤ n → d.Rate q (jet f i)

def Jets (d : Regime ι) (q : Bool) (f : ι → ℝ → E) := ∀ n, d.Grade q n f

lemma Grade.base (h : d.Grade q n f) : d.Rate q f := by simpa only [jet_zero] using h.bound 0 (by omega)

lemma Grade.down (h : d.Grade q (n+1) f) : d.Grade q n f :=
  ⟨h.reg,fun i hi => h.bound i (by omega)⟩

lemma Grade.next (h : d.Grade q (n+1) f) : d.Grade q n (D f) :=
  ⟨h.reg.mono fun z hz => (contDiff_infty_iff_deriv.mp hz).2,fun i hi => by
    rw [← jet_succ]; exact h.bound (i+1) (by omega)⟩

lemma Grade.start (hf : d.Smooth f) (hb : d.Rate q f) : d.Grade q 0 f := by
  refine ⟨hf,fun i hi => ?_⟩
  rwa [show i = 0 by omega,jet_zero]

lemma Grade.step (hf : d.Smooth f) (hb : d.Rate q f) (hd : d.Grade q n (D f)) :
    d.Grade q (n+1) f := by
  refine ⟨hf,fun i hi => ?_⟩
  cases i with
  | zero => rwa [jet_zero]
  | succ i => rw [jet_succ]; exact hd.bound i (by omega)

lemma Grade.congr (hf : d.Grade q n f) (he : d.Near f u) : d.Grade q n u := by
  refine ⟨(hf.reg.and he).mono fun z hz => (funext hz.2 : f z = u z) ▸ hz.1,
    fun i hi => (hf.bound i hi).congr ?_⟩
  exact he.mono fun z hz t => by rw [jet,jet,show f z = u z from funext hz]

lemma Grade.add (hf : d.Grade q n f) (hu : d.Grade q n u) :
    d.Grade q n (fun z t => f z t + u z t) := by
  have hs : d.Smooth (fun z t => f z t + u z t) :=
    (hf.reg.and hu.reg).mono fun z hz => ContDiff.add hz.1 hz.2
  have hb := hf.base.add hu.base
  induction n generalizing f u with
  | zero => exact start hs hb
  | succ n ih =>
    refine step hs hb ((ih hf.next hu.next
      ((hf.next.reg.and hu.next.reg).mono fun z hz => ContDiff.add hz.1 hz.2)
      (hf.next.base.add hu.next.base)).congr ?_)
    filter_upwards [hf.reg,hu.reg] with z hz hw t
    exact (((hz.differentiable (by simp) t).hasDerivAt.add
      (hw.differentiable (by simp) t).hasDerivAt).deriv).symm

lemma Grade.pair (L : E →L[ℝ] F →L[ℝ] G) (hf : d.Grade q n f) (hv : d.Grade p n v) :
    d.Grade (q || p) n (fun z t => L (f z t) (v z t)) := by
  induction n generalizing f v with
  | zero =>
    exact start ((hf.reg.and hv.reg).mono fun z hz =>
      (L.contDiff.comp hz.1).clm_apply hz.2) (hf.base.pair L hv.base)
  | succ n ih =>
    refine step ((hf.reg.and hv.reg).mono fun z hz =>
      (L.contDiff.comp hz.1).clm_apply hz.2) (hf.base.pair L hv.base)
      (((ih hf.next hv.down).add (ih hf.down hv.next)).congr ?_)
    filter_upwards [hf.reg,hv.reg] with z hz hw t
    exact (((L.hasFDerivAt.comp_hasDerivAt t (hz.differentiable (by simp) t).hasDerivAt).clm_apply
      (hw.differentiable (by simp) t).hasDerivAt).deriv).symm

lemma Jets.reg (hf : d.Jets q f) : d.Smooth f := (hf 0).reg
lemma Jets.base (hf : d.Jets q f) : d.Rate q f := (hf 0).base
lemma Jets.bound (hf : d.Jets q f) (i : ℕ) : d.Rate q (jet f i) := (hf i).bound i le_rfl
lemma Jets.next (hf : d.Jets q f) : d.Jets q (D f) := fun i => (hf (i+1)).next
lemma Jets.congr (hf : d.Jets q f) (he : d.Near f u) : d.Jets q u :=
  fun n => (hf n).congr he
lemma Jets.add (hf : d.Jets q f) (hu : d.Jets q u) :
    d.Jets q (fun z t => f z t + u z t) := fun n => (hf n).add (hu n)
lemma Jets.pair (L : E →L[ℝ] F →L[ℝ] G) (hf : d.Jets q f) (hv : d.Jets p v) :
    d.Jets (q || p) (fun z t => L (f z t) (v z t)) :=
  fun n => (hf n).pair L (hv n)

end Regime

end Tangential.WaveGerm
