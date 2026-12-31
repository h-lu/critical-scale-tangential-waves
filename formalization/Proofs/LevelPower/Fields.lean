module
public import Proofs.LevelPower.Ordinary

/-! A common initial field and both smooth sequences in the original domain. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

open TubeMoment

def Controlled (g : Geometry) (h : ℝ) (u : Field) (k d : ℝ) (f : Field) :=
  g.Q h u (jet f) + k * sqMass g.Ω f ≤ d

structure Fields (g : Geometry) (h : ℝ) (u R : Field) (k a d : ℝ)
    (N : ℕ) (X Y : Solutions) (P : ℕ → Line) : Prop where
  start : Y 0 = X 0
  unit : sqMass g.Ω (X 0) = 1
  smoothX : ∀ j, ContDiffOn ℝ ∞ (X j) g.closed
  smoothY : ∀ j, ContDiffOn ℝ ∞ (Y j) g.closed
  profile : ∀ j, Scalar g.ell (P j)
  scalar : ∀ j, Y (j+1) = lift g h R (P j)
  full : ∀ j p, p ∈ g.Ω →
    TubeLap.op h (TubeWeak.pot g h u (-k)) (X j) p = (k+a) * X (j+1) p
  pure : ∀ j z, -(h^2)*deriv (deriv (P j)) z + h*deriv (P j) z*drift g h R z +
    P j z*potential g h (TubeWeak.pot g h u (-k)) R z =
      d * g.projected h (weight g h R) (Y j) z
  forward : ∀ j, Controlled g h u k (k+a) (X j)
  backward : ∀ j ≤ N, Controlled g h u k d (Y (j+1))

lemma controlled (S : Wall.System g h u) (hx : Rep x (jet f)) (he : shifted S k x x ≤ d) :
    Controlled g h u k d f := by
  rw [diagonal S k hx] at he
  exact he

theorem fields {b : Setup g h R} {X Y : ℕ → graph g.Ω} (e : Chain b S k a d N X Y) :
    ∃ F G P, Fields g h u R k a d N F G P := by
  choose F hF hs using e.smooth
  choose P hp hP using e.lift
  let G : Solutions := fun n => Nat.casesOn n (F 0) (fun j => lift g h R (P j))
  have hg (j) : Rep (Y j) (jet (G j)) := by
    cases j with
    | zero => rw [e.start]; exact hF _
    | succ i => exact hP i
  have ht (j) : ContDiffOn ℝ ∞ (G j) g.closed := by
    cases j with
    | zero => exact hs _
    | succ i => exact (((hp i).test (TubeLap.base b)).physical b).1.contDiffOn
  refine ⟨F,G,P,rfl,?_,hs,ht,hp,fun _ => rfl,
    fun j => strong S (hF j) (hF (j+1)) (hs j) (hs (j+1)) (e.full j),
    fun j => ordinary b (hP j) (hg j) ((ht j).mono subset_closure) (hp j) (e.pure j),
    fun j => controlled S (hF j) (e.forward j).2,
    fun j hj => controlled S (hg (j+1)) (e.backward j hj).2⟩
  simpa only [jet,e.unit,one_pow] using (hF 0).mass.symm

lemma failure (b : Family g h u R) (hb : Floor g h u k) (hk : 0 < k) (hd : 0 < d)
    (ha : 0 < k+a) (hm : 1 ≤ m) (hl : g.eigenvalue h u m ≤ a)
    (ht : ¬ Trials g h u R (d-k) m) (N : ℕ) :
    ∃ F G P, Fields g h u R k a d N F G P := by
  cases m with
  | zero => exact (Nat.not_succ_le_zero 0 hm).elim
  | succ m =>
    rw [b.r.level m] at hl
    have he (i : Fin (m+1)) : b.r.l i.val ≤ a :=
      (b.r.mono (Nat.le_of_lt_succ i.isLt)).trans hl
    obtain ⟨_,_,hc⟩ := chain b.r b.tube hb hk hd ha he ht N
    exact fields hc

end Tangential.LevelPower
