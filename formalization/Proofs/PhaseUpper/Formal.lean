module
public import Proofs.PhaseUpper.Speed

/-! One choice of all the coefficient sequences, using the prescribed leading speed on its full domain. -/
@[expose] public noncomputable section
namespace Tangential.PhaseUpper
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhasePath PhaseScale PhaseLaw PhaseStep
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A : ℝ → Field} {f : ℕ → Field} {u : Field} {n i j : ℕ}

lemma rate_rep (h : ActionData c F P) (hg : g.Admissible) :
    Rep g c (PhaseScale.rate g c) (g.Kpath c) := by
  refine ⟨fun _ hp => (rate_eq hp).symm,fun q hq hp₀ => ?_,speed_period hg c⟩
  let z := (q.1,q.2.1)
  let A := fun p : KPoint => (p.1,p.2.1)
  have ha : ContDiffAt ℝ ∞ A q := by unfold A; fun_prop
  have hz : 0 < slope g z := hp₀.1
  have hp : ContDiffAt ℝ ∞ (fun p : KPoint => power g (A p)) q :=
    (power_smooth hg hz).comp q (f:=A) ha
  have hd : ContDiffAt ℝ ∞ (fun p : KPoint => p.2.2 / power g (A p)) q :=
    (contDiffAt_snd.comp q contDiffAt_snd).div
      hp (fourThirds_pos hz).ne'
  have hj : q.2.2 / power g z ∈ Ico 0 c.jMax := by
    refine ⟨div_nonneg hq (fourThirds_pos hz).le,?_⟩
    have hh := hp₀.2
    simp only [atZero,PhaseDisk.act_eq hq] at hh
    exact hh
  have hk := h.k_analytic _ hj
  exact ((scale_smooth hg hz).comp q ha).mul (hk.contDiffAt.comp q hd)

structure Formal (g : Geometry) (c : Cells) (A : ℝ → Field) where
  b : Frame c c.LStar
  T : ℝ → Field
  δ : ℝ
  k : ℕ → Point → ℝ
  K : ℕ → Speed
  u : ℕ → Data
  v : ℕ → Data
  trace : Trace g c A T δ
  expansion : Expansion b g (metric g) (state g c (Wall.Expansion.term T)) k u v
  rep : ∀ i, Rep g c (k i) (K i)
  start : K 0 = g.Kpath c

lemma formal (h : ActionData c F P) (hg : g.Admissible) (ha : g.Upper c A) :
    Nonempty (Formal g c A) := by
  obtain ⟨b⟩ := frame h.lines h.lines.LStar_pos
  obtain ⟨T,δ,ht⟩ := trace_exists hg h.lines ha
  obtain ⟨k,u,v,he⟩ := ht.expand b h hg
  choose K hr using fun i => represent hg (he.higher i).speed
  refine ⟨⟨b,T,δ,k,fun n => Nat.casesOn n (g.Kpath c) K,u,v,ht,he,?_,rfl⟩⟩
  rintro (_|i)
  · rw [he.speed]
    exact rate_rep h hg
  exact hr i

end Tangential.PhaseUpper
