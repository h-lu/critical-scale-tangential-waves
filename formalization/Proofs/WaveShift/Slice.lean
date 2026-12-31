module
public import Proofs.WaveLocal.Estimate

/-! Smooth dependence of finite translation jets on the phase. -/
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

def nextT (Y : ℝ → ℝ → E) (s : ℝ) := deriv (Y s)

structure Slice (n : ℕ) (Y : ℝ → ℝ → E) : Prop where
  order : ∀ s, ContDiff ℝ n (Y s)
  phase : ∀ i, i ≤ n → ContDiff ℝ ∞ (fun s => iteratedDeriv i (Y s) 0)

namespace Slice

lemma base (h : Slice n Y) : ContDiff ℝ ∞ (fun s => Y s 0) := by
  simpa only [iteratedDeriv_zero] using h.phase 0 (Nat.zero_le n)

lemma down (h : Slice (n+1) Y) : Slice n Y :=
  ⟨fun s => (h.order s).of_le (by simp),fun i hi => h.phase i (by omega)⟩

lemma next (h : Slice (n+1) Y) : Slice n (nextT Y) := by
  refine ⟨fun s => ?_,fun i hi => ?_⟩
  · have he := h.order s
    rw [Nat.cast_succ,contDiff_succ_iff_deriv] at he
    exact he.2.2
  simpa only [iteratedDeriv_succ',nextT] using h.phase (i+1) (by omega)

lemma start (hh : ∀ s, Continuous (Y s)) (hs : ContDiff ℝ ∞ (fun s => Y s 0)) :
    Slice 0 Y := by
  refine ⟨fun s => by simpa using hh s,fun i hi => ?_⟩
  simpa only [show i = 0 by omega,iteratedDeriv_zero] using hs

lemma step (hb : ContDiff ℝ ∞ (fun s => Y s 0)) (hd : Slice n B)
    (he : ∀ s t, HasDerivAt (Y s) (B s t) t) : Slice (n+1) Y := by
  have h (s) : deriv (Y s) = B s := funext fun t => (he s t).deriv
  refine ⟨fun s => ?_,fun i hi => ?_⟩
  · rw [Nat.cast_succ,contDiff_succ_iff_deriv,h]
    exact ⟨fun t => (he s t).differentiableAt,by simp,hd.order s⟩
  cases i with
  | zero => simpa only [iteratedDeriv_zero] using hb
  | succ i =>
    simp only [iteratedDeriv_succ',h]
    exact hd.phase i (by omega)

lemma diff (h : Slice (n+1) Y) (s t : ℝ) :
    HasDerivAt (Y s) (nextT Y s t) t :=
  ((h.order s).differentiable (by simp) t).hasDerivAt

lemma fixed {v : ℝ → E} (hv : ContDiff ℝ ∞ v) :
    Slice n (fun _ => v) :=
  ⟨fun _ => hv.of_le (by simp), fun _ _ => contDiff_const⟩

lemma congr (h : Slice n Y) (he : ∀ s t, Y s t = B s t) : Slice n B :=
  (show Y = B from funext fun s => funext (he s)) ▸ h

lemma add (h : Slice n Y) (k : Slice n B) :
    Slice n (fun s t => Y s t + B s t) := by
  induction n generalizing Y B with
  | zero =>
    exact start (fun s => (h.order s).continuous.add (k.order s).continuous)
      (h.base.add k.base)
  | succ n ih =>
    exact step (h.base.add k.base) (ih h.next k.next)
      (fun s t => (h.diff s t).add (k.diff s t))

lemma map (A : E →L[ℝ] G) (h : Slice n Y) :
    Slice n (fun s t => A (Y s t)) := by
  induction n generalizing Y with
  | zero =>
    exact start (fun s => A.continuous.comp (h.order s).continuous)
      (A.contDiff.comp h.base)
  | succ n ih =>
    exact step (A.contDiff.comp h.base) (ih h.next)
      (fun s t => A.hasFDerivAt.comp_hasDerivAt t (h.diff s t))

lemma neg (h : Slice n Y) : Slice n (fun s t => -Y s t) :=
  h.map (-ContinuousLinearMap.id ℝ E)

lemma sub (h : Slice n Y) (k : Slice n B) :
    Slice n (fun s t => Y s t - B s t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma pair (A : E →L[ℝ] G →L[ℝ] L) (h : Slice n Y) (k : Slice n Z) :
    Slice n (fun s t => A (Y s t) (Z s t)) := by
  induction n generalizing Y Z with
  | zero =>
    exact start (fun s => ((A.continuous.comp (h.order s).continuous).clm_apply
      (k.order s).continuous)) ((A.contDiff.comp h.base).clm_apply k.base)
  | succ n ih =>
    exact step ((A.contDiff.comp h.base).clm_apply k.base)
      ((ih h.next k.down).add (ih h.down k.next))
      fun s t => (A.hasFDerivAt.comp_hasDerivAt t (h.diff s t)).clm_apply (k.diff s t)

end Slice

end Tangential.WaveShift
