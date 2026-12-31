module
public import Proofs.TubeLimit.Window

/-! Two solutions on the same moving chart, with uniform local estimates on their scaled difference. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry
open Wall.Layer

variable {g : Geometry} {h a : Steps} {y B C : ℝ} {A : ℝ → Field} {u : Solutions}

structure Sampled (g : Geometry) (A : ℝ → Field) (h a : Steps) (u : Solutions)
    (y B C : ℝ) extends Center g h a y where
  Cpos : 0 < C
  Bpos : 0 < B
  one : ∀ n, h n ≤ 1
  upper : ∀ n, g.Solution (h n) (A (h n))
  size : ∀ n, g.Size (A (h n)-g.m) (C*h n)
  layer : ∀ n, g.BoundedLayer A B (h n) (u n)

namespace Sampled
variable (s : Sampled g A h a u y B C)

include s in
lemma difference (n : ℕ) : g.Size (u n-g.m) ((C+B)*h n) := by
  intro x hx
  have hp := (s.layer n).2 x hx
  rw [deficit,abs_div,abs_of_pos (s.pos n),div_le_iff₀ (s.pos n),abs_sub_comm] at hp
  have he : (u n-g.m) x = (A (h n)-g.m) x + (u n x-A (h n) x) := by
    simp only [Pi.sub_apply]; ring
  rw [he,add_mul]
  exact (abs_add_le ..).trans (add_le_add (s.size n x hx) hp)

def top (n : ℕ) : Sample g C :=
  ⟨h n,A (h n),s.one n,s.upper n,s.size n⟩

def bottom (n : ℕ) : Sample g (C+B) :=
  ⟨h n,u n,s.one n,(s.layer n).1,s.difference n⟩

def diff (b : Patch g) : ℕ → Field := fun n => b.U (s.top n) - b.U (s.bottom n)

lemma diff_value (b : Patch g) {n : ℕ} {x : Pt} (hx : site g h a n x ∈ tubeSet g) :
    s.diff b n (path g h a n x) = deficit A (h n) (u n) (site g h a n x) := by
  have he : h n • path g h a n x ∈ b.O := by rw [s.original]; exact b.band hx
  rw [diff,Pi.sub_apply,b.u_eq (s.top n) _ he,b.u_eq (s.bottom n) _ he]
  simp only [top,bottom,s.original,deficit]
  ring

lemma bounded (b : Patch g) : Bounded (SmoothLimit.pull (path g h a) (s.diff b)) := by
  have hj {F G : ℕ → Field} (hf : Over (path g h a) F) (hg : Over (path g h a) G) :
      Over (path g h a) (F-G) := SmoothLimit.minus hf hg
  intro k
  apply s.moving.compose
  induction k with
  | zero =>
    refine ⟨fun n => (b.us (s.top n)).sub (b.us (s.bottom n)),fun K hk =>
      ⟨B,s.Bpos,?_⟩⟩
    filter_upwards [s.inside hk] with n hn x hx
    have ht := hn x hx
    change |s.diff b n (path g h a n x)| ≤ B
    rw [s.diff_value b ht]
    exact (s.layer n).2 _ ht.1
  | succ k ih =>
    have hh := s.derivatives b s.Cpos s.top (fun _ => rfl) k
    have ht := s.derivatives b (add_pos s.Cpos s.Bpos) s.bottom (fun _ => rfl) k
    refine ⟨ih,?_,?_⟩
    · simp only [diff,dx_sub ((b.us _).differentiable (by simp)) ((b.us _).differentiable (by simp))]
      exact Higher.sub hj hh.1 ht.1
    simp only [diff,dy_sub ((b.us _).differentiable (by simp)) ((b.us _).differentiable (by simp))]
    exact Higher.sub hj hh.2 ht.2

end Sampled

end Tangential.TubeLimit

