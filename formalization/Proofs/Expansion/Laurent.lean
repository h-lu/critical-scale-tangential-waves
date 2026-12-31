module
public import Proofs.Expansion.Restrict

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

open Rates
variable {δ : ℝ} {F G : Data} {n k : ℕ}

def liftBy (k : ℕ) (F : Data) : Data := fun h => (h^k) • F h
def Laurent (δ : ℝ) (F : Data) : Prop := ∃ k, Series δ (liftBy k F)
def inverse : Data := fun h _ => h⁻¹

@[simp] lemma lift_zero (F : Data) : liftBy 0 F = F := by
  funext h
  simp [liftBy]

lemma lift_add (n k : ℕ) (F : Data) : liftBy (n+k) F = liftBy n (liftBy k F) := by
  funext h
  simp [liftBy,pow_add,mul_smul]

lemma Series.lift (h : Series δ F) (k : ℕ) : Series δ (liftBy k F) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [add_comm,lift_add]
    intro n
    rw [show pack (liftBy 1 (liftBy k F)) = Jet.scale * pack (liftBy k F) by
      funext t y z; simp [pack,liftBy,Jet.scale]]
    exact (expands_scale _).mul (ih n)

lemma Series.laurent (h : Series δ F) : Laurent δ F := ⟨0,by simpa⟩

lemma Laurent.congr (h : Laurent δ F) (he : ∀ᶠ t in 𝓝[>] 0, F t = G t) : Laurent δ G := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.congr (he.mono fun t ht => by simp only [liftBy,ht])⟩

lemma Laurent.add (h : Laurent δ F) (k : Laurent δ G) : Laurent δ (F+G) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  refine ⟨m+n,?_⟩
  have hi := (hm.lift n).add (hn.lift m)
  rw [← lift_add,← lift_add,add_comm n m] at hi
  exact hi.congr (Eventually.of_forall fun t => by simp [liftBy,smul_add])

lemma Laurent.mul (h : Laurent δ F) (k : Laurent δ G) : Laurent δ (F*G) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  refine ⟨m+n,(hm.mul hn).congr (Eventually.of_forall fun t => ?_)⟩
  funext p
  simp only [liftBy,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,pow_add]
  ring

lemma inverse_laurent (δ : ℝ) : Laurent δ inverse := by
  have h1 : Nice (1:Sheet) := ⟨fun _ => contDiff_const,1,one_pos,0,by simp [Major]⟩
  refine ⟨1,fun _ => (Expands.constant h1).congr ?_⟩
  filter_upwards [small_one] with h hh y z _
  simp [pack,liftBy,inverse,fixed,hh.1.ne']

lemma higher_congr (h : Higher (Laurent δ) n F) (hg : ∀ t, ContDiff ℝ ∞ (G t))
    (he : ∀ᶠ t in 𝓝[>] 0, F t = G t) : Higher (Laurent δ) n G := by
  induction n generalizing F G with
  | zero => exact ⟨hg,h.2.congr he⟩
  | succ n ih =>
    exact ⟨ih h.1 hg he,ih h.2.1 (fun t => dx_smooth (hg t)) (he.mono fun _ ht => congrArg dx ht),
      ih h.2.2 (fun t => dy_smooth (hg t)) (he.mono fun _ ht => congrArg dy ht)⟩

lemma higher_mul (h : Higher (Laurent δ) n F) (k : Higher (Laurent δ) n G) :
    Higher (Laurent δ) n (F*G) := Higher.mul Laurent.add Laurent.mul h k

end Tangential.Wall.Expansion
