module
public import Proofs.Rank.Integral

/-! Induction through the mesh, with a free dual variable for the moment. -/
public noncomputable section
namespace Tangential.Rank
open MeasureTheory Set

variable {c : Cells} {v d g : Line} {i : Input} {s : Geom} {q : Matrix} {n : ℕ}

lemma run_node (hr : run i n s q = true) : nodeOK s = true := by
  cases n <;> rw [run] at hr <;> simp only [Bool.and_eq_true] at hr <;> tauto

lemma value_le (ha : -14000000 ≤ pot i s) (hb : pot i s ≤ 14000000) :
    |value i s| ≤ 14 := by
  have h1 : (-14000000:ℝ) ≤ pot i s := by exact_mod_cast ha
  have h2 : (pot i s:ℝ) ≤ 14000000 := by exact_mod_cast hb
  unfold value; rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 600000 in
lemma Admissible.iterate (h : Admissible v d (cost c.V g i.param)) (hc : c.Lines)
    (hg : ∀ x, g x ≤ i.amp * gaussian i.rate x)
    (hr : run i n s q = true) (hs : Grid i s) (hn : s.j+n=N) (hq : Valid q) :
    ∃ w : ℝ, ∀ t : ℝ,
      6500*(2*t*((∫ x in Ioi (pos s.j), pair v x)-w)-cap (pos s.j)*t^2) ≤
      (∫ x in Ioi (pos s.j), energy v d (cost c.V g i.param) x)+bill q (v (pos s.j)) w := by
  induction n generalizing s q with
  | zero =>
    rw [run] at hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨⟨_,hh⟩,hm⟩,hx⟩ := hr
    have hj : pos s.j = 6 := by
      rw [Nat.add_zero] at hn
      norm_num [hn,pos,N]
    have hv : 0 ≤ value i s := by unfold value; positivity
    have hp : ∀ x, 6 ≤ x → 3/200 ≤ cost c.V g i.param x := by
      intro x ha
      exact le_trans (le_add_of_nonneg_left hv) (hs.cost_le hc hg (hj.trans_le ha))
    rw [hj]
    refine ⟨0,fun t => ?_⟩
    rw [sub_zero,bill,mul_zero]
    have he := hs.tail hh
    rw [hj] at he
    exact (h.end_bound hp he t).trans (le_add_of_nonneg_right
      (div_nonneg (hq.finish hx _) (by norm_num)))
  | succ n ih =>
    rw [run] at hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨hj,ha⟩,hb⟩,hp⟩,hr⟩ := hr
    have ht : Valid (transfer i s q) := hq.of_shift hp
    obtain ⟨w,hw⟩ := ih hr hs.next (by change s.j+1+n=N; omega) ht
    have hk := hs.next.approx (run_node hr)
    have hh : pos s.j ≤ pos s.next.j := by rw [pos_next]; linarith
    refine ⟨w+coeff s.e s.next.e (v (pos s.j)) (v (pos s.next.j)), fun t => ?_⟩
    rw [split_right h.int hh,split_right h.prod hh]
    have h1 := hw t
    have h2 := bill_step hq hp (v (pos s.j)) (v (pos s.next.j)) w
    rw [pos_next] at hk h1 h2 ⊢
    have h3 := h.chunk (value_le ha hb) (fun x => hs.cost_le hc hg (x := x)) (hs.approx hj) hk t
    linarith only [h1,h2,h3]

lemma bill_init (i : Input) (x w : ℝ) : bill (initial i) x w =
    (i.param+κCone)^2/(812/1000)*w^2 := by
  unfold bill form initial Input.param κCone
  norm_num [P,H]
  ring

lemma project_loss {z w r : ℝ} (hg : z ∈ Icc (1/20:ℝ) (3/2)) :
    (z+κCone)^2/(812/1000)*w^2 ≤
      (z+κCone)^2/B*r^2 + 6500*(r-w)^2 := by
  have hz : (z+κCone)^2/(812/1000) ≤ 16 := by
    unfold κCone; nlinarith [hg.1,hg.2]
  have h1 : w^2 ≤ 812/810*r^2+406*(r-w)^2 := by nlinarith [sq_nonneg (406*r-405*w)]
  have hp : 0 ≤ (z+κCone)^2/(812/1000) := by positivity
  have h2 : (z+κCone)^2/(81/100) ≤ (z+κCone)^2/B :=
    div_le_div_of_nonneg_left (sq_nonneg _) B_pos B_le
  linarith only [mul_le_mul_of_nonneg_left h1 hp,mul_le_mul_of_nonneg_right hz (sq_nonneg (r-w)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg r),sq_nonneg (r-w)]

lemma Admissible.half (h : Admissible v d (cost c.V g i.param)) (hc : c.Lines)
    (hg : ∀ x, g x ≤ i.amp * gaussian i.rate x)
    (hi : i.param ∈ Icc (1/20:ℝ) (3/2)) (hr : check i = true) :
    0 ≤ (∫ x in Ioi 0, energy v d (cost c.V g i.param) x) +
      (i.param+κCone)^2/B*(∫ x in Ioi 0, pair v x)^2 := by
  obtain ⟨w,hw⟩ := h.iterate hc hg hr (start_grid i) (Nat.zero_add _) (init_valid i)
  let r := ∫ x in Ioi 0, pair v x
  have he := hw (r-w)
  rw [show pos (start i).j = 0 by simp [start,pos],bill_init] at he
  have hl := project_loss (r := r) (w := w) hi
  have hh := mul_le_mul_of_nonneg_right cap_zero (sq_nonneg (r-w))
  unfold r at *
  linarith only [he,hl,hh]

end Tangential.Rank
