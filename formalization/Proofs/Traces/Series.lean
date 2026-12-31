module
public import Proofs.Traces.Modes

/-! The polynomial family is a classical even trigonometric
polynomial before truncation. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Finset Real

def chunk (m j : ℕ) (l : Table) (f : ℕ → ℕ → ℤ) : Field :=
  fun p => re (rows m f j l) (π*p.1) p.2

lemma chunk_cons (m j w : ℕ) (l : Table) (f : ℕ → ℕ → ℤ) :
    chunk m j (w::l) f = block m j w f + chunk m (j+1) l f :=
  funext fun p => re_rows m f j w l (π*p.1) p.2

lemma chunk_modes (m j : ℕ) (l : Table) :
    Modes (chunk m j l unit) (chunk m j l normal) (chunk m j l angle) := by
  induction l generalizing j with
  | nil => exact Modes.zero
  | cons w l ih =>
    rw [chunk_cons,chunk_cons,chunk_cons]
    exact (block_modes ..).add (ih _)

lemma chunk_even (m j : ℕ) (l : Table) (f : ℕ → ℕ → ℤ) : Data.Even (chunk m j l f) := by
  induction l generalizing j with
  | nil => intro _ _; rfl
  | cons w l ih =>
    intro x y
    rw [chunk_cons,Pi.add_apply,Pi.add_apply,ih]
    simp only [block,mul_neg,line_even]

lemma chunk_edge {m : ℕ} {l : Table} {f : ℕ → ℕ → ℤ}
    (h : ∀ w ∈ l, edge (f 0) 0 m w = 0)
    (ha : ∀ j, f j = f 0) (j : ℕ) (y : ℝ) :
    chunk m j l f (1,y) = 0 := by
  induction l generalizing j with
  | nil => rfl
  | cons w l ih =>
    rw [chunk_cons,Pi.add_apply,ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))]
    simp only [block,mul_one,ha j,line_edge,h w (List.mem_cons_self ..),Int.cast_zero,
      mul_zero,zero_mul,add_zero]

def predict (m n : ℕ) (u : Tables) (f : ℕ → ℕ → ℤ) (t : ℝ) : Field :=
  fun x => poly n (fun i => eval m (u[i]?.getD []) f x) t / D

lemma predict_modes (m n : ℕ) (u : Tables) (t : ℝ) : Modes
    (predict m n u unit t) (predict m n u normal t) (predict m n u angle t) := by
  have h := Modes.polyModes (fun i : ℕ => chunk_modes m 0 (u[i]?.getD [])) t n
  unfold predict
  simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul,chunk,eval] using h.smul ((D:ℝ)⁻¹)

lemma predict_edge {m : ℕ} {u : Tables} (hu : TraceZero m u) (n : ℕ) (t y : ℝ)
    {f : ℕ → ℕ → ℤ} (hf : f = unit ∨ f = normal) (x : ℝ) (hx : |x| = 1) :
    predict m n u f t (x,y) = 0 := by
  have h (l : Table) (hl : l ∈ u) : eval m l f (x,y) = 0 := by
    have he : eval m l f (1,y) = 0 := by
      rcases hf with rfl|rfl
      · exact chunk_edge (fun w hw => (hu l hl w hw).1) (fun _ => rfl) 0 y
      · exact chunk_edge (fun w hw => (hu l hl w hw).2) (fun _ => rfl) 0 y
    have hev : Data.Even (eval m l f) := chunk_even m 0 l f
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with rfl | rfl
    · exact he
    exact (hev 1 y).trans he
  rw [predict,poly,sum_eq_zero,zero_div]
  intro i _
  cases hi : u[i]? with
  | none => simp [eval,rows,re]
  | some l => simp [h l (List.mem_of_getElem? hi)]

lemma predict_vanish {m : ℕ} {u : Tables} (h : TraceZero m u) (n : ℕ) (t : ℝ) :
    Vanishes (fun p => |p.1|) 1 (predict m n u unit t) := by
  have k := predict_modes m n u t
  refine vanish_X k.smooth (fun p => predict_edge h n t p.2 (.inl rfl) p.1) k.axis ?_
  intro p hp
  rw [k.xx,Pi.smul_apply,predict_edge h n t p.2 (.inr rfl) p.1 hp,smul_zero]

end Tangential.Certificate
