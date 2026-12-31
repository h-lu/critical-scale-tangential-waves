module
public import Waves.Selection
public import Proofs.Expansion.Limit
public import Proofs.Blowup.Sharp

/-! All orders of local derivative control in the moving normal and tangential variables. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

def Bounded (F : ℕ → Field) := ∀ k, Higher Limited k F
def Points (F : ℕ → Field) (f : Field) :=
  ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))

variable {F G : ℕ → Field} {σ : ℕ → ℕ}

lemma plus (h : Limited F) (k : Limited G) : Limited (F+G) := by
  intro K hK
  obtain ⟨C,hC,hc⟩ := h K hK
  obtain ⟨B,hB,hb⟩ := k K hK
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [hc,hb] with n hn hm x hx
  exact (abs_add_le _ _).trans (add_le_add (hn x hx) (hm x hx))

lemma minus (h : Limited F) (k : Limited G) : Limited (F-G) := by
  intro K hK
  obtain ⟨C,hC,hc⟩ := h K hK
  obtain ⟨B,hB,hb⟩ := k K hK
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [hc,hb] with n hn hm x hx
  exact (abs_sub _ _).trans (add_le_add (hn x hx) (hm x hx))

lemma times (h : Limited F) (k : Limited G) : Limited (F*G) := by
  intro K hK
  obtain ⟨C,hC,hc⟩ := h K hK
  obtain ⟨B,hB,hb⟩ := k K hK
  refine ⟨C*B,mul_pos hC hB,?_⟩
  filter_upwards [hc,hb] with n hn hm x hx
  exact (abs_mul _ _).trans_le (mul_le_mul (hn x hx) (hm x hx) (abs_nonneg _) hC.le)

namespace Bounded

lemma smooth (h : Bounded F) : ∀ n, ContDiff ℝ ∞ (F n) := (h 0).1
lemma val (h : Bounded F) : Limited F := (h 0).2
lemma x (h : Bounded F) : Bounded (fun n => dx (F n)) := fun k => (h (k+1)).2.1
lemma y (h : Bounded F) : Bounded (fun n => dy (F n)) := fun k => (h (k+1)).2.2
lemma laplace (h : Bounded F) : Limited (fun n => lap (F n)) := plus h.x.x.val h.y.y.val

lemma add (h : Bounded F) (k : Bounded G) : Bounded (F+G) :=
  fun n => Higher.add plus (h n) (k n)
lemma sub (h : Bounded F) (k : Bounded G) : Bounded (F-G) :=
  fun n => Higher.sub minus (h n) (k n)
lemma mul (h : Bounded F) (k : Bounded G) : Bounded (F*G) :=
  fun n => Higher.mul plus times (h n) (k n)

lemma cut {m : ℕ} (h : Higher Limited m F) (hs : Tendsto σ atTop atTop) :
    Higher Limited m (F ∘ σ) := by
  induction m generalizing F with
  | zero => exact ⟨fun i => h.1 _,h.2.subseq hs⟩
  | succ m ih => exact ⟨ih h.1,ih h.2.1,ih h.2.2⟩

lemma subseq (h : Bounded F) (hs : Tendsto σ atTop atTop) : Bounded (F ∘ σ) :=
  fun _ => cut (h _) hs

lemma compact (h : Bounded F) : ∃ (σ : ℕ → ℕ) (f : Field),
    StrictMono σ ∧ Continuous f ∧ Points (F ∘ σ) f := by
  obtain ⟨σ,f,hσ,hf,hp⟩ := Blowup.extract (fun i => c2 (h.smooth i)) h.val h.laplace
  exact ⟨σ,f,hσ,hf,hp.point⟩

end Bounded

end Tangential.SmoothLimit

