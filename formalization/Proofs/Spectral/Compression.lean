module
public import Proofs.Spectral.Kinetic

/-! Projection errors under products of two unnormalized modes. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Certificate Finset

def Compressed (h : ℕ) (t : Table) (U : Field) :=
  ∀ i < h*13, ∀ j < h*13,
    |(scale:ℝ)*Rect.B U index i j - comp t i j| ≤ 8

lemma project_add (U : Field) (a b : Rect.Idx) (hu : Continuous U) :
    Rect.M (U*Rect.e a) (Rect.e b) = 1/4 *
    (Rect.M U (Rect.e (diff a.1 b.1,diff a.2 b.2)) +
     Rect.M U (Rect.e (a.1+b.1,diff a.2 b.2)) +
     Rect.M U (Rect.e (diff a.1 b.1,a.2+b.2)) +
     Rect.M U (Rect.e (a.1+b.1,a.2+b.2))) := by
  have he : Rect.M (U*Rect.e a) (Rect.e b) = Rect.M (Rect.e a*Rect.e b) U := by
    rw [Rect.M,Rect.M,mul_comm U,mul_right_comm]
  rw [he,Rect.e_mul,Rect.M_smul,Rect.M_add (((Rect.cont _).add (Rect.cont _)).add
    (Rect.cont _)) (Rect.cont _) hu,Rect.M_add ((Rect.cont _).add
    (Rect.cont _)) (Rect.cont _) hu,Rect.M_add (Rect.cont _) (Rect.cont _) hu]
  simp_rw [Rect.M_sym (Rect.e _) U]
  rfl

lemma sum4 {a b c d x y z w : ℝ} (ha : |a-x| ≤ 2) (hb : |b-y| ≤ 2)
    (hc : |c-z| ≤ 2) (hd : |d-w| ≤ 2) : |(a+b+c+d)-(x+y+z+w)| ≤ 8 := by
  rw [abs_le]
  rw [abs_le] at ha hb hc hd
  constructor <;> linarith

theorem Accurate.compress {q : Query} {U : Field} {h : ℕ} {t : Table}
    (ha : Accurate q U) (hu : Continuous U) (ht : testQuery q t (2*h) = true) :
    Compressed h t U := by
  simp only [testQuery,testRow,every_spec,decide_eq_true_eq] at ht
  have hh (i : ℕ) (hi : i ≤ 24) (j : ℕ) (hj : j < 2*h) :
      |(quant:ℝ)*Rect.M U (Rect.e (i,j)) - decode (fetch t j) i| ≤ 2 := by
    rw [← ht j hj i (by omega)]
    exact ha i hi j
  intro i hi j hj
  rw [Rect.B,project_add _ _ _ hu,scale,Int.cast_mul,Int.cast_ofNat,
    show ∀ x : ℝ, 4*(quant:ℝ)*(1/4*x) = quant*x by intro; ring]
  simp only [comp,index,Int.cast_add,mul_add]
  apply sum4 <;> apply hh <;> first | omega | (unfold diff; omega)

lemma Compressed.product {U : Field} {h : ℕ} {t : Table} (ha : Compressed h t U)
    {i j l : ℕ} (hi : i < h*13) (hj : j < h*13) (hl : l < h*13) :
    |Rect.weights index l*((scale:ℝ)^2*(Rect.B U index l i*Rect.B U index l j) -
      (comp t l i:ℝ)*comp t l j)| ≤ 7*10^19 := by
  let x := (scale:ℝ)*Rect.B U index l i
  let y := (scale:ℝ)*Rect.B U index l j
  let b := (comp t l i:ℝ)
  let c := (comp t l j:ℝ)
  have hb : |b| ≤ 10^18 := by dsimp [b]; exact_mod_cast comp_bound t l i
  have hc : |c| ≤ 10^18 := by dsimp [c]; exact_mod_cast comp_bound t l j
  have hx : |x-b| ≤ 8 := ha _ hl _ hi
  have hy : |y-c| ≤ 8 := ha _ hl _ hj
  have hs : |x| ≤ 8+10^18 := by
    simpa only [sub_add_cancel] using (abs_add_le (x-b) b).trans (add_le_add hx hb)
  rw [show (scale:ℝ)^2*(Rect.B U index l i*Rect.B U index l j) -
      (comp t l i:ℝ)*comp t l j = x*(y-c)+(x-b)*c by dsimp only [x,y,b,c]; ring,abs_mul]
  refine (mul_le_mul (weight_abs _) (abs_add_le ..) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul x (y-c),abs_mul (x-b) c]
  have h₁ := mul_le_mul hs hy (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hx hc (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂]

end Tangential.Spectral
