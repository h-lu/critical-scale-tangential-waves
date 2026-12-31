module
public import Proofs.Chart.Residual
public import Proofs.Chart.Frequency

/-! Identification of the polynomial error, with the potential
and normal kinetic coefficient still in their rational forms. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Real Finset Galerkin Tangential.Small

def z (s : Bool) (t : ℝ) := if s then 0 else t
def d (s : Bool) : ℝ := if s then 2 else 1

lemma fac (s : Bool) : (factor s:ℝ) = -10*d s := by cases s <;> norm_num [d,factor]

lemma cp (s : Bool) : cut (fun j => (coupling s j:ℝ)) 2 := by
  intro j hj
  simp [coupling,not_lt.mpr hj]

lemma cp_eq (s : Bool) (t : ℝ) :
    poly 2 (fun j => (coupling s j:ℝ)) (r t) = -10*z s t := by
  cases s <;> norm_num [poly,sum_range_succ,coupling,r,z]
  ring

namespace Data
def residual (v : Data) (s : Bool) (t : ℝ) : Field := fun p =>
  (Q:ℝ)/D*v.W s normal t p + v.freq t*v.W s angle t p +
    (2*Upper.val p.1 - d s*v.W false unit t p)*v.W s unit t p -
      z s t*(v.W true unit t p)^2

variable {v : Data} (h : v.Valid)

lemma Valid.lcut (h : v.Valid) : cut (fun i => (v.L i:ℝ)) 7 := by
  intro i hi
  simp [L,List.getElem?_eq_none (h.length.le.trans hi)]

set_option maxHeartbeats 650000 in
lemma Valid.expand (h : v.Valid) (s : Bool) (t : ℝ) (x : Pt) :
    series 14 (fun i => v.part s i x) t = v.residual s t x := by
  let F := grid.coeff (v.u s) unit x
  let A := grid.coeff (v.u s) normal x
  let B := grid.coeff (v.u s) angle x
  let E := grid.coeff (v.u false) unit x
  let O := grid.coeff (v.u true) unit x
  let C := fun j => (coupling s j:ℝ)
  let L := fun i => (v.L i:ℝ)
  have hf : cut F 7 := grid.coeff_cut (h.checked s).dim.le _ _
  have ha : cut A 7 := grid.coeff_cut (h.checked s).dim.le _ _
  have hb : cut B 7 := grid.coeff_cut (h.checked s).dim.le _ _
  have he : cut E 7 := grid.coeff_cut (h.checked false).dim.le _ _
  have ho : cut O 7 := grid.coeff_cut (h.checked true).dim.le _ _
  have hl : cut L 7 := h.lcut
  have hc : cut C 2 := cp s
  have ht : poly 2 C (r t) = -10*z s t := cp_eq s t
  have hr : series 14 (fun i => v.part s i x) t =
      poly 14 (fun i => (10*(Q*A i + con L B i + Grid.flat x*F i) +
        (factor s:ℝ)*con E F i + con C (con O O) i) +
          x.1^2*(10*((9*D:ℝ)*F i))) (r t) / (10*(D:ℝ)^2) := by
    simp only [series,part,smul_eq_mul,← mul_div_assoc,← sum_div]
    rfl
  rw [hr,poly_add,poly_add,poly_add,poly_const,poly_add,poly_add,poly_const,poly_const,
    poly_const,poly_const,poly_const,poly_const,
    poly_more ha (by decide : 7 ≤ 14),poly_more hf (by decide : 7 ≤ 14),
    poly_mul hl hb (by decide : 7+7 ≤ 14+1),poly_mul he hf (by decide : 7+7 ≤ 14+1),
    poly_mul hc (ho.con ho (by decide : 7+7 ≤ 13+1)) (by decide : 2+13 ≤ 14+1),
    poly_mul ho ho (by decide : 7+7 ≤ 13+1),ht,fac]
  change _ = (Q:ℝ)/D*(poly 7 A (r t)/D) + poly 7 L (r t)/D*(poly 7 B (r t)/D) +
    (2*Upper.val x.1 - d s*(poly 7 E (r t)/D))*(poly 7 F (r t)/D) -
    z s t*(poly 7 O (r t)/D)^2
  rw [show Grid.flat x = 2*D*Upper.val x.1 - 9*D*x.1^2 by
    linarith only [Grid.flat_eq x],D_cast]
  ring

lemma Valid.rep (h : v.Valid) (s : Bool) (t : ℝ) :
    Rep (h.approx s t) (physical 1 (v.residual s t)) := by
  rw [← show (fun x => series 14 (fun i => v.part s i x) t) = v.residual s t
    from funext (h.expand s t)]
  exact rep_series (a:=h.coeff s) (F:=v.part s) (fun i => placed _) t

end Data

lemma valid : chart.Valid := ⟨verified,length_lam⟩

end Tangential.Certificate.Chart
