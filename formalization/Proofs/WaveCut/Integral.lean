module
public import Proofs.WaveCut.Local

/-! Integrability, exact shifted forms and strict negativity for the full variational domains. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


lemma cylinder_integral (S : CylForm.System c T M V) (hf : CellForm (some T) (jet f)) (l : ℝ) :
    IntegrableOn (ccost M V l f) (slab T) ∧
    (∫ x in slab T, ccost M V l f x) =
      CylForm.form T M V (jet f) - l * CylForm.mass T M (jet f) := by
  have hq : ccost M V l f =
      fun x => S.density (jet f) (jet f) x - (S.offset+l)*(M x*(jet f).1 x^2) := by
    funext x
    have hp := (S.pos x).ne'
    simp only [ccost,cost,CylForm.System.density,CylForm.System.Z,jet]
    field_simp
    ring
  have hi : IntegrableOn (S.density (jet f) (jet f)) (slab T) := S.integrable hf hf
  have he : IntegrableOn (fun x => (S.offset+l)*(M x*(jet f).1 x^2)) (slab T) :=
    (S.mass_int hf.l2).const_mul _
  rw [hq]
  refine ⟨hi.sub he,?_⟩
  rw [integral_sub hi he,integral_const_mul]
  change S.B (jet f) (jet f) - (S.offset+l)*CylForm.mass T M (jet f) = _
  rw [S.self hf]
  ring

lemma domain_integral (b : Wall.System g h u) (hf : HOne g.Ω (jet f)) (l : ℝ) :
    IntegrableOn (pcost h (g.potential h u) l f) g.Ω ∧
    (∫ x in g.Ω, pcost h (g.potential h u) l f x) =
      g.Q h u (jet f) - l * g.mass (jet f) := by
  obtain ⟨y,hy⟩ := Wall.encode hf
  have hv : IntegrableOn (fun p => g.potential h u p * f p ^ 2) g.Ω := by
    have hw := ((Lp.memLp _).ae_eq (b.coeff hy.val)).integrable_mul hf.2.1
    simpa only [jet,Pi.mul_apply,sq,mul_assoc] using! hw
  have hi : IntegrableOn (fun x => h^2*(dx f x^2 + dy f x^2) + g.potential h u x*f x^2) g.Ω :=
    (((hf.2.2.1.integrable_sq).add hf.2.2.2.integrable_sq).const_mul _).add hv
  have he : IntegrableOn (fun x => l*f x^2) g.Ω := hf.2.1.integrable_sq.const_mul _
  have hp : pcost h (g.potential h u) l f = fun x =>
      h^2*(dx f x^2 + dy f x^2) + g.potential h u x*f x^2 - l*f x^2 := by
    funext x; rw [pcost,sub_mul,add_sub_assoc]
  rw [hp]
  refine ⟨hi.sub he,?_⟩
  rw [integral_sub hi he,integral_const_mul]
  rfl

lemma cylinder_below (S : CylForm.System c T M V) (hf : CellForm (some T) (jet f)) :
    Below (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V) l (jet f) ↔
      (∫ x in slab T, ccost M V l f x) < 0 := by
  rw [(cylinder_integral S hf l).2,sub_neg]
  refine ⟨fun hb => hb.2.2,fun hb => ⟨hf,?_,hb⟩⟩
  have hx := S.nonneg (jet f)
  rw [S.self hf] at hx
  have hh : 0 ≤ CylForm.mass T M (jet f) := by rw [← S.J_mass hf]; exact sq_nonneg _
  exact hh.lt_of_ne (fun he => by rw [← he,mul_zero] at hx hb; linarith)

lemma domain_below (b : Wall.System g h u) (hf : HOne g.Ω (jet f)) :
    g.BelowLevel h u l (jet f) ↔ (∫ x in g.Ω, pcost h (g.potential h u) l f x) < 0 := by
  rw [(domain_integral b hf l).2,sub_neg]
  refine ⟨fun hb => hb.2.2,fun hb => ⟨hf,?_,hb⟩⟩
  obtain ⟨y,hy⟩ := Wall.encode hf
  obtain ⟨a,ha,ha'⟩ := b.coercive
  have hx : 0 ≤ b.B y y := (mul_nonneg (mul_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)).trans (ha' y)
  rw [b.diagonal hy] at hx
  have hh : 0 ≤ g.mass (jet f) := integral_nonneg fun _ => sq_nonneg _
  exact hh.lt_of_ne (fun he => by rw [← he,mul_zero] at hx hb; linarith)

end Tangential.WaveCut
