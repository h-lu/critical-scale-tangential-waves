module
public import Proofs.CylTest.Vanish

/-! Testing the localized remainder with the exact adjoint pair. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}

variable (w : Section d B R)


def length := g.ell / w.h
def wt := roll (length w) w.t pulse
def col := E d w.h w.ρ w.I w.δ
def flux := CylColumns.J d w.h w.ρ w.I w.δ
def dual := F d w.h w.ρ w.I w.δ
def field := probe d w.h w.ρ w.I w.δ
def test (v : Pt) := read d w.h w.ρ w.I w.δ v (wt w)
def obs (v : Pt) (f : Field) := pair (some (length w)) (test w v) f

lemma period_pos : 0 < length w := w.z.length

lemma wt_cycle : CylReturn.Cycle (length w) (wt w) := roll_cycle (period_pos w) pulse_test.1 _

lemma col_reg (v : Pt) : Smooth (length w) (col w v) := E_period w.z w.δ v
lemma flux_reg (v : Pt) : Smooth (length w) (flux w v) := J_period w.z w.δ v
lemma dual_reg (v : Pt) : Smooth (length w) (dual w v) :=
  (w.b.inv w.z.toPath).mul (col_reg w v)
lemma field_reg (v : Pt) : Smooth (length w) (field w v) :=
  ⟨(dual_reg w v).second.reg.add (flux_reg w v).reg,funext fun x =>
    congrArg₂ (·+·) (congrFun (dual_reg w v).second.per x) (congrFun (flux_reg w v).per x)⟩

lemma col_b (hv : v = er ∨ v = et) : Bound B (col w v) := (w.b.fields _ _ hv).1
lemma flux_b (hv : v = er ∨ v = et) : Bound B (flux w v) := (w.b.fields _ _ hv).2.1
lemma dual_b (hv : v = er ∨ v = et) : Bound (2*B) (dual w v) := F_bound w.b _ hv
lemma field_b (hv : v = er ∨ v = et) : Bound (B+B) (field w v) := w.b.probe_bound _ hv

lemma weight_int (hc : Continuous f) (hb : Bound C f) (hu : Continuous u)
    (hd : ∀ x, |u x| ≤ D) (hφ : CylReturn.Cycle (length w) φ) :
    IntegrableOn ((transverse φ*f)*u) (region (some (length w))) := by
  obtain ⟨A,hA⟩ := hφ.bound (period_pos w)
  have he : Bound (A*C) (transverse φ*f) := hb.left fun x => hA x.2
  exact (he.right hd).integrable ((hφ.smooth.reg.continuous.mul hc).mul hu) _

lemma test_int (hv : v = er ∨ v = et) (hu : Continuous u) (hd : ∀ x, |u x| ≤ D) :
    IntegrableOn (test w v*u) (region (some (length w))) := by
  rw [test,CylReturn.read,add_mul]
  exact (weight_int w (field_reg w v).reg.continuous (field_b w hv) hu hd (wt_cycle w)).add
    (weight_int w (dual_reg w v).reg.continuous (dual_b w hv) hu hd (wt_cycle w).der)

lemma obs_eq (hv : v = er ∨ v = et) (hu : Continuous u) (hd : ∀ x, |u x| ≤ D) :
    obs w v u = pair (some (length w)) (transverse (wt w)*field w v) u +
    pair (some (length w)) (transverse (roll (length w) w.t (deriv pulse))*dual w v) u := by
  have he : roll (length w) w.t (deriv pulse) = deriv (wt w) :=
    (roll_deriv (period_pos w) pulse_test.1 _).symm
  rw [he,obs,show test w v = transverse (wt w)*field w v +
    transverse (deriv (wt w))*dual w v by rfl]
  simp only [pair,Pi.add_apply,add_mul]
  exact integral_add (weight_int w (field_reg w v).reg.continuous (field_b w hv) hu hd
    (wt_cycle w)) (weight_int w (dual_reg w v).reg.continuous (dual_b w hv) hu hd (wt_cycle w).der)

lemma obs_zero {G : ℕ → Field} (hv : v = er ∨ v = et)
    (hg : ∀ j, Smooth (length (q j)) (G j)) (hd : ∀ j x, |G j x| ≤ D)
    (ht : ∀ x : Pt, Tendsto (fun j => (q j).localize (G j) x) atTop (𝓝 0)) :
    Tendsto (fun j => obs (q j) v (G j)) atTop (𝓝 0) := by
  have hz (x : Pt) : Tendsto (fun j => G j (x.1,x.2+(q j).t)) atTop (𝓝 0) := ht x
  have ha := product_zero (fun j => period_pos (q j)) (fun j => field_reg (q j) v)
    (fun j => field_b (q j) hv) hg hd hz pulse_test.1
  have hb := product_zero (fun j => period_pos (q j)) (fun j => dual_reg (q j) v)
    (fun j => dual_b (q j) hv) hg hd hz pulse_test.1.der
  have he := ha.add hb
  rw [add_zero] at he
  exact he.congr fun j => (obs_eq (q j) hv (hg j).reg.continuous (hd j)).symm

end Tangential.CylTest
