module
public import Proofs.SelectEntry.Uniform
public import Proofs.PowerRank.Wave
public import Proofs.Galerkin.Frame

/-! Variational bounds with free tangential ends obtained by even reflection. -/
@[expose] public noncomputable section
namespace Tangential.IndexStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Ends

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U : Field} {i j : ℕ} {C B T M K l ε : ℝ}

def Rank (l : ℝ) (U : Field) (δ : ℝ) (n : ℕ) :=
  ∃ L : Jet →ₗ[ℝ] (Fin n → ℝ), ∀ v, StripTest (slab l) v → L v = 0 →
    δ * sqMass (slab l) v.1 ≤ EvenGap.Q (slab l) U v

def reflected (hl : 0 < l) : Jet →ₗ[ℝ] Field where
  toFun v := (Ends.join hl v).1
  map_add' u v := by
    ext p
    simp only [Ends.join,tile,Wrap.fold,Wrap.extend,even,side,piece,Ends.mult,shiftJet,shift,back,
      Prod.fst_add,Pi.add_apply,Pi.mul_apply,Function.comp_apply]
    split_ifs <;> ring
  map_smul' a v := by
    ext p
    simp only [Ends.join,tile,Wrap.fold,Wrap.extend,even,side,piece,Ends.mult,shiftJet,shift,back,
      Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply,RingHom.id_apply]
    split_ifs <;> ring

lemma pairMap (hf : L2Cell (some T) f) :
    ∃ L : Field →ₗ[ℝ] ℝ, ∀ g, L2Cell (some T) g → L g = pair (some T) g f := by
  let S : Submodule ℝ Field :=
    { carrier := {g | L2Cell (some T) g}
      zero_mem' := MemLp.zero
      add_mem' := fun {u v} hu hv => MemLp.add hu hv
      smul_mem' := fun a u hu => MemLp.const_smul hu a }
  let m : S →ₗ[ℝ] ℝ :=
    { toFun := fun g => pair (some T) g.val f
      map_add' := fun u v => pair_add u.property v.property hf
      map_smul' := fun a u => pair_smul _ a u.val f }
  obtain ⟨L,hL⟩ := m.exists_extend
  exact ⟨L,fun g hg => DFunLike.congr_fun hL (⟨g,hg⟩ : S)⟩

lemma doubled_mass (h : Doubles l v u) :
    cellMass (some (2*l)) u = 2 * sqMass (slab l) v.1 := by
  rw [cellMass,sqMass,region,slab_integral h.form.int_mass,sqMass,← integral_const_mul]
  refine setIntegral_congr_fun (slab_o _).measurableSet fun p hp => ?_
  rw [(h.val hp).1,(h.opp hp).1,two_mul]

lemma rank {V : Line} {ι : Type} [Fintype ι] (hl : 0 < l) (hV : MatchedLine V)
    (b : ι → Field) (hb : ∀ i, L2Cell (some (2*l)) (b i))
    (hh : ∀ u, CellForm (some (2*l)) u → (∀ i, pair (some (2*l)) u.1 (b i) = 0) →
      δ * cellMass (some (2*l)) u ≤ cellQ (some (2*l)) (liftLine V) u) :
    Rank l (liftLine V) δ (Fintype.card ι) := by
  choose m hm using fun i => pairMap (hb i)
  let e := (Fintype.equivFin ι).symm
  refine ⟨LinearMap.pi (fun i => (m (e i)).comp (reflected hl)),fun v hv hz => ?_⟩
  have h := doubles hl hv
  have hu := hh _ h.form (by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← hm _ _ h.form.l2]
    exact congrFun hz j)
  rw [doubled_mass h,h.q hV.lift (fun _ _ => rfl) rfl] at hu
  change δ * sqMass (slab l) v.1 ≤ cellQ (some l) (liftLine V) v
  linarith

end Tangential.IndexStrip
