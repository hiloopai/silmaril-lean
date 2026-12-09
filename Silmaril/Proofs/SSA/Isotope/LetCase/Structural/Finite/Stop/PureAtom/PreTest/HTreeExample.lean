module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTreeRead
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReplyExample

/-! # Proofs: an asymmetric nested-reply example for `HTree` -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestHTreeExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa
local notation "OM" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => N))
  (trg := ttrg rtrg)

/-! ## The side conditions -/

theorem retW_coherent {n : Nat} (Γ : BoundCtx (Ty Unit) n) : ∀ σ : Shape N,
    Equiv TEff.pure Γ₀ (σ.extend Γ).2 (σ.open Γ (.bv 0)) (retW (Γ := Γ) σ).term N ∧ (retW (Γ := Γ) σ).Coherent
  | .atom _ => ⟨LocallyNameless.Equiv.refl HasType.bv, trivial⟩

theorem retW_local {n : Nat} (Γ : BoundCtx (Ty Unit) n) : ∀ σ : Shape N,
    (retW (Γ := Γ) σ).TAvoid (fun j => ∃ i, (σ.weaken Γ).toFun i = j) ∧ (retW (Γ := Γ) σ).Local
  | .atom _ => ⟨trivial, trivial⟩

theorem retW_tleaves {n : Nat} (Γ : BoundCtx (Ty Unit) n) : ∀ σ : Shape N, (retW (Γ := Γ) σ).TLeaves
  | .atom _ => trivial

theorem mp_ltest (m : Lv) : LTestAt 3 (Mp m 3) :=
  ⟨⟨trivial, fun i hi _ => by cases hi; decide⟩, ⟨⟨trivial, fun _ _ h => by cases h⟩, trivial⟩, trivial⟩

theorem topH_coherent (l m : Lv) : (topH l m).Coherent := by
  change ∀ σ : Shape R, Equiv TEff.pure Γ₀ (σ.extend Δa).2 (σ.open Δa (body m eA))
    (nextH m leaf0 σ).term N ∧ (nextH m leaf0 σ).Coherent
  intro σ
  match σ with
  | .inl (.pair (.atom _) (.atom _)) =>
    exact ⟨coh_pair m (.bv 3) .bv, retW_coherent _, trivial⟩
  | .inr .unit => exact ⟨coh_unit m (.bv 1) .bv, trivial⟩

theorem topUH_coherent (l m : Lv) : (topUH l m).Coherent := by
  change ∀ σ : Shape R, Equiv TEff.pure Γ₀ (σ.extend Δa).2 (σ.open Δa (body m (eS m)))
    (nextH m (reqS m va) σ).term N ∧ (nextH m (reqS m va) σ).Coherent
  intro σ
  match σ with
  | .inl (.pair (.atom _) (.atom _)) =>
    exact ⟨coh_pair m (.let₁ (.op (s m) (.bv 3)) (.bv 0)) (.let₁ (.op .bv) .bv),
      retW_coherent _, trivial⟩
  | .inr .unit =>
    exact ⟨coh_unit m (.let₁ (.op (s m) (.bv 1)) (.bv 0)) (.let₁ (.op .bv) .bv), retW_coherent _⟩

theorem topH_local (l m : Lv) : (topH l m).Local := by
  refine ⟨⟨trivial, ⟨trivial, mp_ltest m⟩, trivial⟩, fun σ => ?_⟩
  match σ with
  | .inl (.pair (.atom _) (.atom _)) =>
    exact ⟨⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi, trivial, trivial⟩,
      ⟨⟨trivial, retW_local _⟩, trivial⟩⟩
  | .inr .unit => exact ⟨trivial, trivial⟩

theorem topUH_local (l m : Lv) : (topUH l m).Local := by
  refine ⟨⟨trivial, ⟨trivial, mp_ltest m⟩, ⟨trivial, fun _ _ h => by cases h⟩, trivial⟩,
    fun σ => ?_⟩
  match σ with
  | .inl (.pair (.atom _) (.atom _)) =>
    exact ⟨⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi, trivial, trivial⟩,
      ⟨⟨trivial, retW_local _⟩, trivial⟩⟩
  | .inr .unit => exact ⟨trivial, ⟨trivial, retW_local _⟩⟩

theorem topH_tleaves (l m : Lv) : (topH l m).TLeaves := by
  intro σ
  match σ with
  | .inl (.pair (.atom _) (.atom _)) => exact ⟨retW_tleaves _, trivial⟩
  | .inr .unit => exact trivial

theorem topUH_tleaves (l m : Lv) : (topUH l m).TLeaves := by
  intro σ
  match σ with
  | .inl (.pair (.atom _) (.atom _)) => exact ⟨retW_tleaves _, trivial⟩
  | .inr .unit => exact retW_tleaves _

/-! ## Runs -/

theorem trun_topH (δ : Code Sig → Bool) (l m : Lv) {e : Tm Empty Sig 3}
    (de : Derivation Sig Γ₀ ((Δa.snoc R).snoc .unit) e N) (u : HT Δa)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (HTree.req true l va (dBody m de) (nextH m u)).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun x =>
        trun δ (dBody m de) (ρ.snoc x)) :=
  PreTestProofs.trun_requestF δ true l va (dBody m de) ρ

theorem top_mono {l l' m m' : Lv} (hl : l ≤ l') (hm : m ≤ m') (δ : Code Sig → Bool)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    Tagged.outcomes (trun δ (topH l m).termDer ρ) ⊆ Tagged.outcomes (trun δ (topH l' m').termDer ρ) := by
  rw [trun_topH, trun_topH]
  exact bind_mono_label hl _ _ _ fun x =>
    PreTest.trun_le_of_refinement δ (dBody m dA) (dBody m' dA) (body_ref hm) _

theorem top_labels {l l' m m' : Lv} (ρ : BoundEnv (CVal Unit Sig) Δa)
    (hs : Tagged.outcomes (trun (fun _ => true) (topH l m).termDer ρ) ⊆
      Tagged.outcomes (trun (fun _ => true) (topH l' m').termDer ρ)) : l ≤ l' ∧ m ≤ m' := by
  have hs' := hs
  rw [trun_topH, trun_topH] at hs'
  refine ⟨tag_le (hs' (own_tag l _ _)), ?_⟩
  have hc := PreTest.request_cancel_reply (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
    (a₀ := ()) (fun _ => true) true l l' va (dBody m dA) (dBody m' dA) ρ hs
    (Sum.inl ((Code.input 5 : Code Sig), (Code.input 6 : Code Sig)))
  rw [trun_body_pair, trun_body_pair] at hc
  exact tag_le (hc (own_tag (k := false) m _ _))

theorem top_not_U {l l' m m' : Lv} (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Δa)
    (hs : Tagged.outcomes (trun δ (topH l m).termDer ρ) ⊆
      Tagged.outcomes (trun δ (topUH l' m').termDer ρ)) : False := by
  have hc := PreTest.request_cancel_reply (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
    (a₀ := ()) δ true l l' va (dBody m dA) (dBody m' (dS m')) ρ hs (Sum.inr PUnit.unit)
  rw [trun_body_unitA, trun_body_unitS] at hc
  exact ok_not (hc (MixedProofs.mem_pure.mpr ⟨rfl, rfl⟩))

/-! ## The regression -/

/-- **A redundant slot test on the left only.** -/
theorem testTop_iff_proof (l l' m m' : Lv) :
    Ref (testTop l m).term (topH l' m').term N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) (testTop l m).termDer
      (topH l' m').termDer h ρ
    rw [PreTestProofs.trun_testH, ite_self] at hs
    exact top_labels ρ hs
  · rintro ⟨hl, hm⟩
    refine (htree_iff Δa_atomic (testTop l m) (topH l' m') ⟨topH_tleaves l m, topH_tleaves l m⟩
      (topH_tleaves l' m') ⟨topH_coherent l m, topH_coherent l m⟩ (topH_coherent l' m')
      ⟨topH_local l m, topH_local l m⟩ (topH_local l' m')).mpr fun δ => ?_
    rw [PreTestProofs.trun_testH, ite_self]
    exact top_mono hl hm δ _

/-- **A redundant slot test on the right only.** -/
theorem top_testTop_proof (l l' m m' : Lv) :
    Ref (topH l m).term (testTop l' m').term N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) (topH l m).termDer
      (testTop l' m').termDer h ρ
    rw [PreTestProofs.trun_testH, ite_self] at hs
    exact top_labels ρ hs
  · rintro ⟨hl, hm⟩
    refine (htree_iff Δa_atomic (topH l m) (testTop l' m') (topH_tleaves l m)
      ⟨topH_tleaves l' m', topH_tleaves l' m'⟩ (topH_coherent l m)
      ⟨topH_coherent l' m', topH_coherent l' m'⟩ (topH_local l m)
      ⟨topH_local l' m', topH_local l' m'⟩).mpr fun δ => ?_
    rw [PreTestProofs.trun_testH, ite_self]
    exact top_mono hl hm δ _

/-- **A changed reachable branch is rejected**, behind the redundant test. -/
theorem testTop_U_proof (l l' m m' : Lv) : ¬ Ref (testTop l m).term (topUH l' m').term N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) (testTop l m).termDer
    (topUH l' m').termDer h ρ
  rw [PreTestProofs.trun_testH, ite_self] at hs
  exact top_not_U _ ρ hs

/-- **A test selecting a changed branch is rejected**: on its `inr` side the
unit branch requests. -/
theorem top_testTopU_proof (l l' m m' : Lv) : ¬ Ref (topH l m).term (testTopU l' m').term N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => false) (topH l m).termDer
    (testTopU l' m').termDer h ρ
  rw [PreTestProofs.trun_testH] at hs
  simp only [Bool.false_eq_true, ite_false] at hs
  exact top_not_U _ ρ hs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestHTreeExample
