module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.PairReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque

/-! # Proofs: requests with a pair reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreProdProofs (mem_oeval oeval_mono)
open MixedProofs (mem_pending mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.product N N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa
local notation "OM" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => N))
  (trg := ttrg (fun _ => Ty.product N N))

theorem Δa_atomic : Atomic Δa := fun i => ⟨(), by fin_cases i; rfl⟩

/-- The run of a pair-reply request node. -/
theorem trun_req2 (δ : Code Sig → Bool) (l : Lv) (S : SK Δyz) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ ((Skel.req2 () l l va () () rfl S : SK Δa).termDer true) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun y =>
        trun δ (S.termDer true) ((ρ.snoc y.1).snoc y.2)) :=
  PreTestProofs.trun_request2 δ () l va rfl (S.termDer true) ρ

/-- The run of `let p = r_l(a) in let (u, w) = p in …`. -/
theorem trun_via (δ : Code Sig → Bool) (l : Lv) {c : Tm Empty Sig 4}
    (dc : Derivation Sig Γ₀ ((Δa.snoc (.product N N)).snoc N |>.snoc N) c N)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (.let₁ (.op (f := r l) va.derivation) (.let₂ (.bv (ι := 0)) dc)) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun y =>
        trun δ dc (((ρ.snoc y).snoc y.1).snoc y.2)) := by
  rw [PreTestProofs.trun_requestF]
  congr 1
  funext y
  rw [PreTestProofs.trun_let₂, PreTestProofs.trun_bv, pure_bind]
  rfl

/-- A lower label with pointwise equal continuations has fewer outcomes. -/
theorem bind_mono_label {l l' : Lv} (hl : l ≤ l') (c : CVal Unit Sig N) {B : Type}
    (F G : CVal Unit Sig (.product N N) → CObs Unit Sig B) (hFG : ∀ y, F y = G y) :
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (r l) c >>= F) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (r l') c >>= G) := by
  have : F = G := funext hFG
  subst this
  rintro ⟨x, w⟩ hm
  rcases Tagged.mem_bind.mp hm with ⟨t, ht, hmem⟩ | ⟨y, u, v, hy, hv, huv⟩
  · exact Tagged.mem_bind.mpr (.inl ⟨t, ht, oeval_mono (k := Sum.inl ()) (p := l) (q := l') hl c hmem⟩)
  · exact Tagged.mem_bind.mpr (.inr ⟨y, u, v, oeval_mono (k := Sum.inl ()) (p := l) (q := l') hl c hy, hv, huv⟩)

/-- The request's own pending tag. -/
theorem req2_tag (l : Lv) (S : SK Δyz) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    (Except.error ⟨r l, va.eval ρ⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (trun (fun _ => true)
        ((Skel.req2 () l l va () () rfl S : SK Δa).termDer true) ρ) := by
  rw [trun_req2, Tagged.mem_bind]
  exact .inl ⟨_, rfl, mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

/-- The reply `(5, 6)`. -/
abbrev y56 : CVal Unit Sig (.product N N) := ((Code.input 5 : Code Sig), (Code.input 6 : Code Sig))

/-- In the all-`true` test model the test of `y` takes its left branch. -/
theorem trun_testY (i j : Fin 3) (ρ : BoundEnv (CVal Unit Sig) Δyz) :
    trun (fun _ => true) ((testY i j).termDer true) ρ =
      trun (fun _ => true) ((slot i).termDer true) ρ := by
  rw [PreTestProofs.trun_test]
  rfl

theorem trun_slot0 (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Δyz) :
    trun δ ((slot 0).termDer true) ρ = (pure (ρ 0) : CObs Unit Sig (CVal Unit Sig N)) :=
  PreTestProofs.trun_var δ 0 rfl ρ

theorem trun_slot1 (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Δyz) :
    trun δ ((slot 1).termDer true) ρ = (pure (ρ 1) : CObs Unit Sig (CVal Unit Sig N)) :=
  PreTestProofs.trun_var δ 1 rfl ρ

/-- Distinct reply components are told apart by a pure run. -/
theorem input_ne {x : Code Sig} (hx : x = Code.input 5)
    (h : Tagged.outcomes (pure (Code.input 6 : Code Sig) : CObs Unit Sig (Code Sig)) ⊆
      Tagged.outcomes (pure x : CObs Unit Sig (Code Sig))) : False := by
  have m := h (mem_pure.mpr ⟨rfl, rfl⟩)
  have e : (Code.input 6 : Code Sig) = x := Except.ok.inj (mem_pure.mp m).1
  rw [hx] at e
  cases Code.input.inj e

/-- **Testing one reply component and returning the other.** -/
theorem pick_iff_proof (l l' : Lv) : Ref ((pick l).term true) ((pick l').term true) N ↔ l ≤ l' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hm := PreTest.trun_le_of_refinement (fun _ => true) ((pick l).termDer true)
      ((pick l').termDer true) h ρ (req2_tag l _ ρ)
    rw [trun_req2] at hm
    exact (PreTestProofs.tag_same hm).1
  · intro hl
    refine (tree_iff_opaque Δa_atomic (pick l) (pick l')).mpr fun δ => ?_
    rw [trun_req2, trun_req2]
    exact bind_mono_label hl _ _ _ fun _ => rfl

/-- **A swapped reply component is rejected.** -/
theorem swapped_proof (l l' : Lv) : ¬ Ref ((pick l).term true) ((swapped l').term true) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) ((pick l).termDer true)
    ((swapped l').termDer true) h ρ
  rw [trun_req2, trun_req2] at hs
  have hc := PreTestProofs.bind_cancelG (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
    (trg := fun _ => Ty.product N N) (a₀ := ()) () l l' (va.eval ρ)
    (fun y => trun (fun _ => true) ((testY 0 1).termDer true) ((ρ.snoc y.1).snoc y.2))
    (fun y => trun (fun _ => true) ((testY 1 0).termDer true) ((ρ.snoc y.1).snoc y.2)) hs y56
  simp only [trun_testY, trun_slot0, trun_slot1] at hc
  exact input_ne rfl hc

/-- **A pair reply destructured inside an opaque leaf.** -/
theorem second_iff_proof (l l' : Lv) : Ref ((second l).term true) (viaP l') N ↔ l ≤ l' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hm := PreTest.trun_le_of_refinement (fun _ => true) ((second l).termDer true)
      (dViaP l') h ρ (req2_tag l _ ρ)
    rw [trun_via] at hm
    exact (PreTestProofs.tag_same hm).1
  · intro hl
    refine (tree_term_iff Δa_atomic (second l) (dViaP l') ⟨⟨rfl, trivial⟩, trivial, trivial⟩).mpr
      fun δ => ?_
    rw [trun_req2, trun_via]
    exact bind_mono_label hl _ _ _ fun _ => rfl

/-- **The other component, behind the alias, is rejected.** -/
theorem viaPFst_proof (l l' : Lv) : ¬ Ref ((second l).term true) (viaPFst l') N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) ((second l).termDer true)
    (dViaPFst l') h ρ
  rw [trun_req2, trun_via] at hs
  have hc := PreTestProofs.bind_cancelG (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
    (trg := fun _ => Ty.product N N) (a₀ := ()) () l l' (va.eval ρ)
    (fun y => trun (fun _ => true) ((slot 0).termDer true) ((ρ.snoc y.1).snoc y.2))
    (fun y => trun (fun _ => true) (Derivation.bv (Φ := Sig) (Γ := Γ₀)
      (β := ((Δa.snoc (.product N N)).snoc N).snoc N) (ι := 1))
      (((ρ.snoc y).snoc y.1).snoc y.2)) hs y56
  simp only [trun_slot0, PreTestProofs.trun_bv] at hc
  exact input_ne rfl hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample
