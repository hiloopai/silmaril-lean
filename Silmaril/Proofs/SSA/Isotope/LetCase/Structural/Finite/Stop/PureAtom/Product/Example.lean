module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example.ExampleProofs

open LocallyNameless (AbortEquiv Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open MixedProofs (mem_pending op_crun)

public theorem pureProduct : PureProduct (α := Unit) (Φ := ProdOp) false := by
  intro f hf
  cases f with
  | split => exact splitProd
  | note => exact prodTy_unit
  | send => cases hf

public theorem oneAtom_atomic : Atomic oneAtom := fun i => ⟨(), by fin_cases i; rfl⟩

private theorem send_run (ρ : BoundEnv (CVal Unit ProdOp) oneAtom) (v : Value) :
    crun false (sendDerivation v) ρ = pending ProdOp.send (v.eval ρ) :=
  op_crun (pe := false) (f := ProdOp.send)
    (show ¬ IsPure (false : Bool) ProdOp.send from fun h => by cases h) v ρ

/-- Sending the first atom of `split a` differs from sending its last atom:
the leaf codes carry their projection paths. -/
public theorem leaf_ne : ¬ ValidAt false (sendDerivation leftLeaf) (sendDerivation rightLeaf) := by
  intro h
  let ρ := codeEnv (Φ := ProdOp) oneAtom_atomic
  have runs := PureAtomProofs.crun_of_validAt pureProduct h ρ
  have sends : pending ProdOp.send (leftLeaf.eval ρ) = pending ProdOp.send (rightLeaf.eval ρ) :=
    (send_run ρ _).symm.trans (runs.trans (send_run ρ _))
  have mine := (mem_pending (f := ProdOp.send) (x := leftLeaf.eval ρ)
    (r := .error ⟨ProdOp.send, leftLeaf.eval ρ⟩) (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [sends] at mine
  rcases mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · obtain ⟨_, args⟩ := CCall.mk.inj (Except.error.inj hc)
    have codes :
        Code.app ProdOp.split (Code.inl _) = Code.app ProdOp.split (Code.inr (Code.inr _)) :=
      eq_of_heq args
    cases (Code.app.inj codes).2
  · cases hc

/-- A declared-pure unit call whose result is discarded is erased natively. -/
public theorem note_erased (v : Value) :
    AbortEquiv false Γ₀ oneAtom (noteThenSend v) (.op .send v.term) .unit := by
  have call : HasType ProdOp Γ₀ oneAtom (.op .note (.bv 0)) .unit :=
    .op (f := ProdOp.note) (varDerivation (Φ := ProdOp) 0 rfl).toHasType
  have body : HasType ProdOp Γ₀ (oneAtom.snoc .unit) (Tm.lift (.op .send v.term)) .unit :=
    (HasType.op (f := ProdOp.send) (PureAtomProofs.free_typed v)).lift
  have beta := Equiv.letBeta (pureEff := false)
    (LocallyNameless.Pure.op (f := ProdOp.note)
      (show IsPure (false : Bool) ProdOp.note from rfl) .bv)
    call body
  rw [open_lift] at beta
  exact .equiv beta

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Product.Example.ExampleProofs
