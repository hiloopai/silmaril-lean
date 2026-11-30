module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Scoped.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Erasure

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase

open Silmaril.Isotope Silmaril.Isotope.LambdaSSA
open LambdaSSA.Acyclic LambdaSSA.Acyclic.FlatLetCase LambdaSSA.Acyclic.Positional
open LambdaSSA.Acyclic.Positional.Capture (Scope)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction
open LetCase.LocallyNameless (Derivation)
open Morphism.CaseSSA (erase)
open SSA.FiniteSum (append)
open Silmaril.Elgot.ITree (diverge diverge_bind)
open LambdaSSA.Semantics.Erasure (term_tree region_tree)

universe u v w x
variable {Φ : Type v} {τ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {blocks exits n m : Nat} {β : BoundCtx τ n} {γ : BoundCtx τ m}
  {R : Fin blocks → τ} {D : Fin exits → τ}
  {Events : Type w → Type w} {α : Type x}

private theorem body_nonempty {labels : Nat} {L : Fin labels → τ} {t : Flat Φ labels m}
    (h : Flat.HasType L γ t) : Nonempty (Body Φ L γ t) := by
  induction h with
  | br h => obtain ⟨a⟩ := Derivation.ofHasType h; exact ⟨.br _ ⟨_, a⟩⟩
  | let₁ h _ ih => obtain ⟨a⟩ := Derivation.ofHasType h; obtain ⟨b⟩ := ih; exact ⟨.let₁ ⟨_, a⟩ b⟩
  | let₂ h _ ih => obtain ⟨a⟩ := Derivation.ofHasType h; obtain ⟨b⟩ := ih; exact ⟨.let₂ ⟨_, a⟩ b⟩
  | case h _ _ ihl ihr =>
    obtain ⟨e⟩ := Derivation.ofHasType h
    obtain ⟨l⟩ := ihl
    obtain ⟨r⟩ := ihr
    exact ⟨.case ⟨_, e⟩ l r⟩

theorem witness_nonempty {g : FiniteCFG Φ blocks exits n} (h : g.HasType β R D) :
    Nonempty (Witness g β R D) :=
  ⟨⟨(body_nonempty h.entry).some, fun i => (body_nonempty (h.block i)).some⟩⟩

variable (raw : Primitive Events Φ α)

theorem tag_tree {L : LCtx τ} {A : τ} {i : Nat} (hi : At L i A)
    (a : Operand Φ γ A) (env : Env α) :
    term raw env (erase (FiniteExit.tag L i hi a).1) =
      (term raw env (erase a.1) >>= fun v => pure (Region.packedExitValue i v)) := by
  simpa only [term_tree] using tag_erased raw (fun {_} => diverge) hi a env

theorem operand_rename {a : LetCase.LocallyNameless.Tm Empty Φ n}
    (ρ : Fin n → Fin m) {env env' : Env α}
    (agree : ∀ i, env' (ρ i).val = env i.val) :
    term raw env' (erase (a.rename ρ)) = term raw env (erase a) := by
  simpa only [term_tree] using operand_rename_erased raw (fun {_} => diverge) ρ agree

variable {g : FiniteCFG Φ blocks exits n}

theorem compileReachable_tree (w : Witness g β R D) (ranked : entryCheck g = true) (base : Env α) :
    term raw base (erase (compileReachable w ranked).toLetCase.1) =
      (region raw base g.erase >>= fun out => pure (Region.packedExitValue out.1 out.2)) := by
  simpa only [term_tree, region_tree] using
    compileReachable_erased raw (fun {_} => diverge) diverge_bind w ranked base

end Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase
