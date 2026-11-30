module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Typed.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Erasure
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.TypedErasure

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Silmaril.Elgot
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Erasure (Primitive term region)
open Morphism.CaseSSA (erase)

universe u v w x

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {m : Type w → Type x} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
  {α : Type w} {blocks exits n : Nat} {β : BoundCtx τ n} {R : Fin blocks → τ} {D : Fin exits → τ}
  {g : FiniteCFG Φ blocks exits n}

/-- The actual rank expansion of a flat graph preserves its erased
execution and packs each original ordered exit. -/
theorem compile_erased (raw : Primitive m Φ α)
    (bad : {A : Type w} → m A) (bad_bind : ∀ {A B : Type w} (k : A → m B), (bad >>= k) = bad)
    (w : Witness g β R D) (ranked : Positional.Rank.check (localTargets g) = true) (env : Env α) :
    term bad raw env (erase (compile w ranked).toLetCase.1) =
      (region bad bad raw env g.erase >>= fun out => pure (Region.packedExitValue out.1 out.2)) :=
  Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.compileReachable_erased raw bad bad_bind w
    (Positional.Rank.checkFrom_of_check (localTargets g) (targets g.entry) ranked) env

section Typed

open Isotope.Semantics (InstructionModel BoundEnv encodeValue)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LetCase.LocallyNameless (Derivation)

variable {κ : Type w} [AtomValues κ] {m : Type w → Type w} [Monad m] [LawfulMonad m]
  {F : Type v} [HasTy F (Ty κ)] {slots : Nat} {δ : BoundCtx (Ty κ) slots}
  {A : Ty κ} {t : LetCase.LocallyNameless.Tm Empty F slots}

local notation "C" => AtomValues.carrier (κ := κ)

/-- The typed LetCase denotation agrees with erased evaluation after encoding
its result. The same primitive arrow is used at each encoded argument. -/
theorem denote_erased (M : InstructionModel (Ty.denote C) F m)
    (raw : Primitive m F (Sigma C)) (bad : m (Value (Sigma C)))
    (compatible : ∀ f (a : Ty.denote C (instrSrc f)), raw f (encodeValue C _ a) =
      (M.eval f a >>= fun b => pure (encodeValue C _ b)))
    (d : Derivation F (.nil : Ctx Empty (Ty κ)) δ t A)
    (ρ : BoundEnv (Ty.denote C) δ) (env : Env (Sigma C))
    (agree : ∀ i, env i.val = encodeValue C (δ.get i) (ρ i)) :
    (d.denote (Ty.denote C) M (fun x => x.elim) ρ >>= fun a => pure (encodeValue C A a)) =
      term bad raw env (erase t) :=
  Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.denote_erased M raw bad compatible d ρ env agree

end Typed

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
