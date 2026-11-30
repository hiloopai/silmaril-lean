module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Typed.Defs
public import Silmaril.Raw.SSA.Isotope.LetCase.Semantics.Monadic
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.TypedErasure

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase

open Silmaril.Isotope Silmaril.Isotope.Semantics
open LetCase.LocallyNameless (Derivation Tm)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Primitive term)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues Compatible ModelTree)
open Morphism.CaseSSA (erase)

universe u v
variable {κ : Type (u + 1)} [AtomValues κ] {Events : Type u → Type u}
  {Φ : Type v} [HasTy Φ (Ty κ)]

local notation "C" => AtomValues.carrier (κ := κ)

theorem denote_tree (M : InstructionModel (Ty.denote C) Φ (ModelTree Events))
    (raw : Primitive Events Φ (Sigma C)) (compatible : Compatible M raw)
    {n : Nat} {β : BoundCtx (Ty κ) n} {A : Ty κ} {t : Tm Empty Φ n}
    (d : Derivation Φ (.nil : Ctx Empty (Ty κ)) β t A)
    (ρ : BoundEnv (Ty.denote C) β) (env : Env (Sigma C))
    (agree : ∀ i : Fin n, env i.val = encodeValue C (β.get i) (ρ i)) :
    (d.denote (Ty.denote C) M (fun x => x.elim) ρ >>= fun a => pure (encodeValue C A a)) =
      term raw env (erase t) := by
  simpa only [LambdaSSA.Semantics.Erasure.term_tree] using
    denote_erased M raw Silmaril.Elgot.ITree.diverge compatible d ρ env agree

end Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase
