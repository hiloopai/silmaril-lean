module

public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms

import Silmaril.Proofs.Logic.Lem.Directives.Linker.OrderingTokens

/-! # Ordering tokens and datatype injections -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.OrderingTokens
open Core Elaboration

/-- Every active directive in the datatype and ordering policy names
the nominal type or a constructor of exactly that type. The original
replacement still lowers and implements its symbol after further files. -/
theorem linked {inputs owner dir} (P : Datatype.Adapter.Prepared)
    (b : DevelopmentWith ((rules .hol).union (P.rules .hol) rfl) P.types inputs)
    (src : InSources inputs owner (.directive dir)) (on : active .hol (.directive dir)) :
    ∃ s : Scope, s.path = owner ∧ (TypeSite .hol s (.directive dir) ∨
      ∃ (o : Ordering) (c : b.world.frag.Const sig.scheme), ValueSite .hol s (.directive dir) o ∧
        b.world.lookup (constructorKey o) = some ⟨sig.scheme, c⟩ ∧
        Realized .hol s (.directive dir) (annotateKey (constructorKey o)) b.world) :=
  Proofs.linked P b src on

open Datatype

/-- Apply the datatype component's constructor law at the same key.
No additional law about the token or the generated term is required. -/
theorem tagged {w : Frame} {H : Header} {G : Group H} {h : G.Realizes w.types}
    {i : H.Index} {tag : G.Tag i} {o} {c : w.frag.Const sig.scheme}
    (owner : H.modulePath = head.modulePath) (data : Datatype.Adapter.Exposes w h i tag (name o))
    (found : w.lookup (constructorKey o) = some ⟨sig.scheme, c⟩) :
    letI := w.types
    ∃ e : sig.scheme = Datatype.Adapter.scheme G i tag,
      ∀ δ xs, Curried.uncurry δ _ _ (((e ▸ body c) : Body w.frag _).value w.runtime δ) xs =
        h.make Datatype.Adapter.anchor δ i tag xs :=
  Proofs.tagged owner data found

end Silmaril.Logic.Lem.Directives.Linker.OrderingTokens
