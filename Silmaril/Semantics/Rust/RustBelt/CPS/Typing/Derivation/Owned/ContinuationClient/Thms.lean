module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ContinuationClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationContinuationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris.ProgramLogic Lifetime

/-- The closed derivation transfers an initialized whole box across the local jump. -/
theorem local_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] localJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.local_jump_derived

def localJumpMain : Value := mainValue (fun _ => local_jump_derived)

/-- The syntactic client gives empty-heap adequacy through the owned bridge. -/
theorem local_jump_adequate :
    adequate .NotStuck (entry localJumpMain) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => local_jump_derived)

/-- The two-argument jump transfers two separate allocations in contract order. -/
theorem two_argument_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] twoArgumentJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.two_argument_jump_derived

theorem two_argument_jump_adequate :
    adequate .NotStuck (entry (mainValue (fun _ => two_argument_jump_derived))) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => two_argument_jump_derived)

/-- The frozen empty vector is admissible with an empty owned context. -/
theorem zero_argument_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] zeroArgumentJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.zero_argument_jump_derived

theorem zero_argument_jump_adequate :
    adequate .NotStuck (entry (mainValue (fun _ => zero_argument_jump_derived))) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => zero_argument_jump_derived)

/-- A nested continuation jumps to an earlier lexical target with both owners. -/
theorem lexical_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] lexicalJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.lexical_jump_derived

theorem lexical_jump_adequate :
    adequate .NotStuck (entry (mainValue (fun _ => lexical_jump_derived))) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => lexical_jump_derived)

/-- The retry forwards the two-cell allocation through self, and the exit frees it. -/
theorem recursive_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] recursiveJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.recursive_jump_derived

theorem recursive_jump_adequate :
    adequate .NotStuck (entry (mainValue (fun _ => recursive_jump_derived))) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => recursive_jump_derived)

/-- The caller and entry lists differ even before inspecting lifetime identities. -/
theorem lifetime_relay_contexts_distinct (parent child : Lft) :
    ([(child, [parent]), (parent, [])] : LocalCtx) ≠ [(parent, []), (child, [parent])] := by
  intro eq
  have heads := congrArg (fun L : LocalCtx => L.head?.map Prod.snd) eq
  simp at heads

/-- The relay passes the separately ordered lifetime context and the same owning input. -/
theorem lifetime_relay_derived : MainDerivation "return" lifetimeRelayBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.lifetime_relay_derived

theorem lifetime_relay_adequate :
    adequate .NotStuck (entry (mainValue lifetime_relay_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate lifetime_relay_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
