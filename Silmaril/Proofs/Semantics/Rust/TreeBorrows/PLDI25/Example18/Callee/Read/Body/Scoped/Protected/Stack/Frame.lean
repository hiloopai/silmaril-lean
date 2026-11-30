module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected (Parent ChildOwners)
open Example18.Callee.Read.Scoped.Protected.Nested (Scope)
open Example18.Callee.Read.Scoped.Protected.Stack
open PhaseScheduler (Model)
open Entry (OwnersBelow ReservedRetag ownCall)

theorem world {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s) :
    Parent (model m scopes) t s := by
  cases held with
  | nil world _ _ => exact world
  | cons top _ _ => exact top.world

theorem target_wf {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s) :
    Source.StateWF t := by
  cases held with
  | nil _ wf _ => exact wf
  | cons top _ _ => exact top.targetWF

theorem bounds {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s) :
    OwnersBelow (model m scopes).owners s.nextTag := by
  induction held with
  | nil _ _ below => exact below
  | cons top _ _ ih => exact Nested.bounds_outer top ih

theorem public_after {m : Model} {scopes : List Scope} {loc : Location}
    (visible : ¬ m.view.privateAt m.owners loc) (away : Away loc.1 scopes) :
    ¬ m.view.privateAt (model m scopes).owners loc := by
  induction scopes with
  | nil => exact visible
  | cons top outer ih =>
    intro hidden
    have publicOuter := ih (fun scope member => away scope (List.mem_cons_of_mem _ member))
    exact (Callee.Read.Scoped.Protected.private_or_site
      (owners := (model m outer).owners) (loc := top.location)
      (path := [top.old, top.via]) (child := top.call) hidden).elim
      publicOuter (fun eq => away top (by simp) (congrArg Prod.fst eq))

/-- Every frame is active with its exact footprint in the current physical
pair, even though its close witness is indexed by a projected state. -/
theorem frame_at {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s)
    {scope : Scope} (member : scope ∈ scopes) :
    ReservedRetag t scope.call [scope.old, scope.via] scope.location ∧
    ReservedRetag s scope.call [scope.old, scope.via] scope.location ∧
    scope.call ∈ t.calls ∧ scope.call ∈ s.calls := by
  induction held with
  | nil => cases member
  | @cons top outer t s proof _ _ ih =>
    rcases List.mem_cons.mp member with rfl | inOuter
    · let token := [([scope.old, scope.via], scope.location)]
      have target := proof.world.framed.related.live scope.call token
        (show ownCall (model m outer).owners scope.call token scope.call = some token by simp [ownCall])
      exact ⟨proof.targetFootprint, proof.sourceFootprint, target, proof.world.framed.related.calls.symm ▸ target⟩
    · obtain ⟨target, source, liveT, liveS⟩ := ih inOuter
      exact ⟨⟨target.protectedEntry, target.footprint⟩, ⟨source.protectedEntry, source.footprint⟩,
        (List.mem_filter.mp liveT).1, (List.mem_filter.mp liveS).1⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
