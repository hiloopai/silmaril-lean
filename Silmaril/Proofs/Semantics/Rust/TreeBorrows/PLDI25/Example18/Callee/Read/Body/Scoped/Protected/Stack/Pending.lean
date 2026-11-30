module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Push
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Peer

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped.Protected.Nested (Scope)
open Example18.Callee.Read.Scoped.Protected.Stack
open PhaseScheduler (Model)
open OpenCall (overwrite)

theorem open_pending {m : Model} {scopes : List Scope} {site : Reborrow} {t s : Sparse.State}
    (held : Held m scopes t s) (admitted : site.Admitted m t s) (apart : Away site.location.1 scopes)
    (framesT framesS : List Source.Frame) : OpensPending m scopes site t s framesT framesS :=
  ⟨(push held admitted apart framesT framesS [] []).1, .opened held admitted apart⟩

theorem retag_pending {m : Model} {scopes : List Scope} {site : Reborrow} {call : CallId}
    {t s : Sparse.State} (pending : Pending m scopes site call t s) (framesT framesS : List Source.Frame) :
    RetagsPending m scopes site call t s framesT framesS := by
  cases pending with
  | opened held admitted apart => exact (push held admitted apart [] [] framesT framesS).2

theorem overwrite_pending {m : Model} {scopes : List Scope} {site : Reborrow} {call : CallId}
    {t s : Sparse.State} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (pending : Pending m scopes site call t s) (peer : PeerSite m scopes p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Pending m scopes site call (overwrite t p.location v) (overwrite s p.location w) := by
  cases pending with
  | @opened t s held admitted apart =>
    have beforeT : t.heap p.location = some oldT := atT
    have beforeS : s.heap p.location = some oldS := atS
    have after := overwrite_held held peer values beforeT beforeS
    have siteAfter : site.Admitted m (overwrite t p.location v) (overwrite s p.location w) :=
      { admitted with allocated := (OpenCall.overwrite_domain beforeS w site.location).trans admitted.allocated }
    exact .opened after siteAfter apart

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
