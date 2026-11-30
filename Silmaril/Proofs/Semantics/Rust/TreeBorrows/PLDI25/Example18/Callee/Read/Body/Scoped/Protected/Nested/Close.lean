module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected.Nested (Scope)
open Example18.Callee.Read.Scoped.Protected
open PhaseScheduler (Model)
open Entry (ReservedRetag ownCall)
open Entry.Scheduled.Read (PublicRead)

theorem distinct {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Nested.Live m outer inner t s) : inner.call ≠ outer.call := by
  intro same
  have absent := held.innerLive.outside
  simp [Scope.model, ChildOwners, ownCall, same] at absent

private theorem strong_of_live {calls : List CallId} {call : CallId} (found : call ∈ calls) :
    strongProtectorActive calls (some ⟨call, .strong⟩) = true := by
  simp [strongProtectorActive, found]

theorem outer_active {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Nested.Live m outer inner t s) :
    ReservedRetag t outer.call [outer.old, outer.via] outer.location ∧
    ReservedRetag s outer.call [outer.old, outer.via] outer.location ∧
    strongProtectorActive t.calls (some ⟨outer.call, .strong⟩) = true ∧
    strongProtectorActive s.calls (some ⟨outer.call, .strong⟩) = true ∧
    strongProtectorActive (closed t inner.call).calls (some ⟨outer.call, .strong⟩) = true ∧
    strongProtectorActive (closed s inner.call).calls (some ⟨outer.call, .strong⟩) = true := by
  let outerAfter := held.outerAfter
  let token := [([outer.old, outer.via], outer.location)]
  have live := outerAfter.world.framed.related.live outer.call token (by simp [token, ChildOwners, ownCall])
  have source : outer.call ∈ (closed s inner.call).calls :=
    outerAfter.world.framed.related.calls.symm ▸ live
  exact ⟨⟨outerAfter.targetFootprint.protectedEntry, outerAfter.targetFootprint.footprint⟩,
    ⟨outerAfter.sourceFootprint.protectedEntry, outerAfter.sourceFootprint.footprint⟩,
    strong_of_live (List.mem_filter.mp live).1, strong_of_live (List.mem_filter.mp source).1,
    strong_of_live live, strong_of_live source⟩

theorem close_inner {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Nested.Live m outer inner t s) (framesT framesS : List Source.Frame) :
    Callee.Read.Scoped.Protected.Closes (outer.model m) inner.location inner.old inner.via inner.call t s framesT framesS ∧
    outer.Live m (closed t inner.call) (closed s inner.call) :=
  ⟨Callee.Read.Scoped.Protected.close held.innerLive framesT framesS, held.outerAfter⟩

/-- Closing a different call cannot alter reads on a tree with no item
carrying that call's protector. -/
theorem read_filter_call {s : Sparse.State} {child : CallId} {p : Sparse.Place}
    {tree : Sparse.Tree} (lookup : s.blocks p.location.1 = some tree)
    (other : ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some child) :
    (closed s child).blocks.read (closed s child).calls p = s.blocks.read s.calls p := by
  have itemRead (via : Tag) (item : Sparse.Item) (mem : item ∈ tree) :
      item.read (closed s child).calls via p.offsets = item.read s.calls via p.offsets := by
    have atByte (off : Int) : item.readAt (closed s child).calls via off = item.readAt s.calls via off := by
      unfold Sparse.Item.readAt
      rw [closed, Scoped.active_closed (other item mem)]
    simp only [Sparse.Item.read, atByte]
  have replay (via : Tag) (items : Sparse.Tree) (members : ∀ item ∈ items, item ∈ tree) :
      (items.mapM fun item => item.read (closed s child).calls via p.offsets) =
        items.mapM fun item => item.read s.calls via p.offsets := by
    induction items with
    | nil => rfl
    | cons item tail ih =>
      rw [List.mapM_cons, List.mapM_cons, itemRead via item (members item (by simp)),
        ih (fun i mem => members i (List.mem_cons_of_mem _ mem))]
  change s.blocks.read (closed s child).calls p = s.blocks.read s.calls p
  unfold Sparse.Blocks.read
  rw [lookup]
  let via := Sparse.tagPath (tree.map Sparse.Item.info) p.tag
  let hasTag := (tree.map Sparse.Item.info).any (fun info => info.tag == p.tag)
  let update (next : Sparse.Tree) : Option Sparse.Blocks :=
    some fun b => if b = p.location.1 then some next else s.blocks b
  change (if hasTag then (tree.mapM fun (item : Sparse.Item) => item.read (closed s child).calls via p.offsets).bind update else none) =
    (if hasTag then (tree.mapM fun (item : Sparse.Item) => item.read s.calls via p.offsets).bind update else none)
  rw [replay via tree (fun _ h => h)]

theorem outer_read {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Nested.Live m outer inner t s) : ByteRead m outer.location outer.via t s := by
  obtain ⟨v, w, values, heapT, heapS, readT, readS⟩ := Callee.Read.Scoped.Protected.live_child_read held.outerAfter
  let p := bytePlace outer.location outer.via
  have tTree : t.blocks outer.location.1 = some (childTree outer.root outer.location outer.old outer.via outer.call) :=
    held.outerAfter.target
  have sTree : s.blocks outer.location.1 = some (childTree outer.root outer.location outer.old outer.via outer.call) :=
    held.outerAfter.source
  have eqT := read_filter_call (p := p) tTree (held.innerLive.targetOther _ _ held.disjoint.symm tTree)
  have eqS := read_filter_call (p := p) sTree (held.innerLive.sourceOther _ _ held.disjoint.symm sTree)
  exact ⟨v, w, values, heapT, heapS, eqT.symm.trans readT, eqS.symm.trans readS⟩

theorem inner_read_after_both {m : Model} {outer inner : Scope} {t s : Sparse.State} {tag : Sparse.NumericTag}
    (held : Nested.Live m outer inner t s) (path : tag = inner.old ∨ tag = inner.via) :
    ByteRead m inner.location tag (closed (closed t inner.call) outer.call) (closed (closed s inner.call) outer.call) := by
  obtain ⟨v, w, values, heapT, heapS, readT, readS⟩ := Callee.Read.Scoped.Protected.resumed_read held.innerLive path
  let p := bytePlace inner.location tag
  have target : (closed t inner.call).blocks inner.location.1 =
      some (childTree inner.root inner.location inner.old inner.via inner.call) := held.innerLive.target
  have source : (closed s inner.call).blocks inner.location.1 =
      some (childTree inner.root inner.location inner.old inner.via inner.call) := held.innerLive.source
  have eqT := read_filter_call (p := p) target (held.outerAfter.targetOther _ _ held.disjoint target)
  have eqS := read_filter_call (p := p) source (held.outerAfter.sourceOther _ _ held.disjoint source)
  exact ⟨v, w, values, heapT, heapS, eqT.trans readT, eqS.trans readS⟩

theorem transport_read {m : Model} {outer inner : Scope} {t s : Sparse.State} {p : Sparse.Place}
    (held : Nested.Live m outer inner t s) (apartInner : p.location.1 ≠ inner.location.1)
    (apartOuter : p.location.1 ≠ outer.location.1)
    (read : PublicRead m.view (inner.model (outer.model m)).owners m.loc t s p) :
    PublicRead m.view m.owners m.loc (closed (closed t inner.call) outer.call)
      (closed (closed s inner.call) outer.call) p :=
  Callee.Read.Scoped.Protected.close_read held.outerAfter apartOuter
    (Callee.Read.Scoped.Protected.close_read held.innerLive apartInner read)

private theorem released_again {c d : CallId} {t s : Sparse.State}
    (released : Released c t s) : Released c (closed t d) (closed s d) := by
  have target : c ∉ (closed t d).calls := fun member => released.targetEnded (List.mem_filter.mp member).1
  have source : c ∉ (closed s d).calls := fun member => released.sourceEnded (List.mem_filter.mp member).1
  exact ⟨target, source, by simp [strongProtectorActive, target], by simp [strongProtectorActive, source]⟩

theorem close_both {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Nested.Live m outer inner t s) (innerT innerS outerT outerS : List Source.Frame) :
    Nested.Closes m outer inner t s innerT innerS outerT outerS := by
  have first := Callee.Read.Scoped.Protected.close held.innerLive innerT innerS
  have second := Callee.Read.Scoped.Protected.close held.outerAfter outerT outerS
  have firstMap := first.2.2.2.2.2.1
  have secondMap := second.2.2.2.2.2.1
  have restored : ((inner.model (outer.model m)).owners.erase inner.call).erase outer.call = m.owners :=
    (congrArg (fun owners : CallMap => owners.erase outer.call) firstMap).trans secondMap
  exact ⟨first, second, released_again first.2.2.2.2.2.2, restored,
    fun _ path => inner_read_after_both held path,
    fun _ path => Callee.Read.Scoped.Protected.resumed_read held.outerAfter path⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested
