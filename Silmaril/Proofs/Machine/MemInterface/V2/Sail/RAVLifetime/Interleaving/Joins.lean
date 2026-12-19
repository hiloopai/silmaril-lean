module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Entry

/-! Generate the finish acknowledgements, joins, read and frees from the
remaining nodes of the typed programs. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs

open _root_.SSA.Nom

section Control
variable {S : SSA.ActSig} [∀ k, Nominal Nat (S.Arg k)] [∀ k, Nominal Nat (S.Ret k)]
variable {p q : SSA.St Nat S V} {r x y : T S}

structure Waiting (p : SSA.St Nat S V) (r : T S) : Prop where
  parent : p.tree Thr.main = some (joins 20 21 r)
  first : p.tree (.inl 20) = some doneChild
  second : p.tree (.inl 21) = some doneChild
  can : p.JoinReady 20
  peer : p.mode 21 = some .joinable
  dom : p.thr.dom = {21, 20}

theorem waiting {W : Nat → Byte → T S → T S}
    (inv : Stable pair W tasks spent (two x y r) p)
    (left : (two x y r).tree (.inl 20) = some (W 8 1 (W 8 2 doneChild)))
    (right : (two x y r).tree (.inl 21) = some (W 9 3 doneChild))
    (root : (two x y r).tree Thr.main = some (joins 20 21 r)) : Waiting p r := by
  have fst : p.tree (.inl 20) = some doneChild := inv.residual false doneChild left
  have snd : p.tree (.inl 21) = some doneChild := inv.residual true doneChild right
  have m : p.mode 20 = some .joinable := by
    rw [inv.mode]
    unfold two one
    rw [St.mode_addThr_of_ne (by decide), St.mode_setTree, St.mode_addThr_self]
  refine ⟨inv.parent.trans root, fst, snd, St.joinReady_iff.2 ⟨m, _, fst, .inr ⟨_, rfl⟩⟩, ?_, ?_⟩
  · rw [inv.mode]; exact St.mode_addThr_self ..
  · rw [inv.domain]
    unfold two one
    rw [St.thr_dom_addThr, St.thr_dom_setTree, St.thr_dom_addThr]; rfl

def once (p : St Nat S V) (r : T S) := (p.setTree Thr.main (joinAt 21 r)).dropThr 20
def twice (p : St Nat S V) (r : T S) := ((once p r).setTree Thr.main r).dropThr 21

theorem returned (h : Waiting p r) :
    (once p r).tree Thr.main = some (joinAt 21 r) ∧ (once p r).JoinReady 21 ∧
    (twice p r).tree Thr.main = some r ∧ (twice p r).thr.dom = ∅ := by
  have n : (once p r).tree Thr.main = some (joinAt 21 r) := by
    unfold once; rw [St.tree_dropThr_of_ne (by decide)]
    exact resume h.parent .unit
  refine ⟨n, ?_, ?_, ?_⟩
  · apply St.joinReady_iff.2
    refine ⟨?_, doneChild, ?_, .inr ⟨_, rfl⟩⟩
    · unfold once; rw [St.mode_dropThr_of_ne (by decide), St.mode_setTree]; exact h.peer
    · unfold once; rw [St.tree_dropThr_of_ne (by decide), St.tree_setTree_of_ne (by decide)]; exact h.second
  · unfold twice; rw [St.tree_dropThr_of_ne (by decide)]; exact resume n .unit
  · unfold twice once
    rw [St.thr_dom_dropThr, St.thr_dom_setTree, St.thr_dom_dropThr, St.thr_dom_setTree, h.dom]
    decide

theorem complete (n : p.tree Thr.main = some (.ret (value 2))) (d : p.thr.dom = ∅) : p.Done (value 2) := by
  rw [St.tree_main] at n
  refine ⟨Option.some.inj n, fun j v hit => ?_⟩
  have mem := (p.thr.hdom _).2 (hit.trans_ne (Option.some_ne_none _))
  rw [d] at mem; exact (Finset.notMem_empty _ mem).elim
end Control

namespace DesignatedCode
open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.DesignatedCode
theorem finish {p : Pool V} (inv : Stable pair ravStore tasks spent running p) :
    ∃ τ, Execution Request p cleanup τ ∧ τ.Done (value 2) := by
  obtain ⟨_, a, b, root⟩ := reached
  have h := waiting inv a b root
  obtain ⟨next, ready, node, dom⟩ := returned h
  let x := once p (ret 8 9)
  let y := twice p (ret 8 9)
  have f : Request p (.sync 20 .finish) p := .finish (t := 20) h.first (.inr ⟨_, rfl⟩)
  have g : Request p (.sync 21 .finish) p := .finish (t := 21) h.second (.inr ⟨_, rfl⟩)
  have j : Request p (.sync 0 (.join 20)) x := .join (t := 0) h.parent h.can
  have k : Request x (.sync 0 (.join 21)) y := .join (t := 0) next ready
  have r := Request.read (t := 0) (c := first) (b := 2) node
  have n := resume node (value 2)
  have c := Request.free (t := 0) (c := second) n
  have m := resume n .unit
  have d := Request.free (t := 0) (c := first) m
  have z := resume m .unit
  have e := Request.finish (t := 0) z (.inl ⟨_, rfl⟩)
  have ret := complete z (by rw [St.thr_dom_setTree, St.thr_dom_setTree, St.thr_dom_setTree, dom])
  exact ⟨_, .cons f (.cons g (.cons j (.cons k (.cons r (.cons c (.cons d (.cons e (.nil _)))))))), ret⟩
end DesignatedCode

namespace LegacyCode
open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.LegacyCode
open RaceUB.Protocol (World Status)
def mark (w : World Nat) (j : Nat) (flag : Status) := { w with status := Function.update w.status j flag }

theorem finish {p : Cut V} (inv : Stable pair legacyStore tasks spent running p.site.pool)
    (tab : p.ledger = l₂) (act : p.world = opened.world) :
    ∃ q, Execution (Offer 0) p cleanup q ∧ q.site.pool.Done (value 2) ∧ q.ledger.table = ⟨[], 2⟩ := by
  obtain ⟨_, a, b, root⟩ := reached
  have h := waiting inv a b root
  obtain ⟨next, ready, node, dom⟩ := returned h
  let f := { p with world := mark p.world 20 .finished }
  let g := { f with world := mark f.world 21 .finished }
  let j : Cut V := ⟨⟨once p.site.pool (ret 8 9), p.site.known⟩, mark g.world 20 .joined, p.ledger⟩
  let k : Cut V := ⟨⟨twice p.site.pool (ret 8 9), p.site.known⟩, mark j.world 21 .joined, p.ledger⟩
  have hf : Offer 0 p (.sync 20 .finish) f :=
    ⟨.sync (.finish h.first (.inr ⟨_, rfl⟩)), by dsimp only [f]; rw [act]; rfl, trivial, rfl⟩
  have hg : Offer 0 f (.sync 21 .finish) g :=
    ⟨.sync (.finish (q := f.site) h.second (.inr ⟨_, rfl⟩)), by dsimp only [f, g]; rw [act]; rfl, trivial, rfl⟩
  have hj : Offer 0 g (.sync 0 (.join 20)) j :=
    ⟨.sync (.join (q := g.site) (i := Thr.main) h.parent h.can),
      by dsimp only [f, g, j]; rw [act]; rfl, trivial, rfl⟩
  have hk : Offer 0 j (.sync 0 (.join 21)) k :=
    ⟨.sync (.join (q := j.site) (i := Thr.main) next ready),
      by dsimp only [f, g, j, k]; rw [act]; rfl, trivial, rfl⟩
  have active : k.world.status 0 = .active := by dsimp only [f, g, j, k]; rw [act]; rfl
  let retire (a : Nat) (x : T Legacy) : T Legacy := SSA.Tree.node ⟨.inl (.inl .free), a⟩ fun _ => x
  let res : T Legacy := .ret (value 2)
  let run (t : Cut V) (v : T Legacy) (e : Event) : Cut V :=
    ⟨⟨t.site.pool.setTree Thr.main v, t.site.known⟩, t.world, t.ledger.next e⟩
  let r := run k (retire 9 (retire 8 res)) (.read 0 first 2)
  let x := run r (retire 8 res) (.free 0 second)
  let y := run x res (.free 0 first)
  let z := { y with world := mark y.world 0 .finished }
  have hr : Offer 0 k (.read 0 first 2) r :=
    ⟨.read (.mem (.read (b := 2) node)), ⟨active, ⟨8, rfl⟩, rfl⟩,
      by change p.ledger.admits _; rw [tab]; constructor <;> decide, rfl⟩
  have n := resume node (value 2)
  have hx : Offer 0 r (.free 0 second) x :=
    ⟨.free (i := Thr.main) (q := r.site) (c := second) (κ := fun _ => retire 8 res) n,
      ⟨active, ⟨9, rfl⟩, rfl⟩,
      by change p.ledger.admits _; rw [tab]; constructor <;> decide, rfl⟩
  have m := resume n .unit
  have hy : Offer 0 x (.free 0 first) y :=
    ⟨.free (i := Thr.main) (q := x.site) (c := first) (κ := fun _ => res) m, ⟨active, ⟨8, rfl⟩, rfl⟩,
      by change (p.ledger.next (.free 0 second)).admits _; rw [tab]; constructor <;> decide, rfl⟩
  have last := resume m .unit
  have hz : Offer 0 y (.sync 0 .finish) z :=
    ⟨.sync (.finish (q := y.site) (i := Thr.main) last (.inl ⟨_, rfl⟩)),
      by
        change RaceUB.Protocol.next k.world 0 .finish = some (mark k.world 0 .finished)
        dsimp only [f, g, j, k]
        rw [act]
        rfl, trivial, rfl⟩
  have ret := complete last (by rw [St.thr_dom_setTree, St.thr_dom_setTree, St.thr_dom_setTree, dom])
  refine ⟨z,
    .cons hf (.cons hg (.cons hj (.cons hk (.cons hr (.cons hx (.cons hy (.cons hz (.nil _)))))))), ret, ?_⟩
  change ((p.ledger.next (.free 0 second)).next (.free 0 first)).table = _
  rw [tab]; rfl
end LegacyCode

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs
