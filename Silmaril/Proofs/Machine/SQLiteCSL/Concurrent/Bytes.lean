module

public import Silmaril.Machine.SQLiteCSL.Concurrent.Defs

public section
namespace Silmaril.Proofs.Machine.SQLiteCSL.Concurrent

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Machine.SQLiteCSL
open Silmaril.Machine.SQLiteCSL.Buffer
open Silmaril.Machine.SQLiteCSL.Mixed
open Silmaril.Machine.SQLiteCSL.Clients
open Silmaril.Machine.SQLiteCSL.Concurrent
open Silmaril.SSA.RangeCSL (Agrees slice whole Share)
open Silmaril.X86.MemoryModel.Tso (Mem)
open _root_.SSA.SepAlg (Join)
open _root_.SSA.Ref (Model ThrModel CAssn)
open _root_.SSA (LPart)
open Silmaril.SSA.RangeCSL (bytes assertion_star)
open scoped _root_.SSA.ProdAlg Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

variable {key t : Nat} {refs : ResourceMix.Tickets} {c : Bulk.Call}
  {s : State} {b : Box} {h f w : Bytes}

theorem mapped_allowed (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (mapped : Mapped b c) :
    Bulk.Allowed (Bulk.SC.checked (policy key t refs b s) b.heap.bytes) c := by
  have ok := allowed own dom
  have limit : (policy key t refs b s).limit = 2^64 := rfl
  refine ⟨?_, ?_, ok.nonalias, ok.access⟩
  · simpa only [Bulk.SC.checked, Bulk.Policy.valid, limit, min_self, mapped.1, Bool.and_true]
      using (show (policy key t refs b s).valid (policy key t refs b s).writable _ _ from ok.dst)
  · intro x hx
    simpa only [Bulk.SC.checked, Bulk.Policy.valid, limit, min_self, mapped.2 x hx, Bool.and_true]
      using (show (policy key t refs b s).valid (policy key t refs b s).readable _ _ from ok.src x hx)

theorem interleaved (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (mapped : Mapped b c) (o : RangeCSL.OwnsCall h c) (u : Mem) :
    RangeCSL.Interleaving.execution t c h b.heap.bytes u ↔
      RangeCSL.Interleaving.Same h (result b c).heap.bytes u := by
  let p (_ : Nat) (_ : Mem) := policy key t refs b s
  have guard := mapped_allowed own dom mapped
  have clean : Bulk.SC.execution t c b.heap.bytes (result b c).heap.bytes :=
    (Bulk.SC.execution_iff p _ _ _ _ guard).mpr ((Bulk.spec_ok ..).mpr ⟨guard, rfl, rfl⟩)
  have bound x (eq : c.op.source = some x) : x+c.count ≤ 2^64 := by
    obtain ⟨_, _, _, _, _, le, _⟩ := dom.src x eq
    exact le
  exact ⟨RangeCSL.Interleaving.compare_runs o bound clean, RangeCSL.Interleaving.include_clean clean⟩

theorem append_interleaved (own : s.owners key = some t) (a : Append) (hb : b.ready)
    (fast : a.fast b) (mapped : Mapped b a.cmd) {q : Share} {old src : Mem}
    (split : Join (slice whole a.dst.address a.count old) (slice q a.source.address a.count src) h)
    {u : Mem} (run : RangeCSL.Interleaving.execution t a.cmd h b.heap.bytes u) :
    ∀ j < a.count, u (a.dst.address+j) = b.heap.bytes (a.source.address+j) := by
  obtain ⟨dst, source⟩ := append_checked a hb fast
  obtain ⟨dom, o⟩ := memcpy_domain (refs := a.refs) dst source split
  have same := (interleaved own dom mapped o u).mp run
  intro j hj
  obtain ⟨v, hit⟩ := o.dst (a.dst.address+j) (by
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩)
  rw [← same _ (hit ▸ Option.some_ne_none _)]
  simp [result, Bulk.paint, Bulk.Op.input, Bulk.Input.get, hj]

theorem native_and_process (own : s.owners key = some t) (dom : Domain b.heap refs c)
    (o : RangeCSL.OwnsCall h c) (j : Join h f w) (hv : Agrees w b.heap.bytes)
    {S : Type} (bank : S → Set Bytes) :
    let p := policy key t refs b s
    let spec := RangeCSL.Concurrent.spec some p
    h ∈ spec.pre c h ∧ RangeCSL.after some c h ∈ spec.post c h (.ok c.dst) ∧
    (RangeCSL.Concurrent.machine some p).step ⟨.bulk,c⟩ w =
      some {_root_.SSA.Nom.Res.mk ∅ (Bulk.Outcome.ok c.dst, RangeCSL.after some c w)} ∧
    (RangeCSL.Process.call some p c).Triple bank {h}
      (fun r => {v | r = .ok c.dst ∧ v = RangeCSL.after some c h}) ∧
    Framed b c h f w (result b c) := by
  have ok := allowed own dom
  have pre : h ∈ (RangeCSL.Concurrent.spec some (policy key t refs b s)).pre c h := ⟨ok, o, rfl⟩
  obtain ⟨step, _, _, post, g, a⟩ := RangeCSL.Concurrent.realizes (port key refs) t (b.heap,s,()) pre j hv
  exact ⟨pre, post, step, RangeCSL.Process.triple some ok o bank, rfl, g, a⟩

theorem append_assertion {sig : _root_.SSA.Sig} {I : Model Nat sig Bytes}
    {Γ : _root_.SSA.Ctx sig} (T : ThrModel I) (F : CAssn T Γ) (γ : I.env Γ)
    (p : LPart Nat Bytes T.Fml) (own : s.owners key = some t)
    (a : Append) (hb : b.ready) (fast : a.fast b) (q : Share) (old src : Mem)
    (pre : p ∈ (((bytes T whole a.dst.address a.count old).star
      (bytes T q a.source.address a.count src)).star F).sat γ)
    (hv : Agrees p.1.1 b.heap.bytes) :
    let out := fun x => src (a.source.address + (x - a.dst.address))
    let p' := ((RangeCSL.after some a.cmd p.1.1, p.1.2), p.2)
    (port key a.refs).loop t a.cmd (b.heap,s,()) =
      some (.ok a.dst.address, (result b a.cmd).heap,s,()) ∧
    p' ∈ (((bytes T whole a.dst.address a.count out).star
      (bytes T q a.source.address a.count src)).star F).sat γ ∧
    Agrees p'.1.1 (result b a.cmd).heap.bytes := by
  unfold bytes at pre ⊢
  rw [← assertion_star] at pre
  obtain ⟨x, y, ⟨⟨_, _, rfl, rfl, split⟩, tok, obs⟩, hf, j⟩ := pre
  obtain ⟨dst, source⟩ := append_checked a hb fast
  obtain ⟨dom, o⟩ := memcpy_domain (refs := a.refs) dst source split
  obtain ⟨_, loop, _, frame, agree⟩ := execute own dom o j.1.1 hv
  refine ⟨loop, ?_, agree⟩
  rw [← assertion_star]
  exact ⟨((RangeCSL.after some a.cmd x.1.1, x.1.2), x.2), y,
    ⟨⟨_, _, rfl, rfl, (RangeCSL.memcpy some split).2.2⟩, tok, obs⟩,
    hf, ⟨frame,j.1.2⟩,j.2⟩

end Silmaril.Proofs.Machine.SQLiteCSL.Concurrent
