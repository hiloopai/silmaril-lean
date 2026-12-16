module

public import Silmaril.SSA.SimpleProfiles.Nominal.SQLite
public import Silmaril.SSA.SimpleProfiles.Memory

/-! # Proofs for the annotated SQLite SSA profiles -/

public section
namespace Silmaril.Proofs.SSA.SimpleProfiles.Nominal

open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SimpleProfiles.Nominal
open Silmaril.SSA.SQLite.CallsABI (Model)
open Silmaril.SSA.SQLite.CallsABI.Nominal (Extent)

variable {s : Schema} {α W E : Type}

theorem recover_source (os : Objects) (p : Ptr s) (ext : Extent) (addr : BitVec 64)
    (o : { o : Origin // o.valid os p ext addr })
    (ok : os.recover? p ext addr = some o) :
    os.origin p.tag addr = some o.val := by
  unfold Objects.recover? at ok
  cases e : os.origin p.tag addr with
  | none => simp [e] at ok
  | some src =>
    simp [e] at ok
    obtain ⟨_, rfl⟩ := ok
    rfl

theorem cell_member (c : Cell s) (os : Objects) (addr : BitVec 64) (live : c.live os addr) :
    ∃ o, os.origin c.ptr.tag addr = some o ∧ o.valid os c.ptr c.extent addr ∧
      (o.loc.member c.off).within os.live o.block
        ⟨byteCount c.value.val.erase, byteCount c.value.val.erase⟩ ∧
      (o.loc.member c.off).allocation = o.loc.allocation ∧
      ((o.loc.member c.off).pointer o.block c.ptr.tag).bits.toNat = addr.toNat + c.off := by
  simp only [Cell.live, Bool.and_eq_true, decide_eq_true_eq] at live
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp live.1
  refine ⟨o.val, recover_source os c.ptr _ _ o ho, o.property, ?_⟩
  have hp := Silmaril.SSA.SQLite.CallsABI.Nominal.member_within c.ptr.tag
    o.property.2.2.2.2.2 live.2
  rwa [o.property.2.2.2.2.1] at hp

theorem first_identity (f : First s) (os : Objects) (addr : BitVec 64) (live : f.live os addr) :
    ∃ a b, os.origin f.parent.tag addr = some a ∧ os.origin f.child.tag addr = some b ∧
      a.valid os f.parent f.outer addr ∧ b.valid os f.child f.inner addr ∧
      b.loc.allocation = a.loc.allocation ∧ b.loc.offset = a.loc.offset ∧ b.block = a.block := by
  unfold First.live at live
  split at live
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, beq_iff_eq] at live
    refine ⟨a.val, b.val, recover_source os _ _ _ a ha, recover_source os _ _ _ b hb,
      a.property, b.property, live.1.symm, live.2.symm, ?_⟩
    have same := b.property.2.2.2.2.2.1
    rw [← live.1, a.property.2.2.2.2.2.1] at same
    exact Option.some.inj same.symm
  · cases live

theorem runMemory_forget (os : Objects) (g : Grants) (p : Tree (s.opaque .mem) α)
    (h : Heap) (result : α × Heap) (ok : runMemory os g p h = some result) :
    (forget p).runMem g h = some result := by
  induction p generalizing h with
  | done => exact ok
  | ask op args next ih =>
    cases op with
    | read c =>
      obtain ⟨ptr, ⟨⟩⟩ := args
      simp only [runMemory] at ok
      split at ok
      · change ((readField _ _ _).bind (fun r => forget (next r))).runMem g h = _
        erw [runMem_bind]
        obtain ⟨⟨v, mid⟩, read, rest⟩ := Option.bind_eq_some_iff.mp ok
        erw [read]
        exact ih v mid rest
      · cases ok
    | write c =>
      obtain ⟨ptr, v, ⟨⟩⟩ := args
      simp only [runMemory] at ok
      split at ok
      · change ((writeField _ _ _ _).bind (fun r => forget (next r))).runMem g h = _
        erw [runMem_bind]
        obtain ⟨⟨⟨⟩, mid⟩, write, rest⟩ := Option.bind_eq_some_iff.mp ok
        erw [write]
        exact ih () mid rest
      · cases ok

theorem runMemory_eq (os : Objects) (g : Grants) (p : Tree (s.opaque .mem) α)
    (live : AllLive os p) (h : Heap) :
    runMemory os g p h = (forget p).runMem g h := by
  induction p generalizing h with
  | done => rfl
  | ask op args next ih =>
    cases op with
    | read c =>
      obtain ⟨ptr, ⟨⟩⟩ := args
      change _ = ((readField _ _ _).bind (fun r => forget (next r))).runMem g h
      erw [runMem_bind]
      simp only [AllLive] at live
      simp only [runMemory, live.1, ↓reduceIte]
      congr 1
      funext ⟨r, mid⟩
      exact ih r (live.2 r) mid
    | write c =>
      obtain ⟨ptr, v, ⟨⟩⟩ := args
      change _ = ((writeField _ _ _ _).bind (fun r => forget (next r))).runMem g h
      erw [runMem_bind]
      simp only [AllLive] at live
      simp only [runMemory, live.1, ↓reduceIte]
      congr 1
      funext ⟨⟨⟩, mid⟩
      exact ih () live.2 mid

theorem forward_cell (os : Objects) (g : Grants) (h : Heap) (c : Cell s) (p : BitVec 64)
    (v : c.value.val.erase.Val) (next : c.value.val.erase.Val → Tree (s.opaque .mem) α)
    (rd : Allowed g.reads c.value.val.erase p c.off) :
    runMemory os g (.ask (.write c) (p, v, ()) fun _ =>
      .ask (.read c) (p, ()) next) h =
    runMemory os g (.ask (.write c) (p, v, ()) fun _ => next v) h := by
  simp only [runMemory, readField, writeField, Tree.runMem]
  by_cases ok : c.live os p
  · by_cases wr : Allowed g.writes c.value.val.erase p c.off <;>
      simp [ok, rd, wr, load_store_self]
  · simp [ok]

theorem runHelpers_forget (os : W → Objects) (m : Model W E) (p : Tree (s.opaque .calls) α)
    (w : W) (tr : List E) (r : α) (w' : W) (ok : runHelpers os m p w tr r w') :
    (forget p).runCalls m w tr r w' := by
  induction p generalizing w tr with
  | done => exact ok
  | ask op args next ih =>
    cases op with
    | first f => exact ih args.1 w tr ok.2
    | invoke site =>
      obtain ⟨pre, mid, v, post, call, rest, order⟩ := ok
      exact ⟨pre, mid, v, post, call, ih v mid post rest, order⟩

theorem length_shape (p : BitVec 64) :
    lengthProgram.tree (p, ()) =
      if p = 0#64 then Tree.done 0#32
      else Tree.ask (d := length.opaque .mem) (Op.read nChar) (p, ()) Tree.done := by
  let d := length.opaque .mem
  let term : _root_.SSA.Tm d.ssa .imp [.base .ptr] (.base .i32) :=
    .case (.pop (S := d.ssa) PureOp.isNull (.var .z))
      (literal .i32 0#32)
      (.eop (S := d.ssa) (Op.read nChar) (.pair (.var (.s .z)) .unit))
  change (denote term ⟨trivial, trivial, trivial, trivial⟩ (p, ())).bind Tree.done = _
  by_cases h : p = 0#64 <;> simp [term, denote, lookup, Tree.bind, PureOp.eval, h] <;> rfl

end Silmaril.Proofs.SSA.SimpleProfiles.Nominal
