module

public import Silmaril.SSA.SimpleProfiles.Nominal.Packets
public import Silmaril.SSA.SimpleProfiles.Thms
import Silmaril.Proofs.SSA.SimpleProfiles.Nominal.Execution
import Silmaril.Proofs.SSA.SimpleProfiles.Nominal.Views
import Silmaril.Proofs.SSA.SimpleProfiles.Nominal.Packets

/-! # Checked object views and compatibility with the scalar profiles -/

public section
namespace Silmaril.SSA.SimpleProfiles.Nominal

open SQLite.CallsABI (Model)
open SQLite.CallsABI.Nominal (Extent eraseArgs eraseRet wrapRet erase_wrap)

variable {s : Schema} {α W E : Type}

/-- The two lowering paths give identical SSA terms, including the
operation metadata. This holds under every binder and branch. -/
theorem viaVoid_eq {k : Kind} {ε : _root_.SSA.Eff} {Γ : List (TypeCode s)} {a : TypeCode s}
    (t : _root_.SSA.Tm (s.typed k) ε Γ a) : viaVoid t = eraseTerm t :=
  eq_of_heq ((cast_heq ..).trans (Proofs.SSA.SimpleProfiles.Nominal.lower_void t))

/-- Complete for metadata describing an actual cell of this schema. -/
theorem recoverCell_complete (ok : s.WF) (c : Cell s) :
    (s.recoverCell? c.ptr.tag c.place c.value.val c.value.val.erase c.off).isSome := by
  simp [Schema.recoverCell?, ok, c.ptr.known, c.value.property, c.layout]

theorem recover_source (os : Objects) (p : Ptr s) (ext : Extent) (addr : BitVec 64)
    (o : { o : Origin // o.valid os p ext addr })
    (ok : os.recover? p ext addr = some o) :
    os.origin p.tag addr = some o.val :=
  Proofs.SSA.SimpleProfiles.Nominal.recover_source os p ext addr o ok

theorem cell_member (c : Cell s) (os : Objects) (addr : BitVec 64) (live : c.live os addr) :
    ∃ o, os.origin c.ptr.tag addr = some o ∧ o.valid os c.ptr c.extent addr ∧
      (o.loc.member c.off).within os.live o.block
        ⟨byteCount c.value.val.erase, byteCount c.value.val.erase⟩ ∧
      (o.loc.member c.off).allocation = o.loc.allocation ∧
      ((o.loc.member c.off).pointer o.block c.ptr.tag).bits.toNat = addr.toNat + c.off :=
  Proofs.SSA.SimpleProfiles.Nominal.cell_member c os addr live

theorem first_identity (f : First s) (os : Objects) (addr : BitVec 64) (live : f.live os addr) :
    ∃ a b, os.origin f.parent.tag addr = some a ∧ os.origin f.child.tag addr = some b ∧
      a.valid os f.parent f.outer addr ∧ b.valid os f.child f.inner addr ∧
      b.loc.allocation = a.loc.allocation ∧ b.loc.offset = a.loc.offset ∧ b.block = a.block :=
  Proofs.SSA.SimpleProfiles.Nominal.first_identity f os addr live

theorem runMemory_forget (os : Objects) (g : Grants) (p : Tree (s.opaque .mem) α)
    (h : Heap) (result : α × Heap) (ok : runMemory os g p h = some result) :
    (forget p).runMem g h = some result :=
  Proofs.SSA.SimpleProfiles.Nominal.runMemory_forget os g p h result ok

/-- Sufficient metadata for every potential reply yields two-way equality,
including rejections for missing byte permissions. -/
theorem runMemory_eq (os : Objects) (g : Grants) (p : Tree (s.opaque .mem) α)
    (live : AllLive os p) (h : Heap) :
    runMemory os g p h = (forget p).runMem g h :=
  Proofs.SSA.SimpleProfiles.Nominal.runMemory_eq os g p live h

/-- Eliminate a reload through the same nominal cell in any continuation.
The store retains the shared metadata check, even on rejection. -/
theorem forward_cell (os : Objects) (g : Grants) (h : Heap) (c : Cell s) (p : BitVec 64)
    (v : c.value.val.erase.Val) (next : c.value.val.erase.Val → Tree (s.opaque .mem) α)
    (rd : Allowed g.reads c.value.val.erase p c.off) :
    runMemory os g (.ask (.write c) (p, v, ()) fun _ =>
      .ask (.read c) (p, ()) next) h =
    runMemory os g (.ask (.write c) (p, v, ()) fun _ => next v) h :=
  Proofs.SSA.SimpleProfiles.Nominal.forward_cell os g h c p v next rd

theorem runHelpers_forget (os : W → Objects) (m : Model W E) (p : Tree (s.opaque .calls) α)
    (w : W) (tr : List E) (r : α) (w' : W) (ok : runHelpers os m p w tr r w') :
    (forget p).runCalls m w tr r w' :=
  Proofs.SSA.SimpleProfiles.Nominal.runHelpers_forget os m p w tr r w' ok

theorem checked_frame (os : Objects) (g : Grants) (p : Tree (s.opaque .mem) α)
    (h h' : Heap) (a : α) (ok : runMemory os g p h = some (a, h'))
    (i : Nat) (outside : ∀ region ∈ g.writes, ¬region.contains i) : h' i = h i :=
  runMem_frame g (forget p) h h' a (runMemory_forget os g p h (a, h') ok) i outside

theorem erase_pure {ε : _root_.SSA.Eff} (p : Program s .pure ε) (args : s.spec.self.sig.Args) :
    eraseRet _ (p.pureResult args) = (forget (p.tree (eraseArgs _ args))).value :=
  erase_wrap _ _

/-- Lower the typed interface without discarding any of the object checks. -/
theorem erase_memory {ε : _root_.SSA.Eff} (p : Program s .mem ε)
    (os : Objects) (g : Grants) (args : s.spec.self.sig.Args) (h : Heap) :
    (p.memoryResult os g args h).map (fun (v, h') => (eraseRet _ v, h')) =
      runMemory os g (p.tree (eraseArgs _ args)) h := by
  unfold Program.memoryResult
  cases runMemory os g (p.tree (eraseArgs _ args)) h <;> simp
  erw [erase_wrap]

theorem erase_helper {ε : _root_.SSA.Eff} (p : Program s .calls ε)
    (os : W → Objects) (m : Model W E) (args : s.spec.self.sig.Args)
    (w : W) (tr : List E) (v : s.spec.self.sig.erase.Ret) (w' : W) :
    p.helperResult os m args w tr (wrapRet _ v) w' ↔
      runHelpers os m (p.tree (eraseArgs _ args)) w tr v w' := by
  erw [Program.helperResult, erase_wrap]

theorem version_plain : forget (versionProgram.tree ()) = sqlite3_libversion_number := rfl

theorem file_plain (p out : BitVec 64) :
    forget (fileProgram.tree (p, out, ())) = memjrnlFileSize p out := rfl

theorem enter_plain (p : BitVec 64) :
    forget (enterProgram.tree (p, ())) = pthreadMutexEnter p := rfl

theorem enter_checked (os : W → Objects) (m : Model W E) (p : BitVec 64)
    (w : W) (tr : List E) (w' : W) :
    runHelpers os m (enterProgram.tree (p, ())) w tr () w' ↔
      mutex.live (os w) p ∧ ∃ rc, SQLite.CallsABI.lockSite.call m (p, ()) w tr rc w' :=
  and_congr_right (fun _ => enter_effects m p w tr w')

theorem length_shape (p : BitVec 64) :
    lengthProgram.tree (p, ()) =
      if p = 0#64 then Tree.done 0#32
      else Tree.ask (d := length.opaque .mem) (Op.read nChar) (p, ()) Tree.done :=
  Proofs.SSA.SimpleProfiles.Nominal.length_shape p

theorem length_plain (p : BitVec 64) :
    forget (lengthProgram.tree (p, ())) = sqlite3_str_length p := by
  rw [length_shape, sqlite3_str_length]
  by_cases h : p = 0#64 <;> simp [h] <;> rfl

theorem length_checked (os : Objects) (g : Grants) (h : Heap) (p : BitVec 64)
    (valid : p ≠ 0#64 → nChar.live os p) :
    runMemory os g (lengthProgram.tree (p, ())) h = (sqlite3_str_length p).runMem g h := by
  rw [← length_plain]; apply runMemory_eq; rw [length_shape]
  split <;> first | exact trivial | exact ⟨valid (by assumption), fun _ => trivial⟩

theorem file_checked (os : Objects) (g : Grants) (h : Heap) (p out : BitVec 64)
    (rd : endpoint.live os p) (wr : sizeOut.live os out) :
    runMemory os g (fileProgram.tree (p, out, ())) h = (memjrnlFileSize p out).runMem g h := by
  rw [← file_plain]; apply runMemory_eq
  exact ⟨rd, fun _ => ⟨wr, trivial⟩⟩

open SQLite.CallsABI.Nominal (PtrSpec PtrContext DataPtr pointer_roundtrip)

/-- Recovery through the shared checker retains the descriptor, provenance,
address space, span and access obligations. -/
theorem packetOrigin_checked (ctx : PtrContext Nat) (expected : PtrSpec)
    (p : DataPtr Nat "void") (o : Origin) (ok : packetOrigin? s ctx expected p = some o) :
    p.metadata = expected ∧ p.origin = some o.loc ∧ o.tag = expected.tag ∧
      o.space = expected.space ∧ o.capacity = expected.extent.size ∧
      ctx.fits expected p.bits o.loc o.block :=
  Proofs.SSA.SimpleProfiles.Nominal.packetOrigin_checked s ctx expected p o ok

/-- Lower a valid typed string through the void packet checker. Both
the null branch and denial of the separate byte grant are preserved. -/
theorem lengthPacket_eq (ctx : PtrContext Nat) (p : DataPtr Nat lengthSpec.tag)
    (ok : p.valid length.locals ctx lengthSpec) (g : Grants) (h : Heap) :
    lengthPacket ctx p.voidPtr g h = (sqlite3_str_length p.bits).runMem g h := by
  rw [lengthPacket, pointer_roundtrip _ _ _ p ok]
  exact length_checked _ _ _ _ (Proofs.SSA.SimpleProfiles.Nominal.lengthPacket_live ctx p ok)

end Silmaril.SSA.SimpleProfiles.Nominal
