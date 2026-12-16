module

public import Silmaril.Compiler.C.CLifting.Views.Packets
import Silmaril.Proofs.Compiler.C.CLifting.Views.Packets

/-! C and LLVM observations for calls admitted in either pointer view.
The metadata supplies object checks, not initialization or byte grants. -/

public section
namespace Silmaril.Compiler.C.CLifting.Views

open Compile.C.Sem SSA.SimpleProfiles SSA.SQLite
open CallsABI (Model)
open CallsABI.Nominal (DataPtr PtrSpec PtrContext pointer_roundtrip)
open CallsABI.Nominal renaming Dialect → LocalDialect

variable {ctx : PtrContext Nat} {a b : PtrSpec} {d e : LocalDialect}

/-- Each component has a validity proof. The second shares the first
address space, allocation identity, offset and bits, even in the void view. -/
theorem pair_spec (p : DataPtr Nat "void") (metadata : PtrSpec)
    (x : Valid d ctx a) (y : Valid e ctx b) :
    pair? d e ctx a b p metadata = some (x, y) ↔
      a.space = b.space ∧ x.val.voidPtr = p ∧ y.val.voidPtr = atBase p metadata :=
  Proofs.Compiler.C.CLifting.Views.pair_spec p metadata x y

/-- Feed these two equalities to the size and mutex rewrites. -/
theorem pair_location {p : DataPtr Nat "void"} {metadata : PtrSpec}
    {x : Valid d ctx a} {y : Valid e ctx b}
    (ok : pair? d e ctx a b p metadata = some (x, y)) :
    y.val.bits = x.val.bits ∧ y.val.origin = x.val.origin := by
  obtain ⟨_, source, target⟩ := (pair_spec ..).mp ok
  rw [← source] at target
  exact ⟨congrArg DataPtr.bits target, congrArg DataPtr.origin target⟩

theorem size_eq (f : Valid size ctx fileSpec) (j : Valid Nominal.fileSize.locals ctx journalSpec)
    (y : Valid Nominal.fileSize.locals ctx outputSpec)
    (bits : j.val.bits = f.val.bits) (origin : j.val.origin = f.val.origin) (g : Grants) (h : Heap) :
    sizePacket ctx f.val.voidPtr j.val.metadata y.val.voidPtr g h =
      (fileSizeBody.tree (f.val.bits, y.val.bits, ())).runMem g h :=
  Proofs.Compiler.C.CLifting.Views.size_eq f j y bits origin g h

/-- The two memory profiles agree also when the separate byte grant fails. -/
theorem size_views (f : Valid size ctx fileSpec) (j : Valid Nominal.fileSize.locals ctx journalSpec)
    (y : Valid Nominal.fileSize.locals ctx outputSpec)
    (bits : j.val.bits = f.val.bits) (origin : j.val.origin = f.val.origin) (g : Grants) (h : Heap) :
    let os := objects Nominal.fileSize ctx journalSpec outputSpec j.val.voidPtr y.val.voidPtr
    (Nominal.fileProgram.memoryResult os g (j.val.value, y.val.value, ()) h).map
      (fun (v, h') => (CallsABI.Nominal.eraseRet _ v, h')) =
        sizePacket ctx f.val.voidPtr j.val.metadata y.val.voidPtr g h := by
  obtain ⟨rd, wr⟩ := Proofs.Compiler.C.CLifting.Views.file_live j y
  dsimp only; erw [Nominal.erase_memory, size_eq f j y bits origin, ← bits]
  exact Nominal.file_checked _ _ _ _ _ rd wr

theorem length_views (p : Valid length ctx Nominal.lengthSpec) (g : Grants) (h : Heap) :
    (Nominal.lengthProgram.memoryResult (Nominal.lengthObjects ctx p.val.voidPtr) g (p.val.value, ()) h).map
      (fun (v, h') => (CallsABI.Nominal.eraseRet _ v, h')) =
        Nominal.lengthPacket ctx p.val.voidPtr g h := by
  erw [Nominal.erase_memory, Nominal.lengthPacket, pointer_roundtrip _ _ _ _ p.property]
  rfl

/-- The C caller passes a file. Only after a checked conversion does
the SSA body take a journal. Their projected prototypes are identical. -/
theorem size_prototypes : size.body.self ≠ Nominal.fileSize.spec.self ∧
    size.body.voidPtr.self = Nominal.fileSize.spec.voidPtr.self := by decide +kernel

/-- Object spans discharging the LLVM and three-language bridge guards. -/
theorem length_ready (p : Valid length ctx Nominal.lengthSpec) (nz : p.val.bits ≠ 0#64) :
    LLVMLifting.Ready ⟨p.val.bits.toNat, 32⟩ .i32 p.val.bits 24 .eight :=
  Proofs.Compiler.C.CLifting.Views.ready p (.inr nz) rfl .i32 24 (by decide) (by decide) (by decide)

theorem journal_ready (j : Valid Nominal.fileSize.locals ctx journalSpec) :
    LLVMLifting.Ready ⟨j.val.bits.toNat, 80⟩ .i64 j.val.bits 24 .eight :=
  Proofs.Compiler.C.CLifting.Views.ready j (.inl rfl) rfl .i64 24 (by decide) (by decide) (by decide)

theorem output_ready (y : Valid Nominal.fileSize.locals ctx outputSpec) :
    LLVMLifting.Ready ⟨y.val.bits.toNat, 8⟩ .i64 y.val.bits 0 .eight :=
  Proofs.Compiler.C.CLifting.Views.ready y (.inl rfl) rfl .i64 0 (by decide) (by decide) (by decide)

theorem mutex_address (p : Valid Nominal.enter.locals ctx mutexSpec) : MutexAddress p.val.bits :=
  Proofs.Compiler.C.CLifting.Views.mutex_address p

variable {W E : Type}

theorem version_agrees (k : Nat) (env : C1.Env) :
    C2.callFn Query.version.prog (k+6) Query.version.sym [] env =
      .ok (.scalar (Nominal.versionProgram.pureResult ()).bits.toInt, env) := queryCall .version k env

theorem length_agrees (p : Valid length ctx Nominal.lengthSpec)
    (k : Nat) (env : C1.Env) (g : Grants) (h : Heap) (m : Model W E) (dst : Span)
    (agree : SameField env.mem g h p.val.bits 24) :
    ∃ v : BitVec 32, Nominal.lengthPacket ctx p.val.voidPtr g h = some (v, h) ∧
      LLVMLifting.Examples.sqlite3_str_length.body.eval ⟨p.val.bits.toNat, 32⟩ dst g h m (p.val.bits, ()) =
        some (v, h) ∧
      C2.callFn lengthProg (k+10) lengthSym [.scalar p.val.bits.toNat] env = .ok (.scalar v.toInt, env) := by
  erw [Nominal.lengthPacket_eq ctx p.val p.property, LLVMLifting.Examples.length_eval _ _ _ _ _ _ (length_ready p)]
  obtain ⟨v, run, c⟩ := lengthCall k env g h p.val.bits agree
  rw [length_tree] at run; exact ⟨v, run, run, c⟩

theorem size_agrees (f : Valid size ctx fileSpec) (j : Valid Nominal.fileSize.locals ctx journalSpec)
    (y : Valid Nominal.fileSize.locals ctx outputSpec)
    (bits : j.val.bits = f.val.bits) (origin : j.val.origin = f.val.origin)
    (k : Nat) (env : C1.Env) (g : Grants) (h : Heap) (m : Model W E)
    (ok : CopyReady env.mem g h f.val.bits y.val.bits) :
    let v := load h .i64 (f.val.bits.toNat + 24)
    let result := some (0#32, store h .i64 y.val.bits.toNat v)
    sizePacket ctx f.val.voidPtr j.val.metadata y.val.voidPtr g h = result ∧
      LLVMLifting.Examples.memjrnlFileSize.body.eval ⟨f.val.bits.toNat, 80⟩ ⟨y.val.bits.toNat, 8⟩ g h m
        (f.val.bits, y.val.bits, ()) = result ∧
      C2.callFn sizeProg (k+15) sizeSym [.scalar f.val.bits.toNat, .scalar y.val.bits.toNat] env =
        .ok (.scalar 0, copyResult env y.val.bits v) := by
  rw [size_eq f j y bits origin, LLVMLifting.Examples.fileSize_eval _ _ _ _ _ _ _ (bits ▸ journal_ready j) (output_ready y)]
  obtain ⟨run, c⟩ := sizeCall k env g h f.val.bits y.val.bits ok
  exact ⟨run, run, c⟩

theorem enter_eq (world : W → PtrContext Nat) (m : Model W E) (w w' : W) (tr : List E)
    (p : Valid Nominal.enter.locals (world w) mutexSpec) (f : Valid Nominal.enter.locals (world w) lockSpec)
    (bits : f.val.bits = p.val.bits) (origin : f.val.origin = p.val.origin) :
    enterPacket world m p.val.voidPtr f.val.metadata w tr () w' ↔
      (enterBody.tree (p.val.bits, ())).runCalls m w tr () w' :=
  Proofs.Compiler.C.CLifting.Views.enter_eq world m w w' tr p f bits origin

/-- The typed helper and checked void entry use the same pre-state
snapshot and preserve arbitrary handler traces and post-states. -/
theorem enter_views (world : W → PtrContext Nat) (m : Model W E) (w w' : W) (tr : List E)
    (p : Valid Nominal.enter.locals (world w) mutexSpec) (f : Valid Nominal.enter.locals (world w) lockSpec)
    (bits : f.val.bits = p.val.bits) (origin : f.val.origin = p.val.origin) :
    let os := fun before => objects Nominal.enter (world before) mutexSpec lockSpec p.val.voidPtr f.val.voidPtr
    Nominal.enterProgram.helperResult os m (p.val.value, ()) w tr () w' ↔
      enterPacket world m p.val.voidPtr f.val.metadata w tr () w' := by
  have checked := (pair_spec p.val.voidPtr f.val.metadata p f).2
    ⟨rfl, rfl, by simp [atBase, DataPtr.voidPtr, bits, origin]⟩
  simp only [enterPacket, checked]; rfl

theorem enter_agrees (c : LockWrapper mutexProg enterSym) (env : C1.Env)
    (world : W → PtrContext Nat) (m : Model W E) (w w' : W) (tr : List E)
    (p : Valid Nominal.enter.locals (world w) mutexSpec) (f : Valid Nominal.enter.locals (world w) lockSpec)
    (bits : f.val.bits = p.val.bits) (origin : f.val.origin = p.val.origin) :
    c.openCall m env p.val.bits w tr () w' ↔
      enterPacket world m p.val.voidPtr f.val.metadata w tr () w' := by
  rw [c.sound, enter_eq world m w w' tr p f bits origin]
  exact and_iff_right (mutex_address p)

end Silmaril.Compiler.C.CLifting.Views
