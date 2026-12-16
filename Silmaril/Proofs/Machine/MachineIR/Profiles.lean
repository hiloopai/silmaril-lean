module

public import Silmaril.Machine.MachineIR.Profiles.Defs
public import Silmaril.Machine.MachineIR.Profiles.Imports
public import Silmaril.Machine.MachineIR.Leaves.Thms
public import Silmaril.SSA.SimpleProfiles.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR.Profiles
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.Profiles
open Silmaril.X86 (Word Byte)
open Silmaril.Process (Memory)
open Silmaril.SSA
open Silmaril.SSA.SQLite.CallsABI renaming Ty → Scalar
open Silmaril.SSA.SQLite.CallsABI (Site Env lockSite)

private theorem decode_bytes (bs : List Byte) :
    KBytes.leVal (bs.map UInt8.ofBitVec) = X86.Ext.leValue bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, KBytes.leVal, X86.Ext.leValue, ih]; rfl

private theorem read_bytes {m : Memory} {a n : Nat} {bs : List Byte}
    (h : m.readBytes a n = some bs) :
    SimpleProfiles.bytes (heap m) ⟨a, n⟩ = bs.map UInt8.ofBitVec := by
  have len := Memory.readWith_length h
  unfold SimpleProfiles.bytes
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  have get := Memory.readWith_get h i (by simpa only [List.length_map] using hj)
  simp only [List.getElem_map, List.getElem_range, heap, get, Option.getD_some]

theorem load_scalar (ty : Scalar) {m : Memory} {addr v : Word}
    (h : X86.Ext.loadN m addr (SimpleProfiles.byteCount ty) = some v) :
    SimpleProfiles.load (heap m) ty addr.toNat = v.setWidth ty.width := by
  simp only [X86.Ext.loadN, Option.map_eq_some_iff] at h
  obtain ⟨bs, read, rfl⟩ := h
  rw [SimpleProfiles.load, read_bytes read, decode_bytes]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [Nat.mod_mod_of_dvd _ (by cases ty <;> decide)]

private theorem encode_bytes (v : Word) :
    (X86.Ext.leBytes v 8).map UInt8.ofBitVec = KBytes.unpack 8 v.toNat := by
  have h := KBytes.unpack_leVal ((X86.Ext.leBytes v 8).map UInt8.ofBitVec)
  rw [List.length_map, X86.Ext.length_leBytes, decode_bytes, X86.Ext.leValue_leBytes,
    Nat.mod_eq_of_lt v.isLt] at h
  exact h.symm

theorem store_word {m m' : Memory} {a : Nat} {v : Word}
    (stored : X86.Ext.Stored m m' a (X86.Ext.leBytes v 8)) :
    heap m' = SimpleProfiles.store (heap m) .i64 a v := by
  funext i
  unfold SimpleProfiles.store
  split
  · rename_i inside
    change a ≤ i ∧ i < a + 8 at inside
    have h : i - a < (X86.Ext.leBytes v 8).length := by rw [X86.Ext.length_leBytes]; omega
    have get := stored.installed (i - a) h
    rw [show a + (i - a) = i by omega] at get
    change heap m' i = (KBytes.unpack 8 v.toNat)[i - a]?.getD 0
    simp only [heap, get, ← encode_bytes, List.getElem?_map, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some]
  · rename_i outside
    change ¬(a ≤ i ∧ i < a + 8) at outside
    rw [heap, stored.frame.2 i (by rw [X86.Ext.length_leBytes]; omega)]
    rfl

private theorem field_address {p : Word} {ty : Scalar} {gs : List SimpleProfiles.Span}
    (h : SimpleProfiles.Allowed gs ty p 24) : (p + 24).toNat = p.toNat + 24 := by
  have bound := h.2.1
  have pos : 0 < SimpleProfiles.byteCount ty := by cases ty <;> decide
  rw [BitVec.toNat_add]
  change (p.toNat + 24) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega)]

theorem version_profile (s : State) {pc : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.versionTable))
    (slot : Leaves.saved s = some pc) :
    ∃ t, Leaves.Returns s t 2 pc 3054001 ∧ t.memory = s.memory ∧
      (SimpleProfiles.versionBody.tree ()).value = (t.cpu.core.read .rax).setWidth 32 := by
  obtain ⟨t, ret, mem⟩ := Leaves.version_returns s code slot
  refine ⟨t, ret, mem, ?_⟩
  rw [ret.2.2.2.1, SimpleProfiles.version_tree]
  rfl

theorem length_profile (s : State) (g : SimpleProfiles.Grants) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Machine.MachineIR.SQLite.lengthTest))
    (slot : Leaves.saved s = some pc) (read : Leaves.lengthResult s = some v)
    (grant : s.cpu.core.read .rdi ≠ 0 → SimpleProfiles.Allowed g.reads .i32 (s.cpu.core.read .rdi) 24) :
    ∃ t, Leaves.Returns s t (Leaves.lengthSteps s) pc v ∧ t.memory = s.memory ∧
      (SimpleProfiles.lengthBody.tree (s.cpu.core.read .rdi, ())).runMem g (heap s.memory) =
        some ((t.cpu.core.read .rax).setWidth 32, heap t.memory) := by
  obtain ⟨t, ret, mem⟩ := Leaves.length_returns s code slot read
  refine ⟨t, ret, mem, ?_⟩
  rw [ret.2.2.2.1, mem, SimpleProfiles.length_tree]
  by_cases hz : s.cpu.core.read .rdi = 0
  · simp only [Leaves.lengthResult, hz, ↓reduceIte, Option.some.injEq] at read
    rw [← read, hz]
    rfl
  · have allowed := grant hz
    simp only [Leaves.lengthResult, hz, ↓reduceIte, Option.map_eq_some_iff] at read
    obtain ⟨x, read, rfl⟩ := read
    have val := load_scalar .i32 read
    rw [field_address allowed] at val
    erw [SimpleProfiles.length_nonnull g _ _ hz, ite_eq_left allowed, val]
    simp [Machine.Region.X86.SqliteStrLength.zeroExtendLength, Scalar.width]
    rfl

theorem size_profile (s : State) (g : SimpleProfiles.Grants) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.sizeTable))
    (slot : Leaves.saved s = some pc) (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v)
    (write : s.memory.Permitted .write (s.cpu.core.read .rsi).toNat 8)
    (text : Leaves.protectedSpan (s.cpu.core.read .rsi) s.cpu.core.rip 10)
    (stack : Leaves.protectedSpan (s.cpu.core.read .rsi) (s.cpu.core.read .rsp) 8)
    (rd : SimpleProfiles.Allowed g.reads .i64 (s.cpu.core.read .rdi) 24)
    (wr : SimpleProfiles.Allowed g.writes .i64 (s.cpu.core.read .rsi) 0) :
    ∃ t, Leaves.Returns s t 4 pc 0 ∧
      X86.Ext.Stored s.memory t.memory (s.cpu.core.read .rsi).toNat (X86.Ext.leBytes v 8) ∧
      (SimpleProfiles.fileSizeBody.tree (s.cpu.core.read .rdi, s.cpu.core.read .rsi, ())).runMem g
        (heap s.memory) = some ((t.cpu.core.read .rax).setWidth 32, heap t.memory) := by
  obtain ⟨t, ret, mem⟩ := Leaves.size_returns s code slot read write text stack
  refine ⟨t, ret, mem, ?_⟩
  rw [ret.2.2.2.1, store_word mem, SimpleProfiles.fileSize_tree]
  have val := load_scalar .i64 read
  rw [field_address rd] at val
  erw [SimpleProfiles.fileSize_run, ite_eq_left ⟨rd, wr⟩, val]
  rfl

theorem site_iff {env : Env} (site : Site env) (args : site.decl.sig.Args) (res : site.decl.sig.Ret)
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (before after : Boundary) (sym : External.Symbol) (who : Nat) (ev : External.Event) :
    site.call (monitor resolve hidden handle) args before [(sym, who, ev)] res after ↔
      site.decl = prototype sym ∧
      readArgs before.2 site.decl.sig.params X86.sysv64.intArgRegs = some args ∧
      res = readReply after.2 site.decl.sig.result ∧
      External.Lift resolve (hidden before.2) handle before.1 before.2 after.2 sym who ev after.1 := by
  constructor
  · rintro ⟨h, sym', who', ev', hd, tr, ret, lift⟩
    cases List.cons.inj tr |>.1
    exact ⟨hd, h, ret, lift⟩
  · rintro ⟨hd, h, ret, lift⟩
    exact ⟨h, sym, who, ev, hd, rfl, ret, lift⟩

theorem enter_profile (bias : Word) (s : State)
    (pc : s.cpu.core.rip = bias + 0x15590)
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip Machine.MachineIR.SQLite.mutexEnter.bytes)
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (w : External.World) (after : Boundary) (who : Nat) (ev : External.Event) :
    X86.Str9FsXN.step s.legacy = some (atLock bias s).legacy ∧
      ((SimpleProfiles.enterBody.tree (s.cpu.core.read .rdi, ())).runCalls
        (monitor resolve hidden handle) (w, atLock bias s) [(.lock, who, ev)] () after ↔
        External.Lift resolve (hidden (atLock bias s)) handle w (atLock bias s) after.2
          .lock who ev after.1) := by
  refine ⟨Machine.MachineIR.SQLite.mutexEnter_fetched bias s pc code, ?_⟩
  rw [SimpleProfiles.enter_tree]
  refine (SimpleProfiles.enter_effects (monitor resolve hidden handle) (s.cpu.core.read .rdi)
    (w, atLock bias s) [(.lock, who, ev)] after).trans ?_
  constructor
  · rintro ⟨r, h⟩
    exact ((site_iff ..).mp h).2.2.2
  · intro h
    refine ⟨readReply after.2 lockSite.decl.sig.result, (site_iff ..).mpr ⟨rfl, ?_, rfl, h⟩⟩
    simp [atLock, lockSite, Silmaril.SSA.SQLite.CallsABI.pthreadMutexLock, X86.sysv64, readArgs,
      Scalar.width, X86.State.read]
    rfl

end Silmaril.Proofs.Machine.MachineIR.Profiles
