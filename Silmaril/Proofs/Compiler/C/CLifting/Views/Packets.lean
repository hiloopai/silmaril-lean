module

public import Silmaril.Compiler.C.CLifting.Views.Packets

public section
namespace Silmaril.Proofs.Compiler.C.CLifting.Views

open Silmaril.Compiler.C.CLifting Silmaril.Compiler.C.CLifting.Views
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI.Nominal
  (DataPtr PtrContext PtrSpec reconstruct? pointer_spec pointer_roundtrip reconstruct_spec)
open Silmaril.SSA.SQLite.CallsABI.Nominal renaming Dialect → LocalDialect

variable {ctx : PtrContext Nat} {a b : PtrSpec}

theorem pair_spec {d e : LocalDialect} (p : DataPtr Nat "void") (metadata : PtrSpec)
    (x : Valid d ctx a) (y : Valid e ctx b) :
    pair? d e ctx a b p metadata = some (x, y) ↔
      a.space = b.space ∧ x.val.voidPtr = p ∧ y.val.voidPtr = atBase p metadata := by
  by_cases h : a.space = b.space
  · simp [pair?, h, Option.bind_eq_some_iff, reconstruct_spec]
  · simp [pair?, h]

private theorem left (s : Nominal.Schema) (p q : DataPtr Nat "void") :
    (objects s ctx a b p q).origin a.tag p.bits = Nominal.packetOrigin? s ctx a p := by
  simp [objects, Nominal.Objects.fromPackets]

private theorem right (s : Nominal.Schema) (p q : DataPtr Nat "void") (ne : b.tag ≠ a.tag) :
    (objects s ctx a b p q).origin b.tag q.bits = Nominal.packetOrigin? s ctx b q := by
  simp [objects, Nominal.Objects.fromPackets, ne]

private theorem recovered {s : Nominal.Schema} (p : Valid s.locals ctx a)
    (nonnull : a.nullable = false) (native : a.space = 0)
    (os : Nominal.Objects) (t : Nominal.Ptr s) (tag : t.tag = a.tag)
    (key : os.origin a.tag p.val.bits = Nominal.packetOrigin? s ctx a p.val.voidPtr)
    (live : os.live = ctx.live 0) :
    ∃ o, os.recover? t a.extent p.val.bits = some o ∧ p.val.origin = some o.val.loc := by
  obtain ⟨wf, _, null | ⟨x, block, px, fits⟩⟩ := (pointer_spec ..).mp p.property
  · simp [nonnull] at null
  have nz : p.val.bits ≠ 0#64 := by
    have pos := fits.1.2.1
    have eq := fits.2.1
    intro z
    rw [z] at eq
    change 0 = block.base + x.offset at eq
    omega
  let o : Nominal.Origin := ⟨a.tag, a.space, x, block, a.extent.size⟩
  have present : os.origin t.tag p.val.bits = some o := by
    rw [tag, key]
    simp [Nominal.packetOrigin?, pointer_roundtrip _ _ _ _ p.property, px, fits.1.1, o]
  have within : x.within os.live block a.extent := by rw [live, ← native]; exact fits.1
  have valid : o.valid os t a.extent p.val.bits :=
    ⟨tag.symm, native, nz, ⟨wf.2.2.1, Nat.le_refl _⟩, fits.2.1.symm, within⟩
  exact ⟨⟨o, valid⟩, by simp [Nominal.Objects.recover?, present, valid], px⟩

theorem file_live (j : Valid Nominal.fileSize.locals ctx journalSpec)
    (y : Valid Nominal.fileSize.locals ctx outputSpec) :
    let os := objects Nominal.fileSize ctx journalSpec outputSpec j.val.voidPtr y.val.voidPtr
    Nominal.endpoint.live os j.val.bits ∧ Nominal.sizeOut.live os y.val.bits := by
  let os := objects Nominal.fileSize ctx journalSpec outputSpec j.val.voidPtr y.val.voidPtr
  obtain ⟨o, key, _⟩ := recovered j rfl rfl os Nominal.endpoint.ptr rfl (left ..) rfl
  obtain ⟨t, dest, _⟩ := recovered y rfl rfl os Nominal.sizeOut.ptr rfl
    (right _ _ _ (by decide +kernel)) rfl
  change Nominal.endpoint.live os _ = true ∧ Nominal.sizeOut.live os _ = true
  unfold Nominal.Cell.live
  change os.recover? _ Nominal.endpoint.extent _ = _ at key
  change os.recover? _ Nominal.sizeOut.extent _ = _ at dest
  rw [key, dest]
  change decide (journalSpec.extent.contains ⟨8, 8⟩ 24) = true ∧ decide (outputSpec.extent.contains ⟨8, 8⟩ 0) = true
  decide +kernel

theorem mutex_live (p : Valid Nominal.enter.locals ctx mutexSpec)
    (f : Valid Nominal.enter.locals ctx lockSpec) (bits : f.val.bits = p.val.bits)
    (origin : f.val.origin = p.val.origin) :
    Nominal.mutex.live (objects Nominal.enter ctx mutexSpec lockSpec p.val.voidPtr f.val.voidPtr)
      p.val.bits := by
  let os := objects Nominal.enter ctx mutexSpec lockSpec p.val.voidPtr f.val.voidPtr
  obtain ⟨x, hx, ox⟩ := recovered p rfl rfl os Nominal.mutex.parent rfl (left ..) rfl
  have child := recovered f rfl rfl os Nominal.mutex.child rfl (right _ _ _ (by decide +kernel)) rfl
  rw [bits] at child
  obtain ⟨y, hy, oy⟩ := child
  have same := Option.some.inj (ox.symm.trans (origin.symm.trans oy))
  change Nominal.mutex.live os p.val.bits = true
  unfold Nominal.First.live
  change os.recover? _ Nominal.mutex.outer _ = _ at hx
  change os.recover? _ Nominal.mutex.inner _ = _ at hy
  rw [hx, hy]
  simp [same]

open Silmaril.SSA.SQLite
open Silmaril.SSA.SQLite.CallsABI (Model)

theorem bounds {d : LocalDialect} (p : Valid d ctx a) (live : a.nullable = false ∨ p.val.bits ≠ 0#64) :
    0 < p.val.bits.toNat ∧ p.val.bits.toNat + a.extent.size ≤ 2^64 ∧
    a.extent.align ∣ p.val.bits.toNat := by
  obtain ⟨_, _, null | ⟨x, block, _, fits⟩⟩ := (pointer_spec ..).mp p.property
  · simp [null.2.1, null.2.2] at live
  rw [fits.2.1]
  obtain ⟨_, pos, limit, end_, align⟩ := fits.1
  refine ⟨?_, ?_, align⟩ <;> unfold Silmaril.SSA.SQLite.CallsABI.Nominal.Location.address <;> omega

theorem ready {d : LocalDialect} (p : Valid d ctx a) (live : a.nullable = false ∨ p.val.bits ≠ 0#64)
    (align : a.extent.align = 8) (t : Silmaril.SSA.SQLite.CallsABI.Ty) (off : Nat)
    (fits : off + byteCount t ≤ a.extent.size) (small : off < 2^63) (aligned : 8 ∣ off) :
    LLVMLifting.Ready ⟨p.val.bits.toNat, a.extent.size⟩ t p.val.bits off .eight := by
  obtain ⟨pos, limit, base⟩ := bounds p live
  rw [align] at base
  have nonzero : 0 < byteCount t := by cases t <;> decide
  have rem := Nat.mod_eq_zero_of_dvd (Nat.dvd_add base aligned)
  unfold LLVMLifting.Ready LLVMLifting.Inbounds LLVMLifting.Fits Silmaril.SSA.SimpleProfiles.Span.covers
  dsimp only [LLVMLifting.Alignment.bytes]
  omega

theorem mutex_address (p : Valid Nominal.enter.locals ctx mutexSpec) : MutexAddress p.val.bits := by
  obtain ⟨pos, bound, align⟩ := bounds p (.inl rfl)
  exact ⟨fun e => by rw [e] at pos; contradiction, Nat.mod_eq_zero_of_dvd align, bound⟩

theorem size_eq (f : Valid size ctx fileSpec) (j : Valid Nominal.fileSize.locals ctx journalSpec)
    (y : Valid Nominal.fileSize.locals ctx outputSpec)
    (bits : j.val.bits = f.val.bits) (origin : j.val.origin = f.val.origin) (g : Grants) (h : Heap) :
    sizePacket ctx f.val.voidPtr j.val.metadata y.val.voidPtr g h =
      (memjrnlFileSize f.val.bits y.val.bits).runMem g h := by
  have pair := (pair_spec f.val.voidPtr j.val.metadata f j).mpr
    ⟨rfl, rfl, by simp [atBase, DataPtr.voidPtr, bits, origin]⟩
  unfold sizePacket
  rw [pair, pointer_roundtrip _ _ _ _ y.property]
  obtain ⟨rd, wr⟩ := file_live j y
  rw [← bits]
  exact Nominal.file_checked _ _ _ _ _ rd wr

theorem enter_eq {W E : Type} (world : W → PtrContext Nat) (m : Model W E) (w w' : W) (tr : List E)
    (p : Valid Nominal.enter.locals (world w) mutexSpec) (f : Valid Nominal.enter.locals (world w) lockSpec)
    (bits : f.val.bits = p.val.bits) (origin : f.val.origin = p.val.origin) :
    enterPacket world m p.val.voidPtr f.val.metadata w tr () w' ↔
      (pthreadMutexEnter p.val.bits).runCalls m w tr () w' := by
  have pair := (pair_spec p.val.voidPtr f.val.metadata p f).mpr
    ⟨rfl, rfl, by simp [atBase, DataPtr.voidPtr, bits, origin]⟩
  simp only [enterPacket, pair]
  rw [Nominal.enter_checked, enter_effects]
  exact and_iff_right (mutex_live p f bits origin)

end Silmaril.Proofs.Compiler.C.CLifting.Views
