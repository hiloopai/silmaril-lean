module

public import Silmaril.SSA.SQLite.LLVMLifting.Views.Thms
public import Silmaril.SSA.SimpleProfiles.Nominal.Thms

public section
namespace Silmaril.Proofs.SSA.SQLite.LLVMLifting.Views

open Silmaril.SSA.SQLite
open Silmaril.SSA.SQLite.LLVMLifting
open Silmaril.SSA.SQLite.LLVMLifting.Views
open Silmaril.SSA.SimpleProfiles (byteCount)
open Silmaril.SSA.SimpleProfiles.Nominal (Schema Ptr Cell Origin Objects First nChar endpoint sizeOut mutex)
open CallsABI.Nominal (Dialect PtrContext PtrSpec DataPtr Extent Location Block)

variable {d : Dialect} {ctx : PtrContext Nat} {os : Objects} {ps : Pointers Nat}
variable {keys : List (String × BitVec 64)}
variable {spec : PtrSpec} {x : Location Nat} {block : Block} {p out : BitVec 64}

/-- Recover the same origin in the profile interpreter. -/
private theorem recover {s : Schema} (ptr : Ptr s) (ext : Extent)
    (shared : SharedObjects ctx os keys) (fits : ctx.fits spec p x block)
    (included : (spec.tag, p) ∈ keys)
    (space : spec.space = 0) (tag : spec.tag = ptr.tag) (size : spec.extent = ext)
    (valid : ext.valid) :
    ∃ o, os.recover? ptr ext p = some o ∧ o.val.loc = x := by
  obtain ⟨n, capacity, look⟩ := shared.2 _ _ _ _ included space fits
  rw [size] at capacity
  rw [tag] at look
  let o : Origin := ⟨ptr.tag, 0, x, block, n⟩
  have ok : o.valid os ptr ext p := by
    refine ⟨rfl, rfl, fits_nonzero fits, ⟨valid, capacity⟩, fits.2.1.symm, ?_⟩
    rw [shared.1, ← space, ← size]
    exact fits.1
  exact ⟨⟨o, ok⟩, by simp [Objects.recover?, look, o, ok], rfl⟩

private theorem cell_live {s : Schema} (c : Cell s)
    (shared : SharedObjects ctx os keys) (fits : ctx.fits spec p x block)
    (included : (spec.tag, p) ∈ keys)
    (space : spec.space = 0) (tag : spec.tag = c.ptr.tag) (size : spec.extent = c.extent)
    (valid : c.extent.valid)
    (bounds : c.extent.contains ⟨byteCount c.value.val.erase, byteCount c.value.val.erase⟩ c.off) :
    c.live os p = true := by
  obtain ⟨o, ok, _⟩ := recover c.ptr c.extent shared fits included space tag size valid
  simp [Cell.live, ok, bounds]

private theorem ready {packet : DataPtr Nat "void"} {t off align}
    (src : packet.origin = some x) (fits : ctx.fits spec p x block) (space : spec.space = 0)
    (small : off < 2^63) (bounds : off + byteCount t ≤ spec.extent.size)
    (baseAlign : align.bytes ∣ spec.extent.align) (offAlign : align.bytes ∣ off) :
    Ready (span ctx (some packet)) t p off align := by
  have live := fits.1.1
  rw [space] at live
  have bits : (x.pointer block spec.tag).bits = p := by
    change BitVec.ofNat 64 (x.address block) = p
    simp [← fits.2.1]
  simp only [span, Option.bind_some, src, live]
  rw [← bits]
  exact Tagged.ready_of_within spec.tag t fits.1 small bounds baseAlign offAlign

theorem length_guards (shared : SharedObjects ctx os [("sqlite3_str", p)])
    (ok : ps.Valid d ctx Examples.sqlite3_str_length (p, ())) (nz : p ≠ 0#64) :
    Ready (span ctx ps.src) .i32 p 24 .eight ∧ nChar.live os p := by
  obtain ⟨packet, src, hp⟩ := accepted_packet ok.1
  obtain ⟨x, b, origin, fits⟩ := Access.root_fits hp (.inl nz)
  change ctx.fits (object "sqlite3_str" ⟨32, 8⟩ true) p x b at fits
  rw [src]
  exact ⟨ready origin fits rfl (by decide) (by decide) (by decide) (by decide),
    cell_live nChar shared fits (.head _) rfl rfl rfl (by decide) (by decide)⟩

theorem file_guards (shared : SharedObjects ctx os [("MemJournal", p), ("sqlite_int64", out)])
    (ok : ps.Valid d ctx Examples.memjrnlFileSize (p, out, ())) :
    (Ready (span ctx ps.src) .i64 p 24 .eight ∧ endpoint.live os p) ∧
    (Ready (span ctx ps.dst) .i64 out 0 .eight ∧ sizeOut.live os out) := by
  constructor
  · obtain ⟨packet, src, hp⟩ := accepted_packet ok.1
    let journal := object "MemJournal" CallsABI.Nominal.Examples.journal.extent
    obtain ⟨x, b, origin, _, fits⟩ :=
      Access.member_fits hp (Access.nonNull hp rfl) (spec := journal) (off := 0) (.head _) rfl
    change ctx.fits journal (p + 0#64) x b at fits
    rw [BitVec.add_zero] at fits
    rw [src]
    exact ⟨ready origin fits rfl (by decide) (by decide) (by decide) (by decide),
      cell_live endpoint shared fits (.head _) rfl rfl rfl (by decide) (by decide)⟩
  · obtain ⟨packet, dst, hp⟩ := accepted_packet ok.2
    obtain ⟨x, b, origin, fits⟩ := Access.root_fits hp (.inr rfl)
    change ctx.fits (cell "sqlite_int64" 8 true) out x b at fits
    rw [dst]
    exact ⟨ready origin fits rfl (by decide) (by decide) (by decide) (by decide),
      cell_live sizeOut shared fits (.tail _ (.head _)) rfl rfl rfl (by decide) (by decide)⟩

theorem mutex_live (shared : SharedObjects ctx os [("sqlite3_mutex", p), ("pthread_mutex_t", p)])
    (ok : ps.Valid d ctx Examples.pthreadMutexEnter (p, ())) : mutex.live os p := by
  obtain ⟨_, _, hp⟩ := accepted_packet ok.1
  let child : PtrSpec := ⟨"pthread_mutex_t", 0, ⟨40, 8⟩, false, true, true⟩
  obtain ⟨x, b, _, root, sub⟩ :=
    Access.member_fits hp (Access.nonNull hp rfl) (spec := child) (off := 0) (.head _) rfl
  change ctx.fits (object "sqlite3_mutex" ⟨40, 8⟩) p x b at root
  change ctx.fits child (p + 0#64) x b at sub
  rw [BitVec.add_zero] at sub
  obtain ⟨a, ha, ax⟩ := recover mutex.parent mutex.outer shared root (.head _) rfl rfl rfl (by decide)
  obtain ⟨c, hc, cx⟩ := recover mutex.child mutex.inner shared sub (.tail _ (.head _)) rfl rfl rfl (by decide)
  simp [First.live, ha, hc, ax, cx]

end Silmaril.Proofs.SSA.SQLite.LLVMLifting.Views
