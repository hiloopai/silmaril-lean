module

public import Silmaril.SSA.SQLite.LLVMLifting.Tagged.Defs
import Silmaril.Proofs.SSA.SQLite.LLVMLifting.Tagged.Location

public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Tagged

open SQLite.CallsABI
open SimpleProfiles (Span Grants Heap byteCount)

variable {f : Fixture} {text : String} {b : Nominal.Body}

theorem check_iff :
    (check? f text b).isSome = true ↔ f.body.render f.name = text ∧ Matches f b := by
  unfold check?
  rw [f.checked]
  split <;> simp_all

/-- The nominal check discharges the erased allowlist check for every
instruction in the proposed body. The converse fails for mistagged pointers. -/
theorem Binding.permitted (r : Binding f text b) : f.body.Permitted b.eraseEnv := by
  cases shape : f.body <;> try trivial
  exact (r.site _ shape).erase.allowed

theorem Binding.rewrite_iff (r : Binding f text b) (src dst : Span) (a : b.self.sig.Args) :
    (r.rewrite? src dst a).isSome = true ↔ f.body.Safe src dst (r.args a) := by
  rw [Binding.rewrite?, Fixture.validate_iff]
  exact ⟨fun h => h.2.2, fun ok => ⟨f.checked.trans r.original, r.permitted, ok⟩⟩

/-- A live allocation and an aligned, contained object discharge the
GEP and dereference guards. Read and write grants are separate. -/
theorem ready_of_within {Id : Type} {x : Nominal.Location Id} {live : Id → Option Nominal.Block}
    {block : Nominal.Block} {obj : Nominal.Extent} {align : Alignment} {off : Nat}
    (tag : String) (t : CallsABI.Ty) (within : x.within live block obj)
    (small : off < 2^63) (fits : off + byteCount t ≤ obj.size)
    (baseAlign : align.bytes ∣ obj.align) (offAlign : align.bytes ∣ off) :
    Ready ⟨block.base, block.size⟩ t (x.pointer block tag).bits off align :=
  Proofs.SSA.SQLite.LLVMLifting.Tagged.ready_of_within tag t within small fits baseAlign offAlign

variable {W E Id : Type} (m : Model W E) (g : Grants) (h : Heap)

/-- The live string object suffices on the dereferencing arm.
The general length rule also admits null without an allocation. -/
theorem length_of_live {x : Nominal.Location Id} {live : Id → Option Nominal.Block}
    {block : Nominal.Block} (within : x.within live block ⟨32, 8⟩) (dst : Span) :
    let p := (x.pointer block "sqlite3_str").bits
    Examples.sqlite3_str_length.body.eval ⟨block.base, block.size⟩ dst g h m (p, ()) =
      (SimpleProfiles.lengthBody.tree (p, ())).runMem g h := by
  dsimp only
  erw [SimpleProfiles.length_tree]
  exact Examples.length_eval _ _ g h m _ (fun _ =>
    ready_of_within "sqlite3_str" .i32 within (by decide) (by decide) (by decide) (by decide))

/-- The caller identifies the file handle with a live MemJournal at the same
location. Both locations may belong to the same allocation. -/
theorem fileSize_of_live {x out : Nominal.Location Id} {live : Id → Option Nominal.Block}
    {src dst : Nominal.Block} (journal : x.within live src Nominal.Examples.journal.extent)
    (output : out.within live dst ⟨8, 8⟩) :
    let p := (x.pointer src "sqlite3_file").bits
    let q := (out.pointer dst "sqlite_int64").bits
    Examples.memjrnlFileSize.body.eval ⟨src.base, src.size⟩ ⟨dst.base, dst.size⟩ g h m (p, q, ()) =
      (SimpleProfiles.fileSizeBody.tree (p, q, ())).runMem g h :=
  Examples.fileSize_eval _ _ g h m _ _
    (ready_of_within "MemJournal" .i64 journal (by decide) (by decide) (by decide) (by decide))
    (ready_of_within "sqlite_int64" .i64 output (by decide) (by decide) (by decide) (by decide))

/-- The code for both mutex wrappers passes the address of member zero.
The tag changes, the allocation identity and pointer bits do not.
A client still has to justify the member layout and handler precondition. -/
theorem mutex_effects (r : Binding f text b) (c : Mutex) (shape : f.body = .discard c)
    (x : Nominal.Location Id) (block : Nominal.Block) (src dst : Span)
    (w : W) (tr : List E) (w' : W) :
    (Body.discard c).eval src dst g h m ((x.pointer block "sqlite3_mutex").bits, ()) w tr () w' ↔
      ∃ reply : Nominal.Val .i32, (r.site c shape).call m
        ((x.member 0).pointer block "pthread_mutex_t", ()) w tr reply w' :=
  ⟨fun ⟨v, hc⟩ => ⟨⟨v⟩, hc⟩, fun ⟨v, hc⟩ => ⟨v.bits, hc⟩⟩

/-- Compose the checked first-member layout with the open LLVM wrapper. -/
theorem enter_of_live {x : Nominal.Location Id} {live : Id → Option Nominal.Block}
    {block : Nominal.Block} (root : x.within live block Nominal.Examples.sqliteMutexLayout.extent)
    (src dst : Span) :
    (x.member 0).within live block Nominal.Examples.mutexLayout.extent ∧
      Examples.pthreadMutexEnter.body.eval src dst g h m ((x.pointer block "sqlite3_mutex").bits, ()) =
        (Nominal.Examples.site.call m ((x.member 0).pointer block "pthread_mutex_t", ())).bind
          (fun _ => .ret ()) :=
  ⟨(Nominal.Examples.first_field root).1, (Examples.enter_eval src dst g h m _).trans
    (Nominal.Examples.first_field_call x block m).symm⟩

/-- Measured on the fixed inventory, with each caller's minimal environment. -/
theorem catalog_checked :
    Examples.catalog.all (fun c => (check? c c.emitted (required c)).isSome) = true := by
  decide +kernel

theorem catalog_compilation :
    (Examples.catalog.filter fun c =>
      ((check? c c.emitted (required c)).bind Binding.compile?).isNone).map Fixture.name =
        ["sqlite3MemRoundup"] := by decide +kernel

end Silmaril.SSA.SQLite.LLVMLifting.Tagged
