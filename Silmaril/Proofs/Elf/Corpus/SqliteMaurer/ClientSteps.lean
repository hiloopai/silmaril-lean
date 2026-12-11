module

public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.ClientInstructions
public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.ClientMemory
public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Process

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteMaurer.Client
open Silmaril.Elf.Corpus.SqliteMutex
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core)
open Silmaril.X86 (State Word)
open Silmaril.X86.Ext

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

inductive Observation (p : MaurerSqlite.Layout) (locks : MaurerSqlite.Mutexes) (sp : Word)
    (m : Memory) (t : Nat) (site : Site) (c : Core) : UOut Core Unit → Prop
  | ordinary {next : Site} {c' : Core} (same : next.phase = site.phase)
      (atNext : At p locks sp next c') : Observation p locks sp m t site c (.step c' (some []) m)
  | guard {tag : Silmaril.X86.Byte} {c' : Core} (here : site = .guard)
      (read : m.readBytes (p.address MaurerSqlite.lifecycle.start) 1 = some [tag])
      (atNext : At p locks sp (.branch (tag == 1)) c') :
      Observation p locks sp m t site c
        (.step c' (some [MaurerSqlite.lifecycle.event p .load]) m)
  | acquire {k : Word → Core} (here : site = .lock)
      (arg : c.core.read .rdi = locks.dbMutex) (atNext : ∀ w, At p locks sp .guard (k w)) :
      Observation p locks sp m t site c (.prim Prim.Std.mutexLock.id (X86.callArgs c.core) k)
  | engine {c' : Core} {m' : Memory} {reply : Bool} (here : site = .body)
      (frame : m.WritesWithin m' (dbBytes p))
      (post : MaurerSqlite.dbBody.post t (fun _ => 0) (fun a => p.bytes m a.val) ()
        (fun a => p.bytes m' a.val) () reply)
      (atNext : At p locks sp .prepare c') :
      Observation p locks sp m t site c (.lib c' m' ())
  | release {k : Word → Core} (here : site = .unlock)
      (arg : c.core.read .rdi = locks.dbMutex) (atNext : ∀ w, At p locks sp .idle (k w)) :
      Observation p locks sp m t site c (.prim Prim.Std.mutexUnlock.id (X86.callArgs c.core) k)

private theorem ordinary {p : MaurerSqlite.Layout} {locks : MaurerSqlite.Mutexes}
    {sp : Word} {m : Memory} {t : Nat} {site next : Site} {c c' : Core} {o : UOut Core Unit}
    (atSite : At p locks sp site c) (hpc : site.rip ≠ guardPC)
    (step : PlainStep (env p) c m c' m)
    (same : next.phase = site.phase) (atNext : At p locks sp next c')
    (h : (X86.mtX (env p)).step t c m () o) : Observation p locks sp m t site c o := by
  have eq := (step t o).1 h
  have footprint : (env p).acc c m = some [] := by simp [env, atSite.rip, hpc]
  rw [footprint] at eq
  cases eq
  exact .ordinary same atNext

private theorem rip_only {p : MaurerSqlite.Layout} {locks : MaurerSqlite.Mutexes}
    {sp : Word} {site next : Site} {c : Core}
    (h : At p locks sp site c) (offset : site.spOffset = next.spOffset)
    (arg : next.usesArg → site.usesArg) (flag : next.zf = none) :
    At p locks sp next (atRip c next.rip) :=
  ⟨rfl, offset ▸ h.rsp, h.db, h.mutex, fun harg => h.arg (arg harg), by simp [flag]⟩

private theorem from_abi {p : MaurerSqlite.Layout} {locks : MaurerSqlite.Mutexes}
    {sp ra w : Word} {site next : Site} {c c' : Core}
    (h : At p locks sp site c) (ret : X86.PrimRet c.core ra w c')
    (dest : ra = next.rip) (offset : site.spOffset + 8 = next.spOffset)
    (arg : ¬ next.usesArg) (flag : next.zf = none) :
    At p locks sp next c' := by
  refine ⟨ret.1.trans dest, ?_, ?_, ?_, fun harg => False.elim (arg harg), by simp [flag]⟩
  · rw [ret.2.1, h.rsp, BitVec.add_assoc, offset]
  · exact (ret.2.2.2.1 .rbp (by simp)).trans h.db
  · exact (ret.2.2.2.1 .rbx (by simp)).trans h.mutex

private theorem branch_nonnull {X : X86.Env Unit} {c : Core} {m : Memory} (w : Wrapper)
    (ready : PlainAt X (w.pc 3)) (codeLoaded : w.code.LoadedIn m)
    (pc : c.core.rip = w.pc 3) (zero : c.core.flags.zero = some false) :
    PlainStep X c m (atRip c (w.pc 5)) m := by
  apply listed (r := w.code) (off := 3) (len := 2) (i := canonical (.jcc8 .e 0x0b))
  · exact pc.symm ▸ ready
  · exact codeLoaded
  · rw [pc]; cases w <;> rfl
  · rw [pc]; cases w <;> rfl
  · cases w <;> decide
  · decide
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel
  · change (match c.core.flags.zero with
      | none => Result.undefinedCondition .e
      | some true => Result.ok { c.core with rip := c.core.rip + 2 + (0x0b#8).signExtend 64 } m
      | some false => Result.ok { c.core with rip := c.core.rip + 2 } m) = _
    rw [zero, pc]
    cases w <;> rfl

private theorem tested_zero (c : Core) (rip : Word) (nonnull : c.core.read .rdi ≠ 0) :
    (tested c rip).core.flags.zero = some false := by
  change some (c.core.read .rdi == 0) = some false
  rw [beq_eq_false_iff_ne.mpr nonnull]

theorem observe_step {p : MaurerSqlite.Layout} {locks : MaurerSqlite.Mutexes} {sp : Nat → Word}
    {t n : Nat} {m : Memory} {site : Site} {c : Core} {o : UOut Core Unit}
    (image : Image p sp n m) (ht : t < n) (h : At p locks (sp t) site c)
    (step : (X86.mtX (env p)).step t c m () o) :
    Observation p locks (sp t) m t site c o := by
  have words := stack_words (image.stackWords t ht)
  cases site with
  | enterTest =>
    have binary := prefix_test (X := env p) .enter ⟨rfl, rfl⟩ image.sqlite.enter h.rip
    apply ordinary h (by decide) binary (next := .enterBranch) rfl _ step
    refine ⟨rfl, h.rsp, h.db, h.mutex, fun _ => h.arg trivial, ?_⟩
    intro b hb
    cases hb
    exact tested_zero _ _ (fun eq => locks.dbNonnull ((h.arg trivial).symm.trans eq))
  | enterBranch =>
    have binary := branch_nonnull (X := env p) .enter ⟨rfl, rfl⟩ image.sqlite.enter h.rip (h.flags _ rfl)
    exact ordinary h (by decide) binary (next := .enterJump) rfl (rip_only (next := .enterJump) h rfl id rfl) step
  | enterJump =>
    have binary := prefix_jump (X := env p) .enter ⟨rfl, rfl⟩ image.sqlite.enter h.rip image.lock
    exact ordinary h (by decide) binary (next := .lock) rfl (rip_only (next := .lock) h rfl id rfl) step
  | lock =>
    have binding : (env p).prims.find? (·.1 == c.core.rip) =
        some (lockTarget, Prim.Std.mutexLock.id) := by rw [h.rip]; rfl
    have stack : stackReturn c m guardPC := by
      change m.readBytes (c.core.read .rsp).toNat 8 = _
      rw [h.rsp]
      exact words.1
    obtain ⟨k, ret, rfl⟩ := (bound_primitive binding stack t o).1 step
    exact .acquire rfl (h.arg trivial) (fun w => from_abi h (ret w) rfl rfl (fun h => h) rfl)
  | guard =>
    obtain ⟨tag, _, read⟩ := MaurerSqlite.guard_read image.connection
    have binary := guard image.caller h.rip h.db read
    have eq := (binary t o).1 step
    have footprint : (env p).acc c m = some [MaurerSqlite.lifecycle.event p .load] := by simp [env, h.rip, Site.rip]
    rw [footprint] at eq
    cases eq
    refine .guard rfl read ⟨rfl, h.rsp, h.db, h.mutex, (fun hn => False.elim hn), ?_⟩
    intro b hb
    cases hb
    exact compared_zf c tag
  | branch b =>
    have binary := branch (p := p) image.caller h.rip (h.flags b rfl)
    cases b
    · exact ordinary h (by decide) binary (next := .skipBody) rfl (rip_only (next := .skipBody) h rfl id rfl) step
    · exact ordinary h (by decide) binary (next := .jumpBody) rfl (rip_only (next := .jumpBody) h rfl id rfl) step
  | jumpBody =>
    exact ordinary h (by decide) (jump_body image.caller h.rip) (next := .body) rfl
      (rip_only (next := .body) h rfl id rfl) step
  | skipBody =>
    have binary := skip_body (p := p) image.caller h.rip
    apply ordinary h (by decide) binary (next := .prepare) rfl _ step
    refine ⟨rfl, ?_, ?_, ?_, fun hn => False.elim hn, by simp [Site.zf]⟩
    · change (c.core.write .rsp (c.core.read .rsp + 8)).read .rsp = sp t + 16
      rw [State.read_write_same, h.rsp, BitVec.add_assoc]
      rfl
    · simpa [skipped, State.read, State.write] using h.db
    · simpa [skipped, State.read, State.write] using h.mutex
  | body =>
    have ready : (env p).prims.find? (·.1 == c.core.rip) = none ∧
        (env p).libs.find? (·.1 == c.core.rip) = some (bodyTarget, engine p) := by rw [h.rip]; exact ⟨rfl, rfl⟩
    change Silmaril.Process.Mt.X86.step (env p) t c m () o at step
    simp only [Silmaril.Process.Mt.X86.step, ready.1, ready.2] at step
    obtain ⟨_, ⟨ra, c', m', reply, stack, abi, frame, post, rfl⟩, rfl⟩ := step
    have stack' : stackReturn c m preparePC := by
      change m.readBytes (c.core.read .rsp).toNat 8 = _
      rw [h.rsp]
      exact words.2.1
    have dest := Option.some.inj ((retAddr stack).symm.trans (retAddr stack'))
    exact .engine rfl frame post (from_abi h abi dest rfl (fun h => h) rfl)
  | prepare =>
    have binary := prepare (p := p) image.caller h.rip
    apply ordinary h (by decide) binary (next := .jumpLeave) rfl _ step
    refine ⟨rfl, ?_, ?_, ?_, fun _ => ?_, by simp [Site.zf]⟩
    · simpa [prepared, State.read, State.write, Site.spOffset] using h.rsp
    · simpa [prepared, State.read, State.write] using h.db
    · simpa [prepared, State.read, State.write] using h.mutex
    · change (c.core.write .rdi (c.core.read .rbx)).read .rdi = locks.dbMutex
      rw [State.read_write_same, h.mutex]
  | jumpLeave =>
    exact ordinary h (by decide) (jump_leave image.caller h.rip) (next := .leaveTest) rfl
      (rip_only (next := .leaveTest) h rfl id rfl) step
  | leaveTest =>
    have binary := prefix_test (X := env p) .leave ⟨rfl, rfl⟩ image.sqlite.leave h.rip
    apply ordinary h (by decide) binary (next := .leaveBranch) rfl _ step
    refine ⟨rfl, h.rsp, h.db, h.mutex, fun _ => h.arg trivial, ?_⟩
    intro b hb
    cases hb
    exact tested_zero _ _ (fun eq => locks.dbNonnull ((h.arg trivial).symm.trans eq))
  | leaveBranch =>
    have binary := branch_nonnull (X := env p) .leave ⟨rfl, rfl⟩ image.sqlite.leave h.rip (h.flags _ rfl)
    exact ordinary h (by decide) binary (next := .leaveJump) rfl (rip_only (next := .leaveJump) h rfl id rfl) step
  | leaveJump =>
    have binary := prefix_jump (X := env p) .leave ⟨rfl, rfl⟩ image.sqlite.leave h.rip image.unlock.1
    exact ordinary h (by decide) binary (next := .callback) rfl (rip_only (next := .callback) h rfl id rfl) step
  | callback =>
    have binary := callback_step (X := env p) ⟨rfl, rfl⟩ image.sqlite.callback h.rip
    exact ordinary h (by decide) binary (next := .plt) rfl (rip_only (next := .plt) h rfl id rfl) step
  | plt =>
    have binary := plt_step (X := env p) ⟨rfl, rfl⟩ image.sqlite.plt h.rip image.unlock.2
    exact ordinary h (by decide) binary (next := .unlock) rfl (rip_only (next := .unlock) h rfl id rfl) step
  | unlock =>
    have binding : (env p).prims.find? (·.1 == c.core.rip) =
        some (unlockTarget, Prim.Std.mutexUnlock.id) := by rw [h.rip]; rfl
    have stack : stackReturn c m idlePC := by
      change m.readBytes (c.core.read .rsp).toNat 8 = _
      rw [h.rsp]
      exact words.2.2
    obtain ⟨k, ret, rfl⟩ := (bound_primitive binding stack t o).1 step
    exact .release rfl (h.arg trivial) (fun w => from_abi h (ret w) rfl rfl (fun hn => hn) rfl)
  | idle => exact ordinary h (by decide) (idle image.caller h.rip) rfl h step

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client
