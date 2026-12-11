module

public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.ClientSteps

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteMaurer.Client
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core)
open Silmaril.Process.Mt.MaurerSqlite (atPhase recordAt advance ProtocolStep checked loaded owner)
open Silmaril.X86 (Word)

abbrev Binary := Config
abbrev Abstract := MaurerSqlite.Config
abbrev binaryISA := fun p => X86.mtX (env p)
noncomputable abbrev abstractISA := MaurerPGA.isa MaurerSqlite.size Unit
abbrev base := MaurerSqlite.base

variable {p : MaurerSqlite.Layout} {locks : MaurerSqlite.Mutexes}
  {sp : Nat → Word} {n : Nat} {C C' : Binary} {A : Abstract} {m₀ : Memory}

theorem current (rel : Related p locks sp n C A) {t : Nat} {r : TRec Core} {c : Core}
    (present : C.th t = some r) (running : r.st = .run c) :
    t < n ∧ ∃ site regs, r = ⟨.run c, none⟩ ∧
      A.th t = some (recordAt p locks (site.phase, regs)) ∧ At p locks (sp t) site c := by
  by_cases ht : t < n
  · obtain ⟨site, c₀, regs, hc, ha, atSite⟩ := rel.present t ht
    rw [present] at hc
    cases Option.some.inj hc
    cases running
    exact ⟨ht, site, regs, rfl, ha, atSite⟩
  · rw [(rel.absent t (by omega)).1] at present
    cases present

theorem related_initial :
    Related p locks sp n (initial p locks sp n m₀) (MaurerSqlite.initial p locks n m₀) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro t ht
    refine ⟨.enterTest, initialCore p locks (sp t), fun _ => 0, ?_, ?_, ?_⟩
    · simp [initial, ht]
    · simp [MaurerSqlite.initial, ht]; rfl
    · exact ⟨rfl, by simp [initialCore, Site.spOffset, Silmaril.X86.State.read],
        rfl, rfl, fun _ => rfl, by simp [Site.zf]⟩
  · intro t ht
    have nt : ¬ t < n := by omega
    simp [initial, MaurerSqlite.initial, nt]

private theorem update (rel : Related p locks sp n C A) {t : Nat} (ht : t < n)
    {c : Core} {site : Site} (atNext : At p locks (sp t) site c)
    (regs : MaurerPGA.Registers) (m : Memory) (ps : PrimSt) :
    Related p locks sp n
      { resume C t ⟨.run c, none⟩ c m with ps }
      { advance p locks A t site.phase regs with ms := m, ps } := by
  refine ⟨rfl, rfl, rel.status, ?_, ?_⟩
  · intro u hu
    by_cases e : u = t
    · subst u
      exact ⟨site, c, regs, by simp [resume, setTh, upd],
        by simp [advance, recordAt, setTh, upd], atNext⟩
    · obtain ⟨old, oldCore, oldRegs, hc, ha, oldAt⟩ := rel.present u hu
      exact ⟨old, oldCore, oldRegs, by simpa [resume, setTh, upd, e] using hc,
        by simpa [advance, setTh, upd, e] using ha, oldAt⟩
  · intro u hu
    have e : u ≠ t := by omega
    have ⟨hc, ha⟩ := rel.absent u hu
    exact ⟨by simpa [resume, setTh, upd, e] using hc, by simpa [advance, setTh, upd, e] using ha⟩

private theorem advance_same {t : Nat} {phase : MaurerSqlite.Phase} {regs : MaurerPGA.Registers}
    (eq : A.th t = some (recordAt p locks (phase, regs))) :
    advance p locks A t phase regs = A := by
  unfold advance
  have he : setTh A.th t ⟨.run (atPhase p locks phase regs), none⟩ = A.th := by
    funext u
    by_cases e : u = t
    · subst u
      simpa only [setTh, upd, ite_true, recordAt] using eq.symm
    · simp [setTh, upd, e]
  rw [he]

private theorem compared_phase (tag : Silmaril.X86.Byte) :
    (Site.branch (tag == 1)).phase = checked [tag] := by
  rw [MaurerSqlite.checked_tag]
  by_cases eq : tag = 1
  · subst tag; rfl
  · rw [ite_eq_right eq, show (tag == 1) = false from beq_eq_false_iff_ne.mpr eq]
    rfl

theorem simulate_step (rel : Related p locks sp n C A) (image : Image p sp n C.ms)
    (binary : MtStep (binaryISA p) sc Prim.table base C C') :
    ∃ A', MtReach abstractISA sc Prim.table base A A' ∧ Related p locks sp n C' A' ∧
      C.ms.WritesWithin C'.ms (dbBytes p) ∧ Image p sp n C'.ms := by
  have observe {t r c o} (present : C.th t = some r) (running : r.st = .run c)
      (step : (binaryISA p).step t c C.ms C.g o) :
      ∃ site regs, t < n ∧ r = ⟨.run c, none⟩ ∧
        A.th t = some (recordAt p locks (site.phase, regs)) ∧
        Observation p locks (sp t) C.ms t site c o := by
    obtain ⟨ht, site, regs, rec, ha, atSite⟩ := current rel present running
    have g : C.g = () := Subsingleton.elim _ _
    rw [g] at step
    exact ⟨site, regs, ht, rec, ha, observe_step image ht atSite step⟩
  have noSys {t r c nr args k ch} (present : C.th t = some r) (running : r.st = .run c)
      (step : (binaryISA p).step t c C.ms C.g (.sys nr args k ch)) : False := by
    obtain ⟨_, _, _, _, _, obs⟩ := observe present running step
    cases obs
  change MtCfg (binaryISA p).St Unit sc.S at C'
  cases binary
  case user t r s s' es m ms' live present running step committed =>
    obtain ⟨site, regs, ht, rfl, ha, obs⟩ := observe present running step
    change ms' = m at committed
    subst ms'
    cases obs with
    | @ordinary nextSite _ same next =>
      have rel' := update rel ht next regs C.ms C.ps
      have absEq : { advance p locks A t nextSite.phase regs with ms := C.ms, ps := C.ps } = A := by
        rw [same, advance_same ha, ← rel.memory, ← rel.lockTable]
      rw [absEq] at rel'
      exact ⟨A, .refl, rel', Memory.WritesWithin.refl _ _, image⟩
    | @guard tag _ here read next =>
      subst site
      have readA : A.ms.readBytes (p.address MaurerSqlite.lifecycle.start) 1 = some [tag] := by
        rwa [rel.memory]
      have guardStep := ProtocolStep.guard (p := p) (locks := locks) (C := A) ha readA
      have rel' := update rel ht next (loaded regs [tag]) C.ms C.ps
      rw [compared_phase] at rel'
      refine ⟨_, MaurerSqlite.protocol_replay (rel.status.trans live.1) guardStep, ?_,
        Memory.WritesWithin.refl _ _, image⟩
      simp only [resume, advance, rel.memory, rel.lockTable] at rel' ⊢
      exact rel'
  case lib t r s s' m' g' live present running _ step =>
    obtain ⟨site, regs, ht, rfl, ha, obs⟩ := observe present running step
    cases obs with
    | engine here frame post next =>
      rename_i reply
      subst site
      have cut : MaurerSqlite.dbBody.effect t (atPhase p locks .body regs) A.ms m' () () reply := by
        rw [rel.memory]
        exact ⟨frame, post⟩
      have abs := ProtocolStep.body ha cut
      have safe := (MaurerSqlite.body_properties cut).2.2.1
      have rel' := update rel ht next regs m' C.ps
      refine ⟨_, MaurerSqlite.protocol_replay (rel.status.trans live.1) abs, ?_, frame,
        image_frame image frame safe⟩
      simp only [resume, advance, Site.phase, sc, rel.lockTable,
        show C.g = () from Subsingleton.elim _ _] at rel' ⊢
      exact rel'
  case prim t r s pid args k spec ret sh2 live present running _ step registered pre post =>
    obtain ⟨site, regs, ht, rfl, ha, obs⟩ := observe present running step
    cases obs with
    | acquire here arg next =>
      subst site
      change some (Prim.mutexLock (γ := Unit)) = some spec at registered
      cases Option.some.inj registered
      obtain ⟨free, _, hmem, hg, hps⟩ := post
      change sh2.mem = C.ms at hmem
      change sh2.g = C.g at hg
      change C.ps.locks (s.core.read .rdi).toNat = none at free
      change sh2.ps = ⟨upd C.ps.locks (s.core.read .rdi).toNat (some (t, 1))⟩ at hps
      rw [arg] at free hps
      have freeA : owner locks A = none := by
        change A.ps.locks locks.dbMutex.toNat = none
        rwa [rel.lockTable]
      have abs := ProtocolStep.enter (p := p) (locks := locks) ha freeA
      have rel' := update rel ht (next ret) regs C.ms ⟨upd C.ps.locks locks.dbMutex.toNat (some (t, 1))⟩
      simp only [sc, hmem, hg, hps]
      refine ⟨_, MaurerSqlite.protocol_replay (rel.status.trans live.1) abs, ?_,
        Memory.WritesWithin.refl _ _, image⟩
      simp only [resume, advance, Site.phase, rel.memory, rel.lockTable] at rel' ⊢
      exact rel'
    | release here arg next =>
      subst site
      change some (Prim.mutexUnlock (γ := Unit)) = some spec at registered
      cases Option.some.inj registered
      obtain ⟨_, hmem, hg, hps⟩ := post
      change sh2.mem = C.ms at hmem
      change sh2.g = C.g at hg
      change C.ps.locks (s.core.read .rdi).toNat = some (t, 1) at pre
      change sh2.ps = ⟨upd C.ps.locks (s.core.read .rdi).toNat none⟩ at hps
      rw [arg] at pre hps
      have heldA : owner locks A = some (t, 1) := by
        change A.ps.locks locks.dbMutex.toNat = some (t, 1)
        rwa [rel.lockTable]
      have abs := ProtocolStep.leave (p := p) (locks := locks) ha heldA
      have rel' := update rel ht (next ret) regs C.ms ⟨upd C.ps.locks locks.dbMutex.toNat none⟩
      simp only [sc, hmem, hg, hps]
      refine ⟨_, MaurerSqlite.protocol_replay (rel.status.trans live.1) abs, ?_,
        Memory.WritesWithin.refl _ _, image⟩
      simp only [resume, advance, Site.phase, rel.memory, rel.lockTable] at rel' ⊢
      exact rel'
  case spurious t r _ _ _ present waiting =>
    by_cases ht : t < n
    · obtain ⟨_, c, _, hc, _, _⟩ := rel.present t ht
      rw [present] at hc
      cases Option.some.inj hc
      cases waiting
    · rw [(rel.absent t (by omega)).1] at present
      cases present
  case flush silent => cases silent
  all_goals solve | exfalso; apply noSys <;> assumption

theorem simulate_reach (initialImage : Image p sp n m₀)
    (run : MtReach (binaryISA p) sc Prim.table base (initial p locks sp n m₀) C) :
    ∃ A, MtReach abstractISA sc Prim.table base (MaurerSqlite.initial p locks n m₀) A ∧
      Related p locks sp n C A ∧ m₀.WritesWithin C.ms (dbBytes p) ∧ Image p sp n C.ms := by
  induction run with
  | refl => exact ⟨_, .refl, related_initial, Memory.WritesWithin.refl _ _, initialImage⟩
  | tail _ step ih =>
    obtain ⟨A, reachable, rel, frame, valid⟩ := ih
    obtain ⟨A', advance, rel', stepFrame, valid'⟩ := simulate_step rel valid step
    exact ⟨A', reachable.trans advance, rel', frame.trans stepFrame, valid'⟩

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client
