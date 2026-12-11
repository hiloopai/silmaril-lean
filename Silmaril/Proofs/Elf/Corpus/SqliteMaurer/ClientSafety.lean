module

public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.ClientSimulation

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteMaurer.Client
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.Csl (Race)
open Silmaril.Process.Mt.Csl.Proc (procT enc accLocs Loc)
open Silmaril.Process.Mt.X86 (Core)
open Silmaril.X86 (Word)

variable {p : MaurerSqlite.Layout} {locks : MaurerSqlite.Mutexes}
  {sp : Nat → Word} {n : Nat} {C : Config} {A : MaurerSqlite.Config} {m₀ : Memory}

private theorem critical_site (s : Site) : s.rip ∈ criticalPCs ↔ s.phase.inside := by
  cases s <;> try decide
  rename_i b
  cases b <;> decide

private theorem body_site (s : Site) (rip : s.rip = bodyTarget) : s = .body := by
  cases s
  case body => rfl
  case branch b =>
    have h : (0x200004 : Word) ≠ bodyTarget := by decide
    exact False.elim (h rip)
  all_goals
    exfalso
    revert rip
    decide

private theorem project_critical (rel : Related p locks sp n C A) {t : Nat}
    (critical : Critical C t) : MaurerSqlite.InCriticalSection p locks A t := by
  obtain ⟨c, hc, pc⟩ := critical
  obtain ⟨_, site, regs, _, ha, atSite⟩ := current rel hc rfl
  rw [atSite.rip] at pc
  exact ⟨site.phase, (critical_site site).1 pc, regs, ha⟩

private theorem lock_others (hi : MaurerSqlite.ProtocolInvariant p locks m₀ A)
    {t : Nat} {regs : MaurerPGA.Registers}
    (abs : A.th t = some (MaurerSqlite.recordAt p locks (.enter, regs))) :
    ∀ d, MaurerSqlite.owner locks A ≠ some (t, d) := by
  intro d owned
  obtain ⟨phase, inside, regs', caller⟩ := hi.occupant t d owned
  have eq := Option.some.inj (abs.symm.trans caller)
  have pc := MaurerSqlite.phase_unique (TSt.run.inj (congrArg TRec.st eq))
  subst phase
  exact inside

private theorem no_fault (rel : Related p locks sp n C A) (image : Image p sp n C.ms)
    (inv : MaurerSqlite.ProtocolInvariant p locks m₀ A) :
    ¬ MtFault (binaryISA p) sc Prim.table C := by
  rintro ⟨_, t, r, c, present, running, fault⟩
  obtain ⟨ht, site, regs, _, ha, atSite⟩ := current rel present running
  have g : C.g = () := Subsingleton.elim _ _
  have obs {o} : (binaryISA p).step t c C.ms C.g o →
      Observation p locks (sp t) C.ms t site c o := by
    rw [g]
    exact observe_step image ht atSite
  rcases fault with stop | ⟨_, _, _, out, bad⟩
  · cases obs stop
  · cases obs out with
    | acquire here arg _ =>
      subst site
      have invalid := bad (Prim.mutexLock (γ := Unit)) rfl
      apply invalid
      intro d
      change C.ps.locks (c.core.read .rdi).toNat ≠ some (t, d)
      rw [arg, ← rel.lockTable]
      exact lock_others inv ha d
    | release here arg _ =>
      subst site
      apply bad (Prim.mutexUnlock (γ := Unit)) rfl
      change C.ps.locks (c.core.read .rdi).toNat = some (t, 1)
      rw [arg, ← rel.lockTable]
      exact (inv.held t .leave ⟨regs, ha⟩).1 trivial

private theorem access_inside (rel : Related p locks sp n C A) (image : Image p sp n C.ms)
    {t : Nat} {r : TRec Core} {a : Loc} (present : C.th t = some r)
    (fp : (procT (binaryISA p) Prim.table base).fp t r (enc (U := binaryISA p) Prim.table base C).mem a) :
    MaurerSqlite.InCriticalSection p locks A t := by
  obtain ⟨c, c', es, m, running, step, footprint⟩ := fp
  obtain ⟨ht, site, regs, _, ha, atSite⟩ := current rel present running
  have so : (binaryISA p).step t c C.ms () (.step c' es m) := by
    change (binaryISA p).step t c C.ms C.g (.step c' es m) at step
    rwa [show C.g = () from Subsingleton.elim _ _] at step
  cases observe_step image ht atSite so with
  | ordinary _ _ => cases a <;> simp [accLocs] at footprint
  | guard atGuard _ _ =>
    subst site
    exact ⟨.guard, trivial, regs, ha⟩

theorem binary_safety (initialImage : Image p sp n m₀)
    (run : MtReach (binaryISA p) sc Prim.table base (initial p locks sp n m₀) C) :
    ¬ MtFault (binaryISA p) sc Prim.table C ∧
    ¬ Race (procT (binaryISA p) Prim.table base) (enc (U := binaryISA p) Prim.table base C) ∧
    (∀ t u, Critical C t → Critical C u → t = u) ∧
    (∀ w, frozen p sp n w → C.ms.bytes.get? w = m₀.bytes.get? w) ∧
    (∀ t c, C.th t = some ⟨.run c, none⟩ → c.core.rip = bodyTarget → MaurerSqlite.DbOpen p C.ms) ∧
    MaurerSqlite.DbSafe p C.ms := by
  obtain ⟨A, reachable, rel, frame, valid⟩ := simulate_reach initialImage run
  have inv := MaurerSqlite.protocol_invariant initialImage.connection reachable
  have safe := (MaurerSqlite.sc_adequacy initialImage.connection reachable).2.2
  refine ⟨no_fault rel valid inv, ?_, ?_, ?_, ?_, valid.connection.1⟩
  · rintro ⟨t, u, r, r', _, distinct, ht, hu, ft, fu⟩
    exact distinct (safe.2.2.2 t u (access_inside rel valid ht ft) (access_inside rel valid hu fu))
  · intro t u ct cu
    exact safe.2.2.2 t u (project_critical rel ct) (project_critical rel cu)
  · intro w hw
    exact frame.2 w (fun writes => initialImage.separateDb w writes hw)
  · intro t c present rip
    obtain ⟨_, site, regs, _, ha, atSite⟩ := current rel present rfl
    have here := body_site site (atSite.rip.symm.trans rip)
    subst site
    rw [← rel.memory]
    exact safe.2.2.1 t ⟨regs, ha⟩

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client
