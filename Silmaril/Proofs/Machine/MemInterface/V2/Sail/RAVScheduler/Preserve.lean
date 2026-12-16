module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Fragment
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Step
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

open Silmaril.SSA.MemoryDialects.Typed (continuation)
variable {C : Code X} {x y : RawState X} {i : Thr Nat} {D : Finset Nat}

private theorem resume {a : Sig.Act} {f : Sig.R a → SchedulerRA.Tree X}
    (ready : Ready root lock C x) (node : x.1.pool.tree i = some (SSA.Tree.node a f)) (b : Sig.R a)
    (w : Protocol.World Nat) (live : w.status = x.2.status) {held : Bool} (code : C held (f b))
    (own : held → w.owner lock = some (tid root i))
    (peer : ∀ t, t ≠ tid root i → x.2.owner lock = some t → w.owner lock = some t) :
    ∀ j t, (x.1.pool.setTree i (f b)).tree j = some t → w.status (tid root j) = .active ∧
      ∃ h, C h t ∧ (h → w.owner lock = some (tid root j)) := by
  intro j t ht
  rw [live]
  by_cases eq : j = i
  · subst j
    rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, node⟩) (continuation node b)] at ht
    cases Option.some.inj ht
    exact ⟨(ready.actors i _ node).1, held, code, own⟩
  · rw [St.tree_setTree_of_ne eq] at ht
    obtain ⟨active, h, mem, owner⟩ := ready.actors j t ht
    have ne : tid root j ≠ tid root i := by
      intro bad
      exact eq ((decode ready.guarded ht).symm.trans ((congrArg (slot root) bad).trans (decode ready.guarded node)))
    exact ⟨active, h, mem, fun hh => peer _ ne (owner hh)⟩

/-- The finite syntax check persists on arbitrary replies in the installed fragment. -/
theorem preserve (check : Closed lock D C) (ready : Ready root lock C x)
    (go : (Protocol.schedule (raw root)).Tr x z y) (ok : Allowed lock D z) :
    Ready root lock C y := by
  obtain ⟨s, w⟩ := x
  obtain ⟨r, w'⟩ := y
  obtain ⟨inv, step⟩ := annotate_step ready.guarded go
  cases z with
  | env | silent => exact ok.elim
  | effect t a =>
    have issue := (MixedScheduler.effect step).1
    change MixedScheduler.Issue root s a r at issue
    obtain ⟨cmd, b, _, offers⟩ := go.1
    cases cmd with
    | inl cmd =>
      cases a with
      | sync => exact offers.elim
      | mem e =>
        have same : w' = w := offers.2.1
        subst w'
        cases issue with
        | mem st =>
          cases st with
          | @read i a b f node | @write i a b f node =>
            obtain ⟨_, flag, ht, own⟩ := ready.actors i _ node
            have adm := check flag _ _ ht
            refine ⟨inv, by simpa only [St.lk_setTree] using ready.mutex, ?_⟩
            first
            | exact resume ready node (value b) w rfl (adm.2.2.2 b) (fun _ => own adm.1) (fun _ _ eq => eq)
            | exact resume ready node PUnit.unit w rfl adm.2.2.2.2 (fun _ => own adm.1) (fun _ _ eq => eq)
    | inr op =>
      obtain ⟨rfl, next⟩ := offers
      cases issue with
      | fork | join | finish => exact ok.elim
      | @acquire i k f node free | @release i k f node free =>
        change k = lock at ok
        subst k
        obtain ⟨_, flag, ht, own⟩ := ready.actors i _ node
        have adm := check flag _ _ ht
        simp [Protocol.next] at next
        obtain ⟨_, prev, rfl⟩ := next
        refine ⟨inv, by simp [St.lk_setLock], ?_⟩
        first
        | exact resume ready node PUnit.unit _ rfl adm.2 (by simp) (by simp [prev])
        | exact resume ready node PUnit.unit _ rfl adm.2.2 (by simp) (by simp [prev]; grind)

private theorem inspect {a : Sig.Act} {f : Sig.R a → SchedulerRA.Tree X}
    (check : Closed lock D C) (ready : Ready root lock C x)
    (node : x.1.pool.tree i = some (SSA.Tree.node a f)) : ∃ h, Admits lock D C h a f := by
  obtain ⟨_, h, ok, _⟩ := ready.actors _ _ node
  exact ⟨h, check h _ _ ok⟩

/-- Finish acknowledges a returned slot without advancing the SSA pool.
Every other possible tick of this syntax is covered. -/
theorem allowed_or_finish (check : Closed lock D C) (ready : Ready root lock C x)
    (go : (Protocol.schedule (raw root)).Tr x z y) :
    Allowed lock D z ∨ ∃ i t, x.1.pool.tree i = some t ∧ SSA.Ended t ∧
      z = .effect (tid root i) (.sync (tid root i) .finish) := by
  obtain ⟨s, w⟩ := x
  obtain ⟨r, w'⟩ := y
  cases z with
  | env => exact go.1.2.elim
  | silent =>
    have loc : MixedScheduler.Local root s _ r := go.1.1
    cases loc with
    | create node _ _ | destroy node _ =>
      obtain ⟨_, bad⟩ := inspect check ready node
      exact bad.elim
  | effect t a =>
    have issue := (MixedScheduler.effect (annotate_step ready.guarded go).2).1
    change MixedScheduler.Issue root s a r at issue
    cases issue with
    | fork node _ _ | join node _ =>
      obtain ⟨_, bad⟩ := inspect check ready node
      exact bad.elim
    | @finish i v node ended =>
      obtain ⟨cmd, _, _, offers⟩ := go.1
      cases cmd with
      | inl => exact offers.elim
      | inr =>
        cases offers.1
        exact .inr ⟨i, v, node, ended, rfl⟩
    | acquire node _ => exact .inl (inspect check ready node).choose_spec.1
    | release node _ => exact .inl (inspect check ready node).choose_spec.2.1
    | mem st =>
      cases st with
      | read node | write node => exact .inl (inspect check ready node).choose_spec.2.1

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
