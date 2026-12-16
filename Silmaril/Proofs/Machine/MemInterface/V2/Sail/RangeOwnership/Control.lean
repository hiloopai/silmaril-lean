module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Data
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Sync
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

/-! The control case analysis follows InfiniteScheduler.RawGraph. Only a
feasible reply must preserve the invariant. Even an infeasible offer needs
the issuer's permission. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Rights Scheduled)
open InfiniteScheduler (RawState Tick raw)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {x y : RawState X} {z : Tick}
  {o r : Rights} {m : Mem} {es : List (Action Nat)}

open _root_.SSA (St Thr)
open Silmaril.SSA.MemoryDialects.Typed (continuation)
open InfiniteScheduler (Sig)

private theorem resume {q : Site X} {i : Thr Nat} {a : Sig.Act} {f : Sig.R a → SchedulerRA.Tree X}
    (h : Static q) (node : q.pool.tree i = some (SSA.Tree.node a f)) (b : Sig.R a) :
    Static ⟨q.pool.setTree i (f b), q.known⟩ := by
  intro j tree here
  by_cases eq : j = i
  · subst j
    rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, node⟩) (continuation node b)] at here
    cases Option.some.inj here
    exact (h _ _ node).node.2 b
  · rw [St.tree_setTree_of_ne eq] at here
    exact h _ _ here

theorem persistent {q q' : Site X} {a : Action Nat} (h : Static q)
    (st : MixedScheduler.Issue root q a q') : Static q' := by
  cases st with
  | mem st =>
    cases st with
    | @read i a b f node => exact resume h node (SchedulerRA.value b)
    | write node => exact resume h node .unit
  | finish => exact h
  | acquire node _ | release node _ => exact resume h node .unit
  | @join i j f node _ =>
    intro u tree here
    by_cases eq : u = .inl j
    · subst u; rw [St.tree_dropThr_self] at here; contradiction
    · rw [St.tree_dropThr_of_ne eq] at here
      exact resume h node .unit _ _ here
  | @fork i j f node _ _ =>
    intro u tree here
    by_cases eq : u = .inl j
    · subst u
      rw [St.tree_addThr_self _ _ (continuation node (.inr .unit))] at here
      cases Option.some.inj here
      exact (h _ _ node).node.2 (.inr .unit)
    · rw [St.tree_addThr_of_ne eq] at here
      exact resume h node (.inl j) _ _ here

theorem visible_tick (h : Static x.1) (st : (Protocol.schedule (raw root)).Tr x z y) :
    ∃ t a, z = .effect t a := by
  cases z with
  | effect => exact ⟨_, _, rfl⟩
  | env => exact st.1.2.elim
  | silent =>
    have forbid {q q' : Site X} {t} (hh : Static q) (go : MixedScheduler.Local root q t q') : False := by
      cases go with
      | create node _ _ => exact (hh _ _ node).node.1.1 rfl
      | destroy node _ => exact (hh _ _ node).node.1.2 rfl
    exact (forbid h st.1.1).elim

private theorem unique {t : Nat} {cmd : Cmd V2.X86.x86Config}
    {b : Reply V2.X86.x86Config cmd} {e f : XEvent Nat}
    (h : Control.Observes t cmd b e) (g : Control.Observes t cmd b f) : e = f := by
  cases h <;> cases g <;> rfl

theorem annotate_offer {t : Nat} {a : Action Nat} (start : At root x.1 m o)
    (st : (Protocol.schedule (raw root)).Tr x (.effect t a) y) :
    ∃ r, (Protocol.schedule (MixedScheduler.program root)).Tr (label x o) (.effect t a) (label y r) ∧
      ∀ v, Protocol.step m a v → At root y.1 v r := by
  obtain ⟨q, w⟩ := x
  obtain ⟨q', w'⟩ := y
  obtain ⟨cmd, b, ctrl, offers⟩ := st.1
  cases cmd with
  | inl c =>
    cases a with
    | sync => exact offers.elim
    | mem e =>
      obtain ⟨f, obs, issue⟩ := ctrl
      cases unique obs offers.2.2
      change MixedScheduler.Issue root q (.mem _) q' at issue
      cases issue with
      | mem node =>
        obtain ⟨heap, g, D, s, eq, inv, acc⟩ := start
        exact ⟨o, ⟨⟨.inl c, b, ⟨_, obs, .mem node, offer inv acc node⟩, offers⟩, trivial⟩,
          fun _ go => data_at inv eq acc node go⟩
  | inr op =>
    obtain ⟨rfl, ready⟩ := offers
    obtain ⟨r, next, tr⟩ := sync_at start ctrl
    exact ⟨r, ⟨⟨.inr op, b, ⟨ctrl, tr⟩, rfl, ready⟩, trivial⟩, fun _ e => e.symm ▸ next⟩

theorem forget (st : (Protocol.schedule (MixedScheduler.program root)).Tr (label x o) z (label y r)) :
    (Protocol.schedule (raw root)).Tr x z y := by
  cases z with
  | env => exact st.1.2.elim
  | silent => exact ⟨⟨st.1.1.1, st.1.2⟩, st.2⟩
  | effect t a =>
    obtain ⟨cmd, b, go, offers⟩ := st.1
    refine ⟨⟨cmd, b, ?_, offers⟩, trivial⟩
    cases cmd with
    | inl => obtain ⟨e, obs, node, _⟩ := go; exact ⟨e, obs, node⟩
    | inr => exact go.1

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
