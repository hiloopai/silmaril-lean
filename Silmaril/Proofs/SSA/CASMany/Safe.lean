module

public import Silmaril.Proofs.SSA.CASMany.Done
public import Silmaril.Proofs.SSA.CASMany.RA
public import Silmaril.Proofs.SSA.CASMany.SC

public section
namespace SSA.CASMany.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset (Thr A)} {b : Tally (Thr A)}
    {l : A} {t : ℕ} {d : Pool A × Views A} {frame m : Mem A} {σ : Pool A}

theorem ra_safe (hs : RState l s t frame b d m) (v : Valid s b) :
    ¬ RPoolFault (Atomic.mach A) d m := by
  intro fault
  cases fault
  all_goals
    obtain ⟨hi, eq⟩ := focus hs.roster ‹_›
    rw [round] at eq
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
  obtain ⟨_, tr⟩ := pick (sc := false) v hi
  obtain ⟨_, _, _, ok, _⟩ := ra_possible hs v tr
  cases ok.symm.trans ‹_ = none›

theorem sc_safe (h : Heap A) (hs : Roster l s b σ) (v : Valid s b) :
    ¬ (strong A).PoolFault σ (h.set l (.num b.writes)) := by
  intro fault
  cases fault
  all_goals
    obtain ⟨hi, eq⟩ := focus hs ‹_›
    rw [round] at eq
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
  obtain ⟨_, tr⟩ := pick (sc := true) v hi
  obtain ⟨_, ok, _⟩ := (sc_compare (l := l) h tr).2 ⟨rfl, rfl, rfl⟩
  cases ok.symm.trans ‹_ = none›

end SSA.CASMany.Proofs
