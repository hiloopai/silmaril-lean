module

public import Silmaril.Semantics.MaurerControl.Example.Defs
public import Silmaril.Semantics.MaurerControl.Thms

public section

namespace Silmaril.Semantics.MaurerControl.Proofs

open MaurerUB.Examples Action Example MaurerWP.Partial

theorem reference : eval machine (program signal) ok = some recovered := by
  have f : machine.read signal fault = false := (machine.read_eq_iff ..).mpr rfl
  have t : machine.read clear ok = true := (machine.read_eq_iff ..).mpr rfl
  simp [program, eval, Tree.ofWord, Outcome.cons, recovered, f, t,
    show machine.step signal ok = some fault from rfl,
    show machine.step clear fault = some ok from rfl]

theorem conditional (sat : Satisfies machine recovery) :
    let L := leastMachine machine (paths machine recovery sat)
    eval L (program signal) ok = some recovered ∧ L.step signal fault = none ∧
      L.reply signalAndCheckError ok = some true ∧
      eval L (program signalAndCheckError) ok = none := by
  let L := leastMachine machine (paths machine recovery sat)
  have run : eval L (program signal) ok = some recovered :=
    (eval_of_least machine recovery sat (MaurerWP.Submodel.refl _) ()).trans reference
  have ub : L.step signal fault = none := by
    cases h : L.step signal fault with
    | none => rfl
    | some x =>
      obtain ⟨i, v⟩ := (least_defined machine recovery sat Op.signal fault).mp ⟨x, h⟩
      change MaurerWP.Visits computer.step ((paths machine recovery sat i).word.map machine.op)
        ok Op.signal fault at v
      rw [paths_word machine recovery sat i reference] at v
      change MaurerWP.Visits computer.step [Op.signal, Op.clear] ok Op.signal fault at v
      have ne : ok ≠ fault := fun e => Bool.false_ne_true (congrArg (fun s : Flags => s.val false) e)
      simp [MaurerWP.visits_cons, ne] at v
  obtain ⟨t, _, head, _⟩ := (eval_action_iff L signal _).mp run
  have ref := (least_sufficient machine recovery sat).1 Op.signal ok t head
  have eq : fault = t := Option.some.inj ref
  subst t
  have first : L.step signalAndCheckError ok = some fault := head
  have reply : L.read signalAndCheckError fault = true := (L.read_eq_iff ..).mpr rfl
  refine ⟨run, ub, (L.reply_eq_iff ..).mpr ⟨fault, first, rfl⟩, ?_⟩
  change eval L (program signalAndCheckError) ok = none
  simp [program, eval, Tree.ofWord, first, Option.bind, reply, ub]

end Silmaril.Semantics.MaurerControl.Proofs
