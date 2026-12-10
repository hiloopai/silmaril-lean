module

public import Silmaril.Calculi.ForspLisp.Spec
public import Silmaril.Calculi.ForspLisp.Demo
import Silmaril.Proofs.Calculi.ForspLisp.Correctness
import Silmaril.Proofs.Calculi.ForspLisp.Profiles
import Silmaril.Proofs.Calculi.ForspLisp.Text

/-! # Correctness of Lisp in Forsp -/

public section
namespace Silmaril.Calculi.ForspLisp

variable {p q : Profile} {n m : Nat} {e : Datum} {s t : State} {v : Value}

/-- No primitive can transfer control using `force` or `compute`. -/
theorem Host.handler_local (a : Host.Prim) (st : Forsp.ListStore Host.Name Host.Cell Host.Prim Unit) :
    (Host.handler p a st).1 = .next ∨ ∃ f, (Host.handler p a st).1 = .fail f := by
  cases a <;> simp only [Host.handler, Forsp.pushName, Forsp.popName] <;> grind

/-- The shared Forsp reader reconstructs the exact interpreter object. -/
theorem Host.readSource_eq : Host.readSource = .ok [Host.interpreter] :=
  Proofs.source

/-- Exact final host store for every sufficient host budget. This also covers
an exhausted guest budget, malformed Lisp, primitive failures and closures. -/
theorem run_start (h : Host.budget n ≤ m) :
    Forsp.run Host.rules (Host.handler p) m (Host.start n e) =
      Host.output (run p n (.start e)) :=
  Proofs.sufficient (Proofs.fromStart p n e) h

theorem interpret_eq (p : Profile) (n : Nat) (e : Datum) :
    interpret p n e = some (run p n (.start e)) := by
  unfold interpret
  rw [run_start (Nat.le_refl _)]
  rfl

/-- Execution of the literal Forsp source on Lisp text. Reader errors propagate. -/
theorem evalText_eq (p : Profile) (n : Nat) (src : String) :
    evalText p n src = (read src).map (fun e => run p n (.start e)) :=
  Proofs.text p n src

/-- Arbitrary resumption needs no reachability or well-formedness premise. -/
theorem run_resume (h : Host.budget n ≤ m) :
    Forsp.run Host.rules (Host.handler p) m (Host.resume n s) =
      Host.output (run p n s) :=
  Proofs.sufficient (Proofs.fromState p n s) h

theorem run_add (p : Profile) (n m : Nat) (s : State) :
    run p (n + m) s = run p m (run p n s) :=
  Proofs.runAdd p n m s

/-- Link complete relational host runs to the executable Forsp observer. -/
theorem Host.observes_run_iff {c : Host.Config} :
    Host.Observes p c t ↔ ∃ m, Host.observe (Forsp.run Host.rules (Host.handler p) m c) = some t :=
  Proofs.observesRun

/-- Soundness for *any* completed host run and completeness for every
bounded guest observation. -/
theorem observes_start_iff :
    Host.Observes p (Host.start n e) t ↔ run p n (.start e) = t :=
  Proofs.observesIff (Proofs.fromStart p n e)

theorem observes_resume_iff :
    Host.Observes p (Host.resume n s) t ↔ run p n s = t :=
  Proofs.observesIff (Proofs.fromState p n s)

/-- All finite prefixes, including errors, have a corresponding host execution. -/
theorem reaches_iff :
    Reaches p (.start e) t ↔ ∃ n, Host.Observes p (Host.start n e) t := by
  simp only [Proofs.reachesIff, observes_start_iff]

/-- Finite successful evaluation in either direction, with neither fuel fixed. -/
theorem succeeds_iff :
    Reaches p (.start e) (.done v) ↔
      ∃ n m, Host.observe (Forsp.run Host.rules (Host.handler p) m (Host.start n e)) =
        some (.done v) := by
  simp only [reaches_iff, Host.observes_run_iff]

/-- Adding names can change an observation only if the smaller profile
reports an unbound name. -/
theorem Extends.run (h : Extends p q) (n : Nat) (s : State) :
    run p n s = run q n s ∨ ∃ x, run p n s = .error (.unbound x) :=
  Proofs.runExtends h n s

/-- Cross-profile preservation at the same guest budget, even for closure results. -/
theorem Extends.observes (h : Extends p q) (hv : Host.Observes p (Host.start n e) (.done v)) :
    Host.Observes q (Host.start n e) (.done v) :=
  observes_start_iff.mpr (Proofs.preserves h (observes_start_iff.mp hv))

theorem Profiles.extends_extend (p extra : Profile) : Extends p (Profiles.extend p extra) := by
  intro x op hx
  simp [Profiles.extend, hx]

theorem Profiles.extends_lists : Extends Profiles.lists Profiles.extended :=
  Profiles.extends_extend _ _

/-- Kernel-checked result of the recursive text demo with integer primitives. -/
theorem Demo.factorial_five :
    evalText Profiles.extended 206 Demo.factorial = .ok (.done (.datum (.num 120))) :=
  Proofs.factorial

/-- Every bounded observation of the self-loop is live, for any primitive profile. -/
theorem Demo.spin_live (p : Profile) (n : Nat) :
    ∃ s, evalText p n Demo.spin = .ok s ∧ s.terminal = false :=
  Proofs.spin p n

end Silmaril.Calculi.ForspLisp
