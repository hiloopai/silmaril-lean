module

public import Silmaril.Automata.MaurerInstitution.Bridge.Defs
public import Silmaril.Semantics.MaurerWP.Bridge.Thms
import Silmaril.Proofs.Automata.MaurerInstitution.Bridge

/-! Adequacy of the state and reply observations, including undefined behavior. -/

public section

namespace Silmaril.Automata.MaurerInstitution

open Silmaril.Semantics

variable (C : MaurerUB.Computer) (H : MaurerUB.Machine)

theorem partialComputer_run (w : List C.Op) (s : C.State) :
    ((partialComputer C).run w s).map Prod.fst = C.run w s :=
  (partialComputer C).run_fst w s

theorem partialMachine_run (w : List H.A) (s : H.State) :
    ((partialMachine H).run w s).map Prod.fst = H.run w s :=
  (partialMachine H).run_fst w s

theorem partialMachine_replies (w : List H.A) (s : H.State) :
    ((partialMachine H).run w s).map Prod.snd = H.replies w s :=
  Proofs.Automata.MaurerInstitution.partialMachine_replies H w s

theorem partialComputer_ub (w : List C.Op) (s : C.State) :
    (partialComputer C).run w s = none ↔ C.run w s = none :=
  (partialComputer C).run_none_iff w s

theorem partialMachine_ub (w : List H.A) (s : H.State) :
    (partialMachine H).run w s = none ↔ H.run w s = none :=
  (partialMachine H).run_none_iff w s

theorem partialMachine_success (w : List H.A) (s t : H.State) (rs : List Bool) :
    (partialMachine H).run w s = some (t, rs) ↔ H.run w s = some t ∧ H.replies w s = some rs := by
  rw [← partialMachine_run, ← partialMachine_replies]
  cases (partialMachine H).run w s <;> simp [Prod.ext_iff]

/-- Forgetting Boolean replies and interpreting action names give the same model. -/
theorem observe_eq_reduct :
    (partialMachine H).observe (fun _ => ()) = (partialComputer H.computer).reduct (interpret H) :=
  rfl

/-- Translate a state-only sentence to either interface. This includes graph
sentences and strict triples, even if distinct actions share an operation. -/
theorem sat_interpret (φ : Sen Unit (sigOf H.State H.A)) :
    Sat (partialMachine H) (φ.pull (fun _ => ())) ↔
      Sat (partialComputer H.computer) (φ.map (interpret H)) := by
  rw [sat_pull_iff, observe_eq_reduct, sat_map_iff]

theorem partialMachine_triple (p q : H.State → Prop) (w : List H.A) :
    Sat (partialMachine H) (.triple p w q) ↔
      Sat (partialComputer H.computer) (.triple p (w.map H.op) q) :=
  sat_interpret H (.triple p w q)

variable (D : MaurerMachine.Computer) (K : MaurerMachine.Machine)

theorem computer_triple (p q : D.State → Prop) (w : List D.Op) :
    Sat (computer D) (.triple p w q) ↔ ∀ s, p s → q (D.run w s) := by
  rw [sat_triple_iff]
  exact forall_congr' fun s => imp_congr_right fun _ => MaurerWP.wp_computer D w q s

theorem machine_triple (p q : K.State → Prop) (w : List K.A) :
    Sat (machine K) (.triple p w q) ↔ Sat (computer K.computer) (.triple p (w.map K.op) q) :=
  partialMachine_triple (.total K) p q w

theorem machine_run (w : List K.A) (s : K.State) :
    (machine K).run w s = some (K.run w s, K.replies w s) :=
  (partialMachine_success (.total K) w s _ _).2
    ⟨MaurerUB.Machine.total_run K w s, MaurerUB.Machine.total_replies K w s⟩

theorem machine_exact (p q : K.State → Prop) (w : List K.A) (rs : List Bool) :
    Sat (machine K) (.exact p w rs q) ↔ ∀ s, p s → K.replies w s = rs ∧ q (K.run w s) := by
  rw [sat_exact_iff]
  simp only [machine_run, Option.some.injEq, Prod.mk.injEq, and_assoc, exists_eq_left']
  rfl

end Silmaril.Automata.MaurerInstitution
