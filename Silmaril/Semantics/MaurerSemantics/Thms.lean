module

public import Silmaril.Semantics.MaurerSemantics.Defs
public import Silmaril.Semantics.MaurerWP.Thms
public import Silmaril.Semantics.SOS.Thms
public import Silmaril.Semantics.Relational.UB.WP.Thms
import Silmaril.Proofs.Semantics.MaurerSemantics.Execution
import Silmaril.Proofs.Semantics.MaurerSemantics.Rules
import Silmaril.Proofs.Semantics.MaurerSemantics.Denotation

/-! Finite-word adequacy. A successful word has one result in all three
presentations. An undefined word reaches operational UB, derives an explicit
UB judgment and denotes catastrophic top. -/

public section

namespace Silmaril.Semantics.MaurerSemantics

open MaurerWP Operational Silmaril.Relational.UB
universe u v
variable {α : Type u} {σ : Type v} (m : Model α σ)

/-! ## Prefixes and executable exploration -/

theorem next_correct (c : Config α σ) (a : α) (d : Config α σ) :
    (a, d) ∈ next m c ↔ (lts m).Tr c a d := Proofs.next_correct m c a d

/-- The complete enumerator requires neither finite states nor decidable equality. -/
@[expose] def enumerator : Enumerator (lts m) := ⟨next m, next_correct m⟩

theorem mTr_iff (w p q : List α) (s t : σ) :
    (lts m).MTr (w, s) p (q, t) ↔ w = p ++ q ∧ run m p s = some t :=
  Proofs.mTr_iff m w p q s t

theorem execution_iff (w p q : List α) (s t : σ) :
    (∃ states, (lts m).Execution (w, s) p (q, t) states) ↔
      w = p ++ q ∧ run m p s = some t := by
  rw [← Cslib.LTS.mTr_iff_execution, mTr_iff]

theorem explore_iff (k : Nat) (w p q : List α) (s t : σ) :
    (p, (q, t)) ∈ explore (next m) k (w, s) ↔
      p.length = k ∧ w = p ++ q ∧ run m p s = some t :=
  ((enumerator m).mem_explore_iff k (w, s) p (q, t)).trans
    (and_congr_right fun _ => mTr_iff m w p q s t)

theorem reach_iff (w q : List α) (s t : σ) :
    (smallStep m).toOpSem.Reach (w, s) (q, t) ↔
      ∃ p, w = p ++ q ∧ run m p s = some t := Proofs.reach_iff m w q s t

/-! ## Complete executions and safety -/

theorem may_iff (w : List α) (s : σ) (o : Outcome σ) :
    (program m).May (w, s) o ↔ ∃ t, run m w s = some t ∧ o = .returned t := by
  simpa [program, HasOpSem.May] using Proofs.may_iff m w s o

@[simp] theorem returns_iff (w : List α) (s t : σ) :
    (program m).May (w, s) (.returned t) ↔ run m w s = some t := by simp [may_iff]

@[simp] theorem no_trap (w : List α) (s : σ) : ¬ (program m).May (w, s) .trap := by
  simp [may_iff]

@[simp] theorem ub_iff (w : List α) (s : σ) :
    (program m).UBReachable (w, s) ↔ run m w s = none := by
  simpa [program, HasOpSem.UBReachable] using Proofs.ub_iff m w s

theorem first_undefined (w : List α) (s : σ) :
    (program m).UBReachable (w, s) ↔
      ∃ p a q t, w = p ++ a :: q ∧ run m p s = some t ∧ m a t = none :=
  (ub_iff m w s).trans (Proofs.first_undefined m w s)

@[simp] theorem safeAt_iff (w : List α) (s : σ) :
    (smallStep m).SafeAt (w, s) ↔ run m w s ≠ none := not_congr (Proofs.ub_iff m w s)

theorem detFrom (c : Config α σ) : (smallStep m).toOpSem.DetFrom c := Proofs.detFrom m c

theorem terminalDiscipline : (smallStep m).toOpSem.TerminalDiscipline := by
  rintro c _ ⟨empty, _⟩ d ⟨a, edge, _⟩
  cases empty.symm.trans edge

theorem not_stuck (w : List α) (s : σ) : ¬ (smallStep m).Stuck (w, s) :=
  Proofs.not_stuck m w s

theorem not_diverges (w : List α) (s : σ) : ¬ (smallStep m).toOpSem.Diverges (w, s) :=
  Proofs.not_diverges m w s

theorem returns_append (p q : List α) (s t : σ) :
    (program m).May (p ++ q, s) (.returned t) ↔
      ∃ x, (program m).May (p, s) (.returned x) ∧ (program m).May (q, x) (.returned t) := by
  simp only [returns_iff, run_append_some]

theorem ub_append (p q : List α) (s : σ) :
    (program m).UBReachable (p ++ q, s) ↔ (program m).UBReachable (p, s) ∨
      ∃ x, (program m).May (p, s) (.returned x) ∧ (program m).UBReachable (q, x) := by
  cases h : run m p s <;> simp [run_append, h]

/-! ## Positive SOS rules -/

@[simp] theorem derives_iff (w : List α) (s : σ) (r : Option σ) :
    SOS.Derives (rules m) ((w, s), r) ↔ run m w s = r := Proofs.derives_iff m w s r

theorem derives_return (w : List α) (s t : σ) :
    SOS.Derives (rules m) ((w, s), some t) ↔ (program m).May (w, s) (.returned t) := by simp

theorem derives_ub (w : List α) (s : σ) :
    SOS.Derives (rules m) ((w, s), none) ↔ (program m).UBReachable (w, s) := by simp

theorem derives_append (p q : List α) (s : σ) (r : Option σ) :
    SOS.Derives (rules m) ((p ++ q, s), r) ↔
      (SOS.Derives (rules m) ((p, s), none) ∧ r = none) ∨
      ∃ x, SOS.Derives (rules m) ((p, s), some x) ∧ SOS.Derives (rules m) ((q, x), r) := by
  cases h : run m p s <;> simp [run_append, h, eq_comm]

/-! ## Denotation, predicate transformers and refinement -/

theorem denote_eq (w : List α) (s : σ) : denote m w s = result (run m w s) :=
  Proofs.denote_eq m w s

theorem denote_append (p q : List α) (s : σ) :
    denote m (p ++ q) s = Catastrophic.bind (denote m p s) (denote m q) := by
  cases h : run m p s <;> simp [denote_eq, run_append, h, result]

theorem denote_return (w : List α) (s t : σ) :
    denote m w s = Catastrophic.pure t ↔ (program m).May (w, s) (.returned t) := by
  cases h : run m w s <;> simp [denote_eq, h, result, Catastrophic.pure_injective.eq_iff,
    Ne.symm (Catastrophic.pure_ne_top t)]

theorem denote_ub (w : List α) (s : σ) :
    denote m w s = ⊤ ↔ (program m).UBReachable (w, s) := by
  cases h : run m w s <;> simp [denote_eq, h, result]

theorem wp_iff (w : List α) (Q : σ → Prop) (s : σ) :
    Catastrophic.wp Q (denote m w s) ↔ wp m w Q s := Proofs.wp_iff m w Q s

theorem nonemptyWp_iff (w : List α) (Q : σ → Prop) (s : σ) :
    Catastrophic.nonemptyWp Q (denote m w s) ↔ wp m w Q s := by
  cases h : run m w s <;> simp [denote_eq, result, wp, h]

theorem wp_operational (w : List α) (Q : σ → Prop) (s : σ) :
    wp m w Q s ↔ (smallStep m).SafeAt (w, s) ∧
      ∀ t, (program m).May (w, s) (.returned t) → Q t := by
  cases h : run m w s <;> simp [wp, h]

/-- The implementation extends the defined steps of the specification. -/
theorem safeRefines_iff (n : Model α σ) :
    (smallStep n).SafeRefines (smallStep m) ↔ Submodel m n := Proofs.safeRefines_iff m n

/-- Lower in the catastrophic order means more defined on these models. -/
theorem submodel_iff_le (n : Model α σ) :
    Submodel m n ↔ ∀ w s, denote n w s ≤ denote m w s := Proofs.submodel_iff_le m n

end Silmaril.Semantics.MaurerSemantics
