module

public import Silmaril.Formats.Parser.Bounded.Defs
public import Silmaril.Formats.Parser.Relation.Thms
import Silmaril.Proofs.Formats.Parser.Bounded

@[expose] public section

/-!
# Bounded parser families: theorems

Soundness of reported verdicts, refinement and precision as support inclusion,
stability from precision and determinism, and the union of supports.  The union
is always contained in the intended relation; it equals it exactly when the
family is `Exhaustive`.
-/

namespace Silmaril.Formats.Parser.Bounded

open Silmaril.Formats.Parser

universe u v w

variable {S : Type u} {I : Type v} {A : Type w}

namespace Family

variable (F : Family S I A)

theorem sound_success {i : I} {s : S} {a : A}
    (h : F.run i s = .success a) : F.intended s a :=
  F.sound i s a h

theorem reject_excludes_success {i : I} {s : S}
    (h : F.run i s = .rejected) : ¬ ∃ a, F.intended s a :=
  fun ⟨a, ha⟩ => F.certifiedReject i s h a ha

theorem support_le_intended (i : I) : F.support i ≤ FixedAST.of F.intended :=
  fun s a h => F.sound i s a h

theorem refines_support {G : Family S I A} (h : F.Refines G) (i : I) :
    F.support i ≤ G.support i :=
  fun s a ha => h i s a ha

theorem precise_support {i j : I} (h : F.Precise i j) :
    F.support i ≤ F.support j :=
  fun s a ha => h s a ha

/-- A precise, deterministic family never changes an AST it has already reported. -/
theorem stable_of_precise {i j : I} (precise : F.Precise i j) (det : F.Deterministic)
    {s : S} {a b : A} (hi : F.run i s = .success a) (hj : F.run j s = .success b) :
    a = b :=
  det j s a b (precise s a hi) hj

theorem mem_iSup_support {s : S} {a : A} :
    (⨆ i, F.support i).rel s a ↔ ∃ i, F.run i s = .success a :=
  ParseAST.iSup_apply (fun i => Outcome.successRel (F.run i)) s a

theorem iSup_support_le_intended : (⨆ i, F.support i) ≤ FixedAST.of F.intended :=
  iSup_le F.support_le_intended

/-- The union of supports is the intended relation exactly under exhaustion. -/
theorem iSup_support_eq_intended_iff :
    (⨆ i, F.support i) = FixedAST.of F.intended ↔ F.Exhaustive :=
  Proofs.Formats.Parser.Bounded.iSup_support_eq_intended_iff F

@[simp] theorem addLevel_run_none (runNew : S → Outcome A)
    (soundNew : ∀ s a, runNew s = .success a → F.intended s a)
    (rejectNew : ∀ s, runNew s = .rejected → ∀ a, ¬ F.intended s a) (s : S) :
    (F.addLevel runNew soundNew rejectNew).run none s = runNew s := rfl

@[simp] theorem addLevel_run_some (runNew : S → Outcome A)
    (soundNew : ∀ s a, runNew s = .success a → F.intended s a)
    (rejectNew : ∀ s, runNew s = .rejected → ∀ a, ¬ F.intended s a) (i : I) (s : S) :
    (F.addLevel runNew soundNew rejectNew).run (some i) s = F.run i s := rfl

end Family

end Silmaril.Formats.Parser.Bounded
