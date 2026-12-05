module

public import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Defs
import Silmaril.Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary

open Cat Silmaril.Logic.Smt
open FiniteGuarded.Staged (Sorted Agrees)

variable {n : Nat} {ι : Inputs n} {η : Env n} {ρ : Model} {p : Program} {Γ : List (String × Ty)}

/-- The Unit preflight has the original ordinary resolver errors. After success,
the ordered interpretation of source references gives the original verdicts. -/
theorem preflight_correct (p : Program) (η : Env n) :
    p.evalChecks η = (preflight p).map (fun _ => ordered η [] (instructions p)) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.preflight_correct p η

/-- Every CAT error is returned before checking any stage names. -/
theorem cat_error (p : Program) (Γ : List (String × Ty)) (ι : Inputs n) (names : Allocator n) (e : Cat.Error) :
    compile p Γ ι names = .error (.cat e) ↔ preflight p = .error e :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.cat_error p Γ ι names e

/-- The staged compiler returns exactly the original CAT errors, independent
of the supplied names or Boolean environment. -/
theorem cat_error_iff (p : Program) (Γ : List (String × Ty)) (ι : Inputs n) (names : Allocator n) (e : Cat.Error)
    (η : Env n) : compile p Γ ι names = .error (.cat e) ↔ p.evalChecks η = .error e :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.cat_error_iff p Γ ι names e η

/-- Staging appends fresh declarations after the original context. -/
theorem declarations_prefix (c : Compiled p Γ ι) : Γ <+: c.trace.final.decls :=
  (Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.prefixes c.trace).1

/-- A sorted model of the final equations projects to the ordered original
verdicts. No hypothesis of intermediate satisfaction is needed. -/
theorem project (c : Compiled p Γ ι) (h : Interprets Γ ρ ι η) (hf : c.trace.final.Holds ρ) :
    Sorted Γ ρ ∧ ∃ bs, p.evalChecks η = .ok bs ∧
      c.trace.checks.map (Term.eval c.trace.final.decls ρ) = bs.map (some ∘ Val.bool) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.project c h hf

/-- A sorted model interpreting the original inputs extends to all defining
equations, preserves original declarations, and gives the ordered verdicts. -/
theorem extend (c : Compiled p Γ ι) (hs : Sorted Γ ρ) (h : Interprets Γ ρ ι η) :
    let τ := c.trace.extend η [] ρ
    c.trace.final.Holds τ ∧ Agrees Γ ρ τ ∧ Interprets Γ τ ι η ∧
      ∃ bs, p.evalChecks η = .ok bs ∧ c.trace.checks.map (Term.eval c.trace.final.decls τ) = bs.map (some ∘ Val.bool) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.extend c hs h

/-- The full staged script asserts both the definitions and the ordered
ordinary check predicates. Diagnostics and UB are not part of this contract. -/
theorem script_holds_iff (c : Compiled p Γ ι) (h : Interprets Γ ρ ι η) : c.script.Holds ρ ↔
    c.trace.final.Holds ρ ∧ ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.script_holds_iff c h

/-- A passing interpreted original model extends to a model of the full script
without changing the original declarations. -/
theorem script_extension (c : Compiled p Γ ι) (hs : Sorted Γ ρ) (h : Interprets Γ ρ ι η)
    (hp : ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true) :
    (c.script.Holds (c.trace.extend η [] ρ)) ∧ Agrees Γ ρ (c.trace.extend η [] ρ) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary.script_extension c hs h hp

end Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary
