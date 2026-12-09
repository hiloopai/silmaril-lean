module

public import Silmaril.Cerberus.Bmc.CatSmt.Defs
import Silmaril.Proofs.Cerberus.Bmc.CatSmt.Script

public section
namespace Silmaril.Cerberus.Bmc.CatSmt

open Cat Silmaril.Logic.Smt
open FiniteGuarded (TermMatrix)

/-- A finite disjunction of conjunctions holds exactly when one listed branch
holds. Every listed term must evaluate to a Boolean, including in losing branches. -/
theorem eval_any_all_iff {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    (xs : List α) (terms : α → List Term)
    (h : ∀ x ∈ xs, ∀ t ∈ terms x, ∃ b, t.eval Γ ρ = some (.bool b)) :
    (anyTerms (xs.map fun x => allTerms (terms x))).eval Γ ρ = some (.bool true) ↔
      ∃ x ∈ xs, ∀ t ∈ terms x, t.eval Γ ρ = some (.bool true) :=
  Proofs.eval_any_all_iff xs terms h

/-- Packaging declarations and assertions preserves their evaluation context. -/
theorem script_holds_terms (Γ : List (String × Ty)) (ts : List Term) (ρ : Model) :
    (script Γ ts).Holds ρ ↔ (∀ d ∈ Γ, (ρ d.1).hasSort d.2 = true) ∧
      ∀ t ∈ ts, t.eval Γ ρ = some (.bool true) :=
  Proofs.script_holds_terms Γ ts ρ

/-- Evaluate a compiled set membership against the raw CAT universe. -/
theorem eval_setTerm {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {ι : Inputs n} {η : Env n}
    (h : Interprets Γ ρ ι η) (s : SetExpr) (a : Fin n) :
    (setTerm ι a s).eval Γ ρ = some (.bool (s.eval η a)) := Proofs.evalSet h s a

/-- Raw relations match CAT before masking endpoints; composition still masks its pivot. -/
theorem eval_simpleTerms {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) {ts : α → TermMatrix n} {rs : α → Matrix n}
    (href : ∀ x a b, (ts x a b).eval Γ ρ = some (.bool (rs x a b))) (e : SimpleExpr α) (a b : Fin n) :
    (simpleTerms ι ts e a b).eval Γ ρ = some (.bool (e.eval η rs a b)) :=
  Proofs.evalSimple h href e a b

/-- Prepared binding cells (including outer `+` and `*` and endpoint filters) preserve evaluation. -/
theorem eval_bindingTerms {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {α : Type}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η) {ts : α → TermMatrix n} {rs : α → Matrix n}
    (href : ∀ x a b, (ts x a b).eval Γ ρ = some (.bool (rs x a b))) (e : Expr α) (a b : Fin n) :
    (bindingTerms ι ts e a b).eval Γ ρ = some (.bool (e.evalBinding η rs a b)) :=
  Proofs.evalBinding h href e a b

/-- Interpret one check on a matrix whose cells already have a Boolean interpretation. -/
theorem eval_checkTerm {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {ts : TermMatrix n} {rs : Matrix n}
    (hr : ∀ a b, (ts a b).eval Γ ρ = some (.bool (rs a b))) (k : CheckKind) :
    (checkTerm k ts).eval Γ ρ = some (.bool (k.test rs)) := Proofs.evalCheck hr k

/-- Reading a named compiled cell agrees with the CAT binding, including
resolver errors. This observation does not add any solver assertions. -/
theorem eval_compileNamed {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {ι : Inputs n} {η : Env n}
    (h : Interprets Γ ρ ι η) (p : Program) (k : Name) (a b : Fin n) :
    (compileNamed p ι k).map (fun ts => (ts a b).eval Γ ρ) =
      (p.evalBindings η >>= fun bs => bs.require k).map (fun r => some (.bool (r a b))) :=
  Proofs.evalNamed h p k a b

/-- Check results agree in source order. Name and binding errors also agree. -/
theorem eval_compileChecks {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {ι : Inputs n} {η : Env n}
    (h : Interprets Γ ρ ι η) (p : Program) :
    (compileChecks p ι).map (List.map (Term.eval Γ ρ)) =
      (p.evalChecks η).map (List.map (some ∘ Val.bool)) := Proofs.evalChecks h p

/-- For a model interpreting the input terms, the generated script holds exactly when
its declarations have the right sorts and every ordinary CAT check passes. -/
theorem script_holds_iff {n : Nat} {p : Program} {Γ : List (String × Ty)} {ρ : Model}
    {ι : Inputs n} {η : Env n} (h : Interprets Γ ρ ι η)
    {ts : List Term} (hc : compileChecks p ι = .ok ts) :
    (script Γ ts).Holds ρ ↔
      (Γ.all fun d => (ρ d.1).hasSort d.2) = true ∧
      ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true := Proofs.holds_iff h hc

/-- Restricted satisfiability correspondence: assume every sort-respecting model
interprets the primitive terms. This does not assert that those terms can realize
arbitrary environments, or that a compatible environment comes from a C execution. -/
theorem script_sat_iff {n : Nat} {p : Program} {Γ : List (String × Ty)} {ι : Inputs n}
    {ts : List Term} (hc : compileChecks p ι = .ok ts)
    (total : ∀ ρ : Model, (Γ.all fun d => (ρ d.1).hasSort d.2) = true → ∃ η, Interprets Γ ρ ι η) :
    (script Γ ts).Sat ↔ ∃ (η : Env n) (ρ : Model), Interprets Γ ρ ι η ∧
      (Γ.all fun d => (ρ d.1).hasSort d.2) = true ∧
      ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true := Proofs.sat_iff hc total

/-- Unit preflight has exactly the original resolver errors. On success,
lookups while interpreting the original syntax agree with resolved references. -/
theorem evalChecks_preflight {n : Nat} (p : Program) (η : Env n) :
    p.evalChecks η = ((p.checkWith (fun _ => ()) (fun _ _ => ())).map fun _ =>
      let bs := p.bindings.foldl (fun bs b =>
        (b.name, b.body.evalBinding η (fun k => (bs.lookup k).getD (fun _ _ => false))) :: bs) []
      p.constraints.map (fun c => c.kind.test ((c.body.eval η (fun k =>
        (bs.lookup k).getD (fun _ _ => false))).guard η.active))) :=
  Proofs.evalChecks_preflight p η

end Silmaril.Cerberus.Bmc.CatSmt
