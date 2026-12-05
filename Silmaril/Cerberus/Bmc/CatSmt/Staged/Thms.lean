module

public import Silmaril.Cerberus.Bmc.CatSmt.Staged.Defs
import Silmaril.Proofs.Cerberus.Bmc.CatSmt.Staged.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CatSmt.Staged

open Cat Silmaril.Logic.Smt
open FiniteGuarded (TermMatrix)
open FiniteGuarded.Staged (Block Sorted Agrees Evaluates)

variable {c : Context} {ρ τ : Model} {n : Nat} {ks : List (Fin n)} {r : TermMatrix n}
  {ι : Inputs n} {η : Env n} {α : Type} {ts : α → TermMatrix n} {rs : α → Matrix n}

/-- Previously defined terms and check results keep their values when the model
agrees on the previous declarations. -/
theorem push_eval (b : Block c.decls ks r) (ha : Agrees c.decls ρ τ) {t : Term} {v : Val}
    (he : t.eval c.decls ρ = some v) : t.eval (c.push b).decls τ = some v :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.push_eval b ha he

/-- In particular, primitive input interpretations survive adding a block. -/
theorem push_interprets (b : Block c.decls ks r) (ha : Agrees c.decls ρ τ) (h : Interprets c.decls ρ ι η) :
    Interprets (c.push b).decls τ ι η :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.push_interprets b ha h

/-- Boolean evaluability composes even when some equations are false. -/
theorem push_defined (b : Block c.decls ks r) (hs : Sorted (c.push b).decls ρ) (hd : c.Defined ρ)
    {v : Matrix n} (hi : Evaluates c.decls ρ r v) : (c.push b).Defined ρ :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.push_defined b hs hd hi

/-- In a model where the earlier equations are Boolean in their own context,
flattened satisfaction is exactly satisfaction of both blocks. -/
theorem push_holds_iff (b : Block c.decls ks r) (hd : c.Defined ρ) :
    (c.push b).Holds ρ ↔ c.Holds ρ ∧ b.Holds ρ :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.push_holds_iff b hd

/-- Extend a model of the prefix to a model of the flattened equations. -/
theorem push_extend (b : Block c.decls ks r) (h : c.Holds ρ) {v : Matrix n}
    (hi : Evaluates c.decls ρ r v) : (c.push b).Holds (b.extend ρ v) ∧ Agrees c.decls ρ (b.extend ρ v) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.push_extend b h hi

/-- Evaluate the prepared simple binding or the guarded base of a closure. -/
theorem eval_bindingInput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a)) (e : Expr α) :
    Evaluates c.decls ρ (bindingInput ι ts e) (bindingValue η rs e) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.eval_bindingInput h href e

/-- Evaluate the guarded check operand before any closure. -/
theorem eval_checkInput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a))
    (e : SimpleExpr α) : Evaluates c.decls ρ (checkInput ι ts e) (checkValue η rs e) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.eval_checkInput h href e

/-- The named output has the original prepared binding semantics, including
endpoint filtering and a star identity only at active vertices. -/
theorem eval_bindingOutput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a))
    (e : Expr α) (b : BindingBlock c ι ts e) (hb : b.Holds ρ) :
    Evaluates (c.push b).decls ρ (bindingOutput b) (e.evalBinding η rs) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.eval_bindingOutput h href e b hb

/-- The output check has the original CAT Boolean result, including false
results; acyclicity reads the diagonal of the staged closure. -/
theorem eval_checkOutput (h : Interprets c.decls ρ ι η) (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a))
    (k : CheckKind) (e : SimpleExpr α) (b : CheckBlock c ι ts k e) (hb : b.Holds ρ) :
    (checkOutput b).eval (c.push b).decls ρ = some (.bool (k.test ((e.eval η rs).guard η.active))) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.eval_checkOutput h href k e b hb

/-- A model of the prefix extends to the checked binding and exposes a
matrix that later bindings may reference. -/
theorem extend_binding (hc : c.Holds ρ) (h : Interprets c.decls ρ ι η)
    (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a)) (e : Expr α) (b : BindingBlock c ι ts e) :
    let τ := b.extend ρ (bindingValue η rs e)
    (c.push b).Holds τ ∧ Agrees c.decls ρ τ ∧
      Evaluates (c.push b).decls τ (bindingOutput b) (e.evalBinding η rs) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.extend_binding hc h href e b

/-- A model of the prefix extends to the defining equations of the check,
with the original Boolean verdict. This does not assert that verdict. -/
theorem extend_check (hc : c.Holds ρ) (h : Interprets c.decls ρ ι η)
    (href : ∀ a, Evaluates c.decls ρ (ts a) (rs a)) (k : CheckKind) (e : SimpleExpr α) (b : CheckBlock c ι ts k e) :
    let τ := b.extend ρ (checkValue η rs e)
    (c.push b).Holds τ ∧ Agrees c.decls ρ τ ∧
      (checkOutput b).eval (c.push b).decls τ = some (.bool (k.test ((e.eval η rs).guard η.active))) :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.extend_check hc h href k e b

/-- The local resolver preserves the loader's reserved-name, duplicate and
body-resolution errors in the same priority order. -/
theorem resolve_binding_eq (env : BindingsOf α) (b : Binding) (interpret : Expr α → α) :
    (resolveBinding env b).map (fun e => (b.name, interpret e) :: env) = Binding.extend interpret env b :=
  Proofs.Cerberus.Bmc.CatSmt.Staged.resolve_binding_eq env b interpret

end Silmaril.Cerberus.Bmc.CatSmt.Staged
