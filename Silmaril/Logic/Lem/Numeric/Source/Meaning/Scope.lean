module

public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

/-! # Specializing a symbolic source scope without changing its positions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Reconstruction.Expression
open Core (TyEnv TypeModel)

variable {s : Signature} {T : TypeModel}

abbrev names (ls : Locals s) := ls.map Prod.fst

def context (ν : Assignment s.params.sizes.length) (ls : Locals s) :
    Core.Ctx s.params.types.length (names ls).length :=
  fun i => ctx ls ν (i.cast (List.length_map Prod.fst))

/-- Reindexing changes neither the value nor the position of a binder. -/
def env (ν : Assignment s.params.sizes.length) (δ : TyEnv s.params.types.length) (ls : Locals s) :
    @Core.Env _ _ T δ (ctx ls ν) ≃ @Core.Env _ _ T δ (context ν ls) where
  toFun ρ i := ρ (i.cast (List.length_map Prod.fst))
  invFun ρ i := ρ (i.cast (List.length_map Prod.fst).symm)
  left_inv _ := rfl
  right_inv _ := rfl

def place (ν : Assignment s.params.sizes.length) (ls : Locals s) (e : Surface.ExprNode) (a : s.params.Ty) :
    Site s.params.types := ⟨names ls, context ν ls, e, a.erase ν⟩

def two {ps} (x y : Site ps) : Fin 2 → Site ps := Fin.cases x (fun _ => y)

/-- Open annotations and total vector binders. The original pattern, its
complete capture order and the scopes of both initializer and body survive. -/
inductive Scoped (ns : Elaboration.Namespace) (s : Signature) (ν : Assignment s.params.sizes.length) :
    Site s.params.types → {n : Nat} → (Fin n → Site s.params.types) → Type 1 where
  | quant {ls all x bs body} (a : s.params.Ty) :
      ns.constructorAt [x.val] = none → bs.all (Quantifiers.fresh x.val) →
      Scoped ns s ν (place ν ls (.quant all (.name x :: bs) body) .bool)
        (fun _ : Fin 1 => place ν ((x.val, a) :: ls) (Quantifiers.rest all bs body).val .bool)
  | size {ls x} (w : Width s) : LengthOf s.params.sizes (.var x) w →
      Scoped ns s ν (place ν ls (.lengthVar x) .nat) Fin.elim0
  | typed {ls x t a} : TypeIn ns s.params t.val a →
      Scoped ns s ν (place ν ls (.typed x t) a) (fun _ : Fin 1 => place ν ls x.val a)
  | lam {ls p rest x e a b} : Linear ns (p :: rest) → DomainIn ns s.params p x a →
      Scoped ns s ν (place ν ls (.lambda (p :: rest) e) (.arr a b))
        (fun _ : Fin 1 => place ν ((x, a) :: ls) (Elaboration.curry rest e).val b)
  | letIn {ls b x rhs body a t} : Elaboration.bindingRhs b = some (x, rhs) →
      ns.constructorAt [x.val] = none → Scoped ns s ν (place ν ls (.letIn b body) t)
        (two (place ν ls rhs.val a) (place ν ((x.val, a) :: ls) body.val t))
  | patternLam {ls p rest e a b} (c : Capture s a) : Linear ns (p :: rest) → Captures ns s p c →
      Scoped ns s ν (place ν ls (.lambda (p :: rest) e) (.arr a b))
        (fun _ : Fin 1 => place ν (c.scope ls) (Elaboration.curry rest e).val b)
  | patternLet {ls binding p e a b} (c : Capture s a) : binding.head = .value p →
      Linear ns [p] → Captures ns s p c → Scoped ns s ν (place ν ls (.letIn binding e) b)
        (two (place ν ls (Elaboration.annotate binding.annotation binding.body).val a)
          (place ν (c.scope ls) e.val b))
  | matchOne {ls x p e a b} (c : Capture s a) : Linear ns [p] → Captures ns s p c →
      Scoped ns s ν (place ν ls (.cases (some x) [(p, e)]) b)
        (two (place ν ls x.val a) (place ν (c.scope ls) e.val b))
  | functionOne {ls p e a} : Scoped ns s ν (place ν ls (.cases none [(p, e)]) a)
      (fun _ : Fin 1 => place ν ls (.lambda [p] e) a)

variable {ns : Elaboration.Namespace} (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
  (δ : TyEnv s.params.types.length)

noncomputable def Scoped.value : letI := Vector.types T; Handler (Scoped ns s ν) (Site.Value δ)
  | _, _, _, .quant (all := all) (ls := ls) a _ _, cs, ρ =>
    letI := Vector.types T
    Quantifiers.truth all fun x : Core.Val δ (a.erase ν) => cs 0 (env ν δ _ (((env ν δ ls).symm ρ).push x))
  | _, _, _, .size w _, _, _ => w.eval ν
  | _, _, _, .typed _, cs, ρ | _, _, _, .functionOne, cs, ρ => cs 0 ρ
  | _, _, _, .lam (ls := ls) _ _, cs, ρ =>
    letI := Vector.types T
    fun x => cs 0 (env ν δ _ (((env ν δ ls).symm ρ).push x))
  | _, _, _, .letIn (ls := ls) _ _, cs, ρ =>
    letI := Vector.types T
    cs 1 (env ν δ _ (((env ν δ ls).symm ρ).push (cs 0 ρ)))
  | _, _, _, .patternLam (ls := ls) c _ _, cs, ρ =>
    letI := Vector.types T
    fun x => cs 0 (env ν δ _ (c.extend ν ok δ x ls ((env ν δ ls).symm ρ)))
  | _, _, _, .patternLet (ls := ls) c _ _ _, cs, ρ
  | _, _, _, .matchOne (ls := ls) c _ _, cs, ρ =>
    letI := Vector.types T
    cs 1 (env ν δ _ (c.extend ν ok δ (cs 0 ρ) ls ((env ν δ ls).symm ρ)))

end Silmaril.Logic.Lem.Numeric.Source.Meaning
