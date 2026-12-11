module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternThms
public import Silmaril.Logic.Lem.Pattern.Source.Parameters
public import Silmaril.Logic.Lem.Classes.Passing.Thms
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Thms
public import Silmaril.Logic.Lem.Recursion.Targets.Thms

/-! # Closing simultaneous groups from the code for their operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Elaboration Indreln.Binders
open Pattern (Locals)

variable {n k : Nat} {F : Fragment} {D : TypeModel} {g : Store} {s : Scope}
  {sp : Surface.Span} {ts : Surface.Targets}

/-- The code for a body is open in the dictionary arguments. -/
def abstract {a : Ty n} (l : Locals n) : (ds : Locals n) →
    Term F (push l ds).ctx a → Term F l.ctx (Ty.arrows ds.ctx a)
  | [], t => t
  | d :: ds, t => .lam (abstract (d :: l) ds t)

abbrev Refs (F : Fragment) (ds : Locals n) (Γ : Ctx n k) :=
  (i : Fin k) → Term F Fin.elim0 (Ty.arrows ds.ctx (Γ i))

/-- Restore every local peer to its public instance applied to the
same dictionaries, then quantify over the dictionaries again. -/
def restore {Γ : Ctx n k} {a : Ty n} {ds : Locals n} (refs : Refs F ds Γ)
    (t : Term F Γ (Ty.arrows ds.ctx a)) : Term F Fin.elim0 (Ty.arrows ds.ctx a) :=
  let empty : Ctx n 0 := Fin.elim0
  let args := (inner empty ds.ctx).var
  let peer := fun i => Term.apps (rename (outer empty ds.ctx) (refs i)) args
  Classes.abstractArgs ds.ctx (Term.apps (Directives.Inline.subst peer t) args)

namespace Destructure
variable {b} (h : Destructure g s ts b) {M : @Model D F} {O : @Pattern.Observations D}
  (p : Pattern.Pat M h.type) (term : Pattern.Closed F h.type)

/-- Project a *single* initializer at the fields fixed by source typing. -/
def projections (eq : p.scope [] = h.bound) :
    (i : Fin h.bound.length) → Term F Fin.elim0 (h.bound.ctx i) :=
  eq ▸ Pattern.Linker.project p term

def Published (eq : p.scope [] = h.bound) (N : Model h.publish.frag) : Prop :=
  ∀ i, ∃ f : h.publish.known (Pattern.Linker.key s h.bound i) (Pattern.Linker.scheme h.bound i),
    N _ ⟨_, f⟩ = (h.projections p term eq i).value M

end Destructure

namespace Recursive
variable {bs : List Binding} (h : Recursive g s bs) (v : h.header.Index)
  {M : @Model D F} {O : @Pattern.Observations D}

structure Decisions (R : Pattern.Resolver M h.params.length) where
  lists : Pattern.Includes M Lists.model
  arms : ∀ i, Pattern.Source.Arms (ps := h.params) R (h.rows.outer h.header v)
    (Pattern.Expression.packed (h.inputs v i)) (h.rows.arms i)
  child : ∀ i j, ((arms i).sites (h.result v i) j).Code F

variable {h v} {R : Pattern.Resolver M h.params.length} (b : h.Decisions v R)
  (refs : Refs F (h.header.dicts v) (h.header.types v))

def Decisions.decision (i) :=
  Pattern.Source.functionCode R b.lists (h.inputs v i) ((b.arms i).clauses (b.child i))

def Decisions.term (i) : Term F (h.rows.outer h.header v).ctx (h.header.types v i) :=
  (h.arrow v i).symm ▸ b.decision i

def Decisions.sides (i : Fin h.rows.names.length) :=
  let prior := Pattern.Linker.locals h.rows.names (h.header.types v)
  (refs i, restore refs (prior.property.outward (abstract prior.val (h.header.dicts v) (b.term i))))

/-- Primitive pattern equations and the *open* meaning of each emitted
child. No hypothesis about the values of the recursive members. -/
def Decisions.Agrees (ops : PatternOps D) (u : (h.plan (sp := sp) (ts := ts)).Value (D := D)) : Prop :=
  ∀ δ i, (h.patterns v i).Implements (ops δ) (b.arms i) ∧
    HEq (fun j => (b.child i j).eval M δ) (h.rhs u v δ i)

/-- Domain condition for equations at all inputs, including when the
clause matrix is refutable. -/
def Hits (h : Recursive g s bs) (ops : PatternOps D) (v : h.header.Index) : Prop :=
  ∀ δ peers ds i args, ∃ j ρ, (h.patterns v i).Priority (ops δ) (h.env v δ peers ds)
    (Pattern.Expression.pack δ (h.inputs v i) args) j ρ

end Recursive

namespace Relations
open Indreln.Source.Coverage (Slot)
variable {ms : List Surface.Relation} {rs : List Surface.Rule} (h : Relations g s ms rs)
  (v : h.header.Index)

/-- Fix a dictionary instance in the earlier signature. This signature
may itself contain formal dictionary symbols. -/
structure Code (F : Fragment) where
  dict : ∀ i, Term F Fin.elim0 ((h.header.dicts v).ctx i)
  child : ∀ x : Slot rs, Term F (h.site x v).ctx (h.required v x)

variable {h v} (b : h.Code v F)

def Code.operand (x : Slot rs) :
    Term F (under (Indreln.predicateTypes (h.sig v)) (h.rule v x.1).locals) (h.required v x) :=
  let prior := Pattern.Linker.locals (Indreln.Source.Positive.names ms (rs.get x.1))
    (Indreln.Source.Positive.ctx (h.sig v) (h.rule v x.1).locals)
  let body := (Pattern.Linker.scope _).property.inward (b.child x)
  let f := abstract prior.val (h.header.dicts v) body
  let args := fun i => rename (Γ := Fin.elim0) (Δ := prior.val.ctx) (fun j => j.elim0) (b.dict i)
  Indreln.Source.Positive.toCore (Indreln.Source.Positive.width ms (rs.get x.1))
    (prior.property.outward (Term.apps f args))

def Code.rule (i : Fin rs.length) : Indreln.Positive.Clause F (h.sig v) :=
  ⟨⟨_, (h.rule v i).locals⟩, b.operand ⟨i, none⟩,
    ⟨(h.rule v i).member, fun j => b.operand ⟨i, some (j.cast (h.rule v i).arity.symm)⟩⟩⟩

def Code.clauses := List.ofFn b.rule

variable (M : @Model D F) (δ : TyEnv h.params.length)
  (u : (h.plan (sp := sp) (ts := ts)).Value (D := D))

def Code.dicts := fun i => (b.dict i).value M δ

def Code.Agrees : Prop := ∀ x, (b.child x).eval M δ = h.value u v x δ

end Relations

variable {v : Store}

/-- Local sufficient certificates. Operand agreement is open in all
locals. Recursion additionally needs a solution, relations need a
monotone operator, and pattern exports need an initializer hit. -/
def Rule.Realized {t d p plan} (r : Rule t g s d p v plan) (ops : PatternOps D)
    (_before : @Model D g.frag) (after : Model v.frag)
    (_qbefore : Model (Qualified.fragment g)) (qafter : Model (Qualified.fragment v))
    (u : plan.Value (D := D)) : Prop :=
  match r with
  | .pattern h _ =>
    ∃ (F : Fragment) (M : Model F) (O : @Pattern.Observations D)
      (pat : @Pattern.Pat D O F _ M h.type) (term : Pattern.Closed F h.type) (eq : pat.scope [] = h.bound),
      (∀ δ, Patterns.Implements (ops δ) h.pat.tree pat) ∧
      (∀ δ, term.value M δ = u (0 : Fin 1) () δ (fun i => i.elim0)) ∧
      h.Published pat term eq after ∧ Pattern.Linker.Hits pat term
  | .recursive h _ =>
    ∀ ν, ∃ (F : Fragment) (M : Model F) (O : @Pattern.Observations D)
      (R : @Pattern.Resolver D O F M h.params.length) (b : h.Decisions ν R)
      (refs : Refs F (h.header.dicts ν) (h.header.types ν)),
      (∀ δ, h.header.Public s h.rows.names.get after qafter δ ν (fun i => (refs i).value M δ)) ∧
      b.Agrees ops u ∧ h.Hits ops ν ∧ Recursion.ClosedTargets (b.sides refs) M
  | .relations h a _ => a.Auxiliary u after ∧
    ∀ ν δ, ∃ xs, h.header.Public s (Indreln.Source.memberNames _) after qafter δ ν xs ∧
      ∀ ds, ∃ (F : Fragment) (M : Model F) (b : h.Code ν F),
        b.dicts M δ = ds ∧ b.Agrees M δ u ∧ Monotone (Indreln.Positive.consequences M δ b.clauses) ∧
        ∀ i, h.predicates ν δ (h.header.apply ν δ xs ds) i =
          (Indreln.Positive.Compile.declaration b.clauses i).value (Indreln.Compile.model M) δ

end Silmaril.Logic.Lem.Reconstruction.Language.Groups
