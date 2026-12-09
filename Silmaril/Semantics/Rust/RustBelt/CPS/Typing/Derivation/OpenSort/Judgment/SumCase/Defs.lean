module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

def Path.rootValue : Path Γ → Val Γ
  | .root value => value
  | .offset path _ => path.rootValue

/-- Render the path with a lexical name for its value root. -/
def Path.withRoot (name : String) : Path Γ → Expr
  | .root _ => .var name
  | .offset path k => .binOp .offset (path.withRoot name) (.lit (.int k))

def Types.ofList : (types : List (Ty Γ)) → Types Γ types.length
  | [] => .nil
  | ty :: types => .cons ty (Types.ofList types)

def Ty.sumOf (types : List (Ty Γ)) : Ty Γ :=
  .sum (Types.ofList types)

/-- Each arm carries the type at the same tag index. Closing the common
lexical table also supplies the value at the root of the scrutinee path. -/
structure SumCaseSite (Γ : List VarSort) where
  path : Path Γ
  rootName : String
  captures : List (String × Val Γ)
  arms : List (Ty Γ × Expr)
  closed : (Expr.case (.read .na1 (path.withRoot rootName)) (arms.map Prod.snd)).Closed
    ((captures ++ [(rootName, path.rootValue)]).map Prod.fst)

def SumCaseSite.bindings (site : SumCaseSite Γ) : List (String × Val Γ) :=
  site.captures ++ [(site.rootName, site.path.rootValue)]

def SumCaseSite.code (site : SumCaseSite Γ) : Code Γ :=
  .template (.case (.read .na1 (site.path.withRoot site.rootName)) (site.arms.map Prod.snd))
    site.bindings site.closed

def SumCaseSite.sumType (site : SumCaseSite Γ) : Ty Γ :=
  .sumOf (site.arms.map Prod.fst)

private theorem closed_member {scope : List String} {es : List Expr} {e : Expr}
    (closed : Expr.areClosed scope es = true) (member : e ∈ es) : e.Closed scope := by
  induction es with
  | nil => cases member
  | cons _ _ ih =>
    exact (List.mem_cons.mp member).elim (· ▸ (Bool.and_eq_true_iff.mp closed).1)
      (ih (Bool.and_eq_true_iff.mp closed).2)

def SumCaseSite.armCode (site : SumCaseSite Γ) (arm : Ty Γ × Expr)
    (member : arm ∈ site.arms) : Code Γ :=
  .template arm.2 site.bindings (by
    exact closed_member (Bool.and_eq_true_iff.mp site.closed).2
      (List.mem_map.mpr ⟨arm, member, rfl⟩))

/-- Finite liveness evidence in a sorted local and external context. -/
inductive LifetimeAlive (E : Edges Γ) (L : LocalLifetimes Γ) : LftTerm Γ → Prop where
  | localEntry {κ parents} : (κ, parents) ∈ L →
      (∀ parent ∈ parents, LifetimeAlive E L parent) → LifetimeAlive E L κ
  | viaInclusion {κ target} : LifetimeAlive E L κ → LifetimeIncl E L κ target →
      LifetimeAlive E L target

inductive CaseBorrow where
  | unique
  | shared

def CaseBorrow.type (kind : CaseBorrow) (κ : LftTerm Γ) (ty : Ty Γ) : Ty Γ :=
  match kind with
  | .unique => .unique κ ty
  | .shared => .shared κ ty

def SumCaseSite.whole (site : SumCaseSite Γ) (kind : CaseBorrow) (κ : LftTerm Γ) : Resource Γ :=
  .hasty site.path (kind.type κ site.sumType)

def SumCaseSite.payload (site : SumCaseSite Γ) (kind : CaseBorrow)
    (κ : LftTerm Γ) (ty : Ty Γ) : Resource Γ :=
  .hasty (.offset site.path 1) (kind.type κ ty)

/-- Each arm can take its projected payload or the original sum. Both
choices run with the same caller lifetime, continuation and frame contexts. -/
def SumCaseSite.BorrowedArmsValid (site : SumCaseSite Γ) (kind : CaseBorrow) (κ : LftTerm Γ)
    (E : Edges Γ) (L : LocalLifetimes Γ) (C : Continuations Γ)
    (frame : Resources Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ arm (member : arm ∈ site.arms),
    (BodyJudgment.mk E L C (site.payload kind κ arm.1 :: frame) (site.armCode arm member)).Valid GF ∨
    (BodyJudgment.mk E L C (site.whole kind κ :: frame) (site.armCode arm member)).Valid GF

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
