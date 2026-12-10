module

public import Silmaril.Logic.Lem.Core.ToHOL.Thms
public import Silmaril.Logic.Lem.Recursion.Partial.Defs

/-! # Lowering recursive clauses to Core terms and sorted HOL equations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {Γ : Ctx n d} {b : Ty n}

namespace Signature

variable (S : Signature n k)

def scheme (i : Fin k) : Scheme := ⟨n, .arr (S.dom i) (S.cod i)⟩

inductive Symbol : Scheme → Type where
  | fn (i : Fin k) : Symbol (S.scheme i)

def fragment : Fragment := ⟨S.Symbol⟩

def model (f : ∀ δ, Table S δ Id) : Model S.fragment
  | _, .fn i, δ => fun x => f δ ⟨i, x⟩

def table (N : Model S.fragment) (δ : TyEnv n) : Table S δ Id :=
  fun x => N _ (.fn x.1) δ x.2

/-- Use the group's own parameters, without polymorphic recursion. -/
def function (i : Fin k) : Term S.fragment Γ (.arr (S.dom i) (S.cod i)) :=
  let r : Ref S.fragment n := ⟨S.scheme i, .fn i, Ty.param⟩
  r.term (Ty.arr (S.dom i) (S.cod i)).subst_id

end Signature

variable {S : Signature n k}

/-- The extra copy of the builtins gives the generated tests and patterns
their intended meaning independently of the old fragment. -/
abbrev target (F : Fragment) (S : Signature n k) := (F.sum S.fragment).sum builtins

def Body.lower {d : Nat} {Γ : Ctx n d} {b : Ty n} : Body F S Γ b → Term (target F S) Γ b
  | .ret t => (t.map Hom.left).map Hom.left
  | .branch p yes no =>
      .app (.app (.app (((Data.cond b).map Hom.left).map Hom.right)
        ((p.map Hom.left).map Hom.left)) yes.lower) no.lower
  | .call i arg next =>
      let fn := ((S.function i).map Hom.right).map Hom.left
      Term.letIn (.app fn ((arg.map Hom.left).map Hom.left)) next.lower

namespace Clause

variable (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))

def lhs : Term (target F S) c.ctx (S.cod i) :=
  .app (((S.function i).map Hom.right).map Hom.left) (c.pattern.map Hom.right)

/-- One typed equality, open in exactly the pattern variables. -/
def equation : HOL.Checked (ToHOL.sig (target F S) n) (ToHOL.ctx (target F S) c.ctx) .boolTy :=
  let l := ToHOL.checked (c.lhs i)
  let r := ToHOL.checked c.body.lower
  ⟨.eq _ l.tm r.tm, .eq (ToHOL.kinded _ _) l.typing r.typing⟩

end Clause

namespace Group

variable (g : Group F S) (M : Model F)

/-- The certificate covers all type instances of the declared schemes. -/
noncomputable def extend (h : ∀ δ, g.Total M δ) : Model (F.sum S.fragment) :=
  M.sum (S.model fun δ => g.solution M δ (h δ))

/-- Validity of all generated equations in the induced HOL interpretations,
including arbitrary HOL free and bound environments. -/
def Valid (N : Model (F.sum S.fragment)) : Prop :=
  ∀ (δ : TyEnv n) (i : Fin k) (c : Clause F S (S.dom i) (S.cod i)), c ∈ (g.rules i).clauses →
    @HOL.Entails _ _ (ToHOL.families (target F S) δ) (ToHOL.primitives (N.sum builtinModel) δ)
      _ (ToHOL.ctx _ c.ctx) [] (c.equation i).tm

end Group

end Silmaril.Logic.Lem.Recursion
