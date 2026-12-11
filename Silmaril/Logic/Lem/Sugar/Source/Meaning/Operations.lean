module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Defs

/-! # Operations used by one sugar rule, independent of its children -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Core Pattern Reconstruction.Expression

/-- An open operation on temporary variables. Keeping the precise context
matters for user-supplied pattern views and equality tests. -/
abbrev Operation (F : Fragment) (n : Nat) := Σ d, Σ Γ : Ctx n d, Inferred F Γ

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

def operation (u : Term F Γ a) : Operation F n := ⟨d, Γ, a, u⟩

variable {T : TypeModel} {M : Model F}

def Agree (N M : Model F) (δ : TyEnv n) (ops : List (Operation F n)) : Prop :=
  ∀ u ∈ ops, u.2.2.2.eval N δ = u.2.2.2.eval M δ

/-- The same data and list symbols have their standard interpretations. -/
def LibraryAt (L : Library M) (N : Model F) : Prop :=
  N.reduct L.data.hom = Data.model ∧ N.reduct L.lists.hom = Lists.model

def readOps (Γ : Ctx n d) (a : Ty n) : Sets.Representation M → List (Operation F n)
  | .predicate => []
  | .nominal k => [operation (k.read (Γ := Γ) (a := a))]

def writeOps (Γ : Ctx n d) (a : Ty n) : Sets.Representation M → List (Operation F n)
  | .predicate => []
  | .nominal k => [operation (k.write (Γ := Γ) (a := a))]

def equalityOp (L : Library M) (Γ : Ctx n d) (Q : EqualityAt M a) : Operation F n :=
  operation (L.singleton Q (.var (Γ := Γ.push a) 0))

variable [O : @Observations T]

/-- Index zero is the input and index one the curried continuation.
Only a matcher with a miss arm tests the pattern. -/
def feedOp (Γ : Ctx n d) (p : Pat M a) (b : Ty n) : Operation F n :=
  operation (p.feed (r := b) (.var (Γ := (Γ.push (p.arrows b)).push a) 0) (.var 1))

def matchOps (L : Library M) (Γ : Ctx n d) (p : Pat M a) (b : Ty n) : List (Operation F n) :=
  [operation (p.test L.data (.var (Γ := ((Γ.push b).push (p.arrows b)).push a) 0)),
    feedOp (Γ.push b) p b]

variable {ps : List String} {qs : Fin n → Site ps} {l : Locals ps.length}
    {a b : Ty ps.length} {e : Surface.Expr} {R : Config M ps.length}

def Restriction.ops : {s : Binder} → {a : Ty ps.length} → {p : Pat M a} →
    Restriction qs R l s p → List (Operation F ps.length)
  | _, _, _, .name Q => [operation (Q.all R.library (Γ := l.ctx))]
  | _, a, _, .set Q .. =>
    operation (Q.all R.library (Γ := (l.ctx.push (setTy a)).push (setTy a))) :: readOps l.ctx a R.sets
  | _, _, _, .list .. | _, _, _, .finite .. => []

def Binders.ops : {l : Locals ps.length} → {seen : List String} → {bs : List Binder} →
    {b : Ty ps.length} → {q : Query b} → Binders qs R l seen bs q → List (Operation F ps.length)
  | _, _, _, _, _, .test .. | _, _, _, _, _, .list .. => []
  | l, _, _, _, _, .set Q .. => [equalityOp R.library l.ctx Q]
  | l, _, _, _, _, .collect (p := p) (b := b) _ _ _ xs => matchOps R.library l.ctx p (.list b) ++ xs.ops
  | l, _, _, _, _, .quant (p := p) s _ xs => s.ops ++ (matchOps R.library l.ctx p .bool ++ xs.ops)
  | l, _, _, _, _, .image (p := p) (b := b) s _ xs => s.ops ++ (matchOps R.library l.ctx p (setTy b) ++ xs.ops)

def Actions.ops {m : MonadInfo F} :
    {l : Locals ps.length} → {bs : List (Surface.Pattern × Surface.Expr)} →
    Actions qs R m b e l bs → List (Operation F ps.length)
  | _, _, .done _ => []
  | l, _, .bind (p := p) _ _ _ xs => feedOp l.ctx p (applyT m.t b) :: xs.ops
  | l, _, .bindCase (p := p) _ _ _ _ xs => matchOps R.library l.ctx p (applyT m.t b) ++ xs.ops

/-- Contains neither the action and continuation nor the module's bind
and explicit miss symbol. Those are interpreted in the new model. -/
def Form.ops : {node : Surface.ExprNode} → {a : Ty ps.length} →
    Form qs R l node a → List (Operation F ps.length)
  | _, _, .list _ => []
  | _, _, .empty (a := a) => writeOps l.ctx a R.sets
  | _, _, .set (a := a) Q _ => equalityOp R.library l.ctx Q :: writeOps l.ctx a R.sets
  | _, _, .quant _ xs => xs.ops
  | _, _, .collect _ xs => xs.ops
  | _, _, .image (b := b) xs => writeOps l.ctx b R.sets ++ xs.ops
  | _, _, .action _ xs => xs.ops

def agrees (R : Config M ps.length) (N : Model F) (δ : TyEnv ps.length) : Condition (forms R) F :=
  fun tag _ => Agree N M δ (Form.ops tag)

end Silmaril.Logic.Lem.Sugar.Source.Meaning
