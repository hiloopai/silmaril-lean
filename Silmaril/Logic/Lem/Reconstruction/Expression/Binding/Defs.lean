module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

/-! # The written body under a Lem binding's implicit wrappers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Binding
open Core Elaboration

variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String} {X Y : Forms ps}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {e b : Surface.ExprNode}

/-- When a profile handles a lambda, its sole child must be the original
body. Result annotations use the ordinary checked annotation rule. Other
forms impose no restriction on descent through the binding's wrappers. -/
def Wrapper (e : Surface.ExprNode) {n : Nat} (qs : Fin n → Site ps) : Prop :=
  match e with
  | .typed .. => False
  | .lambda _ rhs => n = 1 ∧ ∀ i, (qs i).node = rhs.val
  | _ => True

def Exposes (X : Forms ps) : Prop :=
  ∀ {q n} {qs : Fin n → Site ps}, X q qs → Wrapper q.node qs

theorem Exposes.sum (h : Exposes X) (g : Exposes Y) : Exposes (X.sum Y) :=
  fun tag => match tag with | .inl v => h v | .inr v => g v

theorem ordinary_exposes : Exposes (ordinary ps) := fun tag => nomatch tag

structure Body (get : Lookup F) (ns : Namespace) (X : Forms ps) (b : Surface.ExprNode) where
  locals : List String
  ctx : Ctx ps.length locals.length
  type : Ty ps.length
  tree : Tree get ns ps X locals ctx b type

/-- A path in the given tree. It cannot move to a sibling, pass through
an application or pick a term that merely has the same type. -/
inductive Under (u : Body get ns X b) :
    {ls : List String} → {Γ : Ctx ps.length ls.length} → {e : Surface.ExprNode} →
    {a : Ty ps.length} → Tree get ns ps X ls Γ e a → Prop where
  | here : Under u u.tree
  | typed {ls Γ rhs ty a} {h : Annotation.Fits ns ps ty a} {v : Tree get ns ps X ls Γ rhs.val a} :
      Under u v → Under u (.typed (e := rhs) (t := ty) h v)
  | lam {ls : List String} {Γ : Ctx ps.length ls.length} {p rest x rhs a r} {h : distinct (p :: rest)} {d : DomainIn ns ps p x a}
      {v : Tree get ns ps X (x :: ls) (Γ.push a) (curry rest rhs).val r} :
      Under u v → Under u (.lam h d v)
  | form {ls Γ pats rhs a n} {qs : Fin n → Site ps} (tag : X ⟨ls, Γ, .lambda pats rhs, a⟩ qs)
      (cs : ∀ i, Tree get ns ps X (qs i).locals (qs i).ctx (qs i).node (qs i).type)
      (one : n = 1) (i : Fin n) (same : (qs i).node = rhs.val) :
      Under u (same ▸ cs i) → Under u (.form tag cs)

structure Focus (root : Tree get ns ps X ls Γ e a) (b : Surface.ExprNode) where
  body : Body get ns X b
  under : Under body root

/-- A continuation strips only wrappers introduced by the binding. -/
abbrev Peel (get : Lookup F) (ns : Namespace) (X : Forms ps) (rhs : Surface.Expr) (b : Surface.ExprNode) :=
  ∀ {ls : List String} {Γ : Ctx ps.length ls.length} {a : Ty ps.length}
    (t : Tree get ns ps X ls Γ rhs.val a), Focus t b

def start (rhs : Surface.Expr) : Peel get ns X rhs rhs.val :=
  fun t => ⟨⟨_, _, _, t⟩, .here⟩

variable {rhs : Surface.Expr}

def annotated (h : Exposes X) (k : Peel get ns X rhs b) :
    (ann : Option Surface.Ty) → Peel get ns X (annotate ann rhs) b
  | none => k
  | some _ => fun
    | .typed _ t => let v := k t; ⟨v.body, .typed v.under⟩
    | .form tag _ => False.elim (h tag)

def parameters (h : Exposes X) (k : Peel get ns X rhs b) :
    (pats : List Surface.Pattern) → Peel get ns X (curry pats rhs) b
  | [] => k
  | _ :: rest => fun
    | .lam _ _ t => let v := parameters h k rest t; ⟨v.body, .lam v.under⟩
    | .form tag cs =>
      let ok := h tag
      let i := (0 : Fin 1).cast ok.1.symm
      let v := k (ok.2 i ▸ cs i)
      ⟨v.body, .form tag cs ok.1 i (ok.2 i) v.under⟩

/-- Follow only the wrappers introduced by `bindingRhs`. The stopping
point is the written body, even when it is itself a lambda. -/
def focus (h : Exposes X) {x : Surface.Name} :
    (v : Surface.Binding Surface.Expr) → bindingRhs v = some (x, rhs) → Peel get ns X rhs v.body.val
  | ⟨.function _ pats, ann, body⟩, eq =>
    have same : curry pats (annotate ann body) = rhs := congrArg Prod.snd (Option.some.inj eq)
    same ▸ parameters h (annotated h (start body) ann) pats
  | ⟨.value p, ann, body⟩, eq =>
    match hp : simple p with
    | none => False.elim (by simp [bindingRhs, hp] at eq)
    | some (_, ty) =>
      have same : annotate ty (annotate ann body) = rhs := by
        simp only [bindingRhs, hp, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at eq
        exact eq.2
      same ▸ annotated h (annotated h (start body) ann) ty

end Silmaril.Logic.Lem.Reconstruction.Expression.Binding
