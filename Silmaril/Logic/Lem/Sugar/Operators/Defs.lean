module

public import Silmaril.Logic.Lem.Core.Notation
public import Silmaril.Logic.Lem.Pattern.Primitives.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Defs

/-! # Core macros for the logical interpretation of Lem collections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar
open Core Pattern

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n d : Nat} {Γ : Ctx n d}
  {a b : Ty n} {l : Locals n}

/-- The HOL representation of a set is its characteristic predicate. -/
abbrev setTy (a : Ty n) := Ty.arr a .bool

abbrev Full (M : Model F) := Includes M Indreln.Compile.quantifierModel

structure Library (M : Model F) where
  data : Includes M Data.model
  lists : Includes M Lists.model

inductive Connective where
  | conj | disj | imp | equiv | xor
  deriving DecidableEq

def Connective.holds (op : Connective) (p q : Prop) : Prop :=
  match op with
  | .conj => p ∧ q
  | .disj => p ∨ q
  | .imp => p → q
  | .equiv => p ↔ q
  | .xor => ¬ (p ↔ q)

namespace Library

variable (L : Library M)

def neg (p : Term F Γ .bool) : Term F Γ .bool :=
  branch L.data p (.bool false) (.bool true)

def binary (op : Connective) : Term F Γ (.arr .bool (.arr .bool .bool)) :=
  .lam (.lam (match op with
    | .conj => branch L.data (.var 1) (.var 0) (.bool false)
    | .disj => branch L.data (.var 1) (.bool true) (.var 0)
    | .imp => branch L.data (.var 1) (.var 0) (.bool true)
    | .equiv => branch L.data (.var 1) (.var 0) (L.neg (.var 0))
    | .xor => branch L.data (.var 1) (L.neg (.var 0)) (.var 0)))

def literal (a : Ty n) : List (Term F Γ a) → Term F Γ (.list a)
  | [] => (Lists.nil a).map L.lists.hom
  | t :: ts => lem_app% ((Lists.cons a).map L.lists.hom) [t, literal a ts]

/-- Fold from the right, prepending the entire inner list for each occurrence. -/
def concatMap (xs : Term F Γ (.list a)) (k : Term F Γ (.arr a (.list b))) :
    Term F Γ (.list b) :=
  let step : Term F Γ (.arr a (.arr (.list b) (.list b))) :=
    Term.letIn k (.lam (.lam (lem_app% ((Lists.foldr b (.list b)).map L.lists.hom)
      [(Lists.cons b).map L.lists.hom, .var 0, .app (.var 2) (.var 1)])))
  lem_app% ((Lists.foldr a (.list b)).map L.lists.hom) [step, L.literal b [], xs]

/-- Close only the pattern's names. The two administrative binders are invisible
to the source body, which is supplied as a curried function. -/
def matching (p : Pat M a) (body : Term F (p.scope l).ctx b)
    (miss : Option (Term F l.ctx b)) : Term F l.ctx (.arr a b) :=
  let f := p.close l body
  match miss with
  | none => Term.letIn f (.lam (p.feed (.var 0) (.var 1)))
  | some no =>
    let g : Term F l.ctx (.arr b (.arr (p.arrows b) (.arr a b))) :=
      .lam (.lam (.lam (branch L.data (p.test L.data (.var 0))
        (p.feed (.var 0) (.var 1)) (.var 2))))
    lem_app% g [no, f]

end Library

def Full.all (Q : Full M) (a : Ty n) : Term F Γ (.arr (setTy a) .bool) :=
  .global ⟨_, Q.hom _ .all, fun _ => a⟩

/-- Leibniz equality uses full quantification over Boolean predicates. -/
def Library.leibniz (L : Library M) (Q : Full M) (t : Term F Γ a) : Term F Γ (setTy a) :=
  Term.letIn t (.lam (.app (Q.all (setTy a)) (.lam
    (lem_app% (L.binary .imp) [.app (.var 0) (.var 2), .app (.var 0) (.var 1)]))))

/-- Full predicate semantics is classical in general. On products of Booleans the same
operations can be compiled to truth tables without any logical primitive. -/
inductive LogicAt (M : Model F) : Ty n → Type where
  | full {a : Ty n} (Q : Full M) : LogicAt M a
  | bool : LogicAt M .bool
  | prod {a b : Ty n} (left : LogicAt M a) (right : LogicAt M b) : LogicAt M (.prod a b)

def LogicAt.all (L : Library M) {d : Nat} {Γ : Ctx n d} :
    {a : Ty n} → LogicAt M a → Term F Γ (.arr (setTy a) .bool)
  | a, .full Q => Q.all a
  | _, .bool =>
    .lam (lem_app% (L.binary .conj) [.app (.var 0) (.bool false), .app (.var 0) (.bool true)])
  | .prod a b, .prod left right =>
    .lam (.app (left.all L) (.lam (.app (right.all L) (.lam
      (.app (.var 2) (lem_app% ((Data.pair a b).map L.data.hom) [.var 1, .var 0]))))))

/-- Constructing a finite set only requires an exact test for equality.
Such a test need not enumerate the underlying type. -/
inductive EqualityAt (M : Model F) : Ty n → Type where
  | full {a : Ty n} (Q : Full M) : EqualityAt M a
  | bool : EqualityAt M .bool
  | prod {a b : Ty n} (left : EqualityAt M a) (right : EqualityAt M b) : EqualityAt M (.prod a b)
  | list {a : Ty n} (P : Includes M Primitives.model) (elem : EqualityAt M a) : EqualityAt M (.list a)
  | test {a : Ty n} (op : Op F a (setTy a))
      (law : ∀ {d} {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) (t : Term F Γ a) x,
        (op t).eval M δ ρ x = true ↔ t.eval M δ ρ = x) : EqualityAt M a

def LogicAt.equality : {a : Ty n} → LogicAt M a → EqualityAt M a
  | _, .full Q => .full Q
  | _, .bool => .bool
  | _, .prod l r => .prod l.equality r.equality

instance : Coe (LogicAt M a) (EqualityAt M a) := ⟨LogicAt.equality⟩

/-- Fold the first list to a predicate on the second. Check each head,
consume one tail and require the second list to end at the same time. -/
def Library.listEqual (L : Library M) (P : Includes M Primitives.model)
    (eq : Term F Γ (.arr a (setTy a))) (xs : Term F Γ (.list a)) : Term F Γ (setTy (.list a)) :=
  let step : Term F Γ (.arr a (.arr (setTy (.list a)) (setTy (.list a)))) :=
    Term.letIn eq (.lam (.lam (.lam
      (branch L.data (.app ((Primitives.empty a).map P.hom) (.var 0)) (.bool false)
        (Term.letIn (.app ((Primitives.uncons a).map P.hom) (.var 0))
          (branch L.data (lem_app% (.var 4) [.var 3, .app ((Data.fst a (.list a)).map L.data.hom) (.var 0)])
            (.app (.var 2) (.app ((Data.snd a (.list a)).map L.data.hom) (.var 0))) (.bool false)))))))
  lem_app% ((Lists.foldr a (setTy (.list a))).map L.lists.hom) [step, (Primitives.empty a).map P.hom, xs]

def Library.singleton (L : Library M) {d : Nat} {Γ : Ctx n d} :
    {a : Ty n} → EqualityAt M a → Term F Γ a → Term F Γ (setTy a)
  | _, .test op _, t => op t
  | _, .full Q, t => L.leibniz Q t
  | _, .bool, t => .app (L.binary .equiv) t
  | _, .list P elem, t => L.listEqual P (.lam (L.singleton elem (.var 0))) t
  | .prod a b, .prod left right, t =>
    let fst := (Data.fst a b).map L.data.hom
    let snd := (Data.snd a b).map L.data.hom
    Term.letIn t (.lam (lem_app% (L.binary .conj)
      [.app (L.singleton left (.app fst (.var 1))) (.app fst (.var 0)),
       .app (L.singleton right (.app snd (.var 1))) (.app snd (.var 0))]))

inductive Domain (M : Model F) (Γ : Ctx n d) (a : Ty n) where
  | unbounded (Q : LogicAt M a)
  | set (Q : LogicAt M a) (s : Term F Γ (setTy a))
  | list (xs : Term F Γ (.list a))
  | finite (ts : List (Term F Γ a))

def Domain.mem (δ : TyEnv n) (ρ : Env δ Γ) (x : Val δ a) : Domain M Γ a → Prop
  | .unbounded _ => True
  | .set _ s => s.eval M δ ρ x = true
  | .list xs => x ∈ (show List (Val δ a) from xs.eval M δ ρ)
  | .finite ts => ∃ t ∈ ts, t.eval M δ ρ = x

def Library.everyList (L : Library M) (xs : Term F Γ (.list a)) : Term F Γ (.arr (setTy a) .bool) :=
  Term.letIn xs (.lam (lem_app% ((Lists.foldr a .bool).map L.lists.hom)
    [.lam (.lam (branch L.data (.app (.var 2) (.var 1)) (.var 0) (.bool false))),
     .bool true, .var 1]))

/-- Ranges are captured before the quantified variable is introduced. -/
def Domain.every (L : Library M) : Domain M Γ a → Term F Γ (.arr (setTy a) .bool)
  | .unbounded Q => Q.all L
  | .set Q s => Term.letIn s (.lam (.app (Q.all L) (.lam
      (lem_app% (L.binary .imp) [.app (.var 2) (.var 0), .app (.var 1) (.var 0)]))))
  | .list xs => L.everyList xs
  | .finite ts => L.everyList (L.literal a ts)

def Domain.someWhere (L : Library M) (dom : Domain M Γ a) : Term F Γ (.arr (setTy a) .bool) :=
  Term.letIn (dom.every L) (.lam (L.neg (.app (.var 1) (.lam (L.neg (.app (.var 1) (.var 0)))))))

/-- Pointwise union over a possibly infinite domain. -/
def Domain.union (L : Library M) (dom : Domain M Γ a) (k : Term F Γ (.arr a (setTy b))) :
    Term F Γ (setTy b) :=
  let lift : Term F Γ (.arr (.arr (setTy a) .bool) (.arr (.arr a (setTy b)) (setTy b))) :=
    .lam (.lam (.lam (.app (.var 2) (.lam (lem_app% (.var 2) [.var 0, .var 1])))))
  lem_app% lift [dom.someWhere L, k]

def Library.setLiteral (L : Library M) (Q : EqualityAt M a) (ts : List (Term F Γ a)) :
    Term F Γ (setTy a) :=
  (Domain.list (L.literal a ts)).union L (.lam (L.singleton Q (.var 0)))

end Silmaril.Logic.Lem.Sugar
