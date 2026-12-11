module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Guard
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Singleton

/-! # One frozen class constraint on a structurally recursive function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
open Core
open Elaboration (Scope NoteMap DeclPremise)
open Classes.Adapter (inventory Note dictionaryName)
open Directives.Inline (Sub subst)

variable {F : Fragment} {n : Nat} {a b t d : Ty n}

/-- One dictionary local followed by the source-typed recursive name.
A step also has the decreasing tail. -/
abbrev Base (F : Fragment) (d t : Ty n) := Term F ((one t).push d) t
abbrev Step (F : Fragment) (a d t u : Ty n) := Term F ((rowCtx a t).push d) u

/-- Thread the same dictionary through every use of the oracle.
Substitution shifts both variables under any inner binders. -/
def base (z : Base F d t) : Term F (one (.arr d t)) (.arr d t) :=
  .lam (subst (Fin.cases (.var 0) (Fin.cases (.app (.var 1) (.var 0)) fun i => i.elim0)) z)

def single (pos : Focus a t) (shadow : Bool) (c : Step F a d t (.arr a (pos.stepType shadow))) :
    Term F (rowCtx a (.arr d t)) (.arr a (.arr d t)) :=
  let σ : Sub F ((rowCtx a t).push d) (((rowCtx a (.arr d t)).push a).push d) :=
    Fin.cases (.var 0) (Fin.cases (.app (.var 2) (.var 0)) (Fin.cases (.var 3) fun i => i.elim0))
  .lam (.lam (pos.restore shadow (.app (subst σ c) (.var 1))))

def both (c : Step F a d t (.arr a (branch b t))) :
    Term F (rowCtx a (.arr d t)) (.arr a (branch b (.arr d t))) :=
  let Γ := ((((rowCtx a (.arr d t)).push a).push b).push (.list b)).push d
  let σ : Sub F ((rowCtx a t).push d) Γ :=
    Fin.cases (.var 0) (Fin.cases (.app (.var 4) (.var 0)) (Fin.cases (.var 5) fun i => i.elim0))
  .lam (.lam (.lam (.lam (.app (.app (.app (subst σ c) (.var 3)) (.var 2)) (.var 1)))))

/-- The constraint includes the nominal class and the parameter index.
Agreement of the dictionary carrier alone cannot authorize this slot. -/
structure Slot (v : Elaboration.Frame) (s : Scope) (src : Source.Binding) (ps : List String) (t : Ty ps.length) where
  map : NoteMap Note v.Note
  req : Classes.Requirement ps.length
  basis : Basis v (inventory (v.notes.filterMap map.get?) s.visible) s src ps t req
  valid : (scheme req t).Valid

variable {v : Elaboration.Frame} {s : Scope} {src : Source.Binding} {ps : List String}
  {a b t : Ty ps.length} (slot : Slot v s src ps t)

abbrev Slot.dict := slot.req.goal.dict
abbrev Slot.type := Ty.arr slot.dict t
def Slot.name := dictionaryName slot.req
def Slot.mark := slot.map.put (.definition (s.key (Source.name src)) (scheme slot.req t))

theorem Slot.lower : (scheme slot.req t).lower = ⟨ps.length, slot.type⟩ := rfl

/-- The original right sides, before abstracting a dictionary or
rewriting any occurrence of the recursive name. -/
inductive Clauses (slot : Slot v s src ps t) (a : Ty ps.length) where
  | whole (pos : Focus a t) (rhs : Surface.Expr)
      (shape : (∃ f, Elaboration.bindingRhs src = some (f, rhs)) ∧ ∃ k, Tests s src .list k)
      (z : Base v.frag slot.dict t)
  | singleton (pos : Focus a t) (first : pos.index = 0) (p : Singleton s src)
      (z : Base v.frag slot.dict t) (u : Term v.frag ((one t).push slot.dict) (.arr a t))
      (c : Step v.frag a slot.dict t (.arr a (pos.stepType p.shadow)))
  | list (pos : Focus a t) (p : Split s.visible src pos.index)
      (sep : Source.name src ≠ p.tl ∧
        ∀ arm ∈ p.rows, Source.name src ∉ Lem.Pattern.Linker.names s.visible arm.pat)
      (z : Base v.frag slot.dict t) (c : Step v.frag a slot.dict t (.arr a (pos.stepType p.reuses)))
  | matrix {b : Ty ps.length} (l : Focus a t) (r : Focus b t) (p : MatrixShape s src l.index r.index)
      (nn nc cn : Base v.frag slot.dict t) (cc : Step v.frag a slot.dict t (.arr a (branch b t)))
      (shared : p.shared → nn = nc)

def Slot.small {r : Ty ps.length} (e : Surface.Expr) (u : Term v.frag ((one t).push slot.dict) r) : DeclPremise v.frag :=
  ⟨s.visible, ps, [slot.name, Source.name src], _, e.val, r, u⟩

def Slot.large {u : Ty ps.length} (tl : String) (e : Surface.Expr) (c : Step v.frag a slot.dict t u) :
    DeclPremise v.frag :=
  ⟨s.visible, ps, [slot.name, Source.name src, tl], _, e.val, u, c⟩

variable {slot}

def Clauses.premises : Clauses slot a → List (DeclPremise v.frag)
  | .whole _ rhs _ z => [slot.small rhs z]
  | .singleton _ _ p z u c => [slot.small p.empty z, slot.small p.short u, slot.large p.tl p.long c]
  | .list _ p _ z c => [slot.small (p.rhs p.base) z, slot.large p.tl p.stepRhs c]
  | .matrix _ _ p nn nc cn cc _ =>
    [slot.small (p.rhs p.nn) nn, slot.small (p.rhs p.nc) nc, slot.small (p.rhs p.cn) cn, slot.large p.tl p.step cc]

/-- Add a private tail slot only after checking the singleton body. -/
def underTail (u : Term v.frag ((one t).push slot.dict) (.arr a t)) : Step v.frag a slot.dict t (.arr a t) :=
  Indreln.Binders.rename (((Directives.Inline.shift Fin.elim0 (.list a)).push t).push slot.dict) u

def Clauses.arms : Clauses slot a → Arms v.frag a slot.type
  | .whole pos _ _ z => constant (.next _ pos) (base z)
  | .singleton pos _ p z u c =>
    ⟨.next _ pos, bindSelf (base z), chooseShort (v.data.comp Hom.left) (v.lists.comp Hom.left)
      (supply (single pos false (underTail (slot := slot) u))) (supply (single pos p.shadow c))⟩
  | .list pos p _ z c => ⟨.next _ pos, bindSelf (base z), supply (single pos p.reuses c)⟩
  | .matrix l r _ nn nc cn cc _ =>
    Ordered.matrix v.data v.lists (.next _ l) (.next _ r) (base nn) (base nc) (base cn) (both cc)

variable {I : TypeModel} (N : Model (v.frag.sum (decl slot.type))) (δ : TyEnv ps.length)
  (dm : Val δ slot.dict)

def small (z : Base v.frag slot.dict t) :=
  z.eval (N.reduct Hom.left) δ (((emptyEnv δ).push (N _ (.inr .fresh) δ dm)).push dm)

def large {u : Ty ps.length} (c : Step v.frag a slot.dict t u) (xs : List (Val δ a)) :=
  c.eval (N.reduct Hom.left) δ ((((emptyEnv δ).push (a := .list a) xs).push (N _ (.inr .fresh) δ dm)).push dm)

def Clauses.selected (xs : List (Val δ a)) : Clauses slot a → Val δ t
  | .whole _ _ _ z => small N δ dm z
  | .singleton pos _ p z u c => match xs with
    | [] => small N δ dm z
    | [x] => u.eval (N.reduct Hom.left) δ (((emptyEnv δ).push (N _ (.inr .fresh) δ dm)).push dm) x
    | x :: y :: ys => pos.restoreValue p.shadow (large N δ dm c (y :: ys) x)
  | .list pos p _ z c => match xs with
    | [] => small N δ dm z
    | x :: xt => pos.restoreValue p.reuses (large N δ dm c xt x)
  | .matrix _ r _ nn nc cn cc _ => r.diagonal fun ys => match xs, ys with
    | [], [] => small N δ dm nn
    | [], _ :: _ => small N δ dm nc
    | _ :: _, [] => small N δ dm cn
    | x :: xt, y :: yt => large N δ dm cc xt x y yt

def Clauses.focus : Clauses slot a → Focus a t
  | .whole p .. | .singleton p .. | .list p .. | .matrix p .. => p

def Clauses.Equations (c : Clauses slot a) : Prop :=
  ∀ δ dm xs, c.focus.At xs (N _ (.inr .fresh) δ dm) (c.selected N δ dm xs)

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
