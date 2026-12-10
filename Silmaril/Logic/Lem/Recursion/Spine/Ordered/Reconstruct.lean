module

public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Terms
public import Silmaril.Logic.Lem.Recursion.Spine.Import

/-! # Reconstructed list tails under binders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core Indreln.Binders
open Directives.Inline (shift)

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a b t : Ty n}

/-- Agreement only at environments in which the replacement has the
same value. This can be discharged locally in a winning pattern row. -/
def Under (x y : Term F Γ (.list a)) (u v : Term F Γ b) : Prop :=
  ∀ (I : TypeModel), letI := I
    ∀ (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ),
      x.eval M δ ρ = y.eval M δ ρ → u.eval M δ ρ = v.eval M δ ρ

theorem Under.lam {x y : Term F Γ (.list a)} {u v : Term F (Γ.push t) b}
    (h : Under (rename (shift Γ t) x) (rename (shift Γ t) y) u v) :
    Under x y (.lam u) (.lam v) := by
  intro I M δ ρ e
  exact funext fun z => h I M δ (ρ.push z) (by rw [eval_rename, eval_rename]; exact e)

def replaceHere (cmp : Directives.Linker.SymbolEq F) (x y : Term F Γ (.list a)) (u : Term F Γ b)
    (otherwise : {v // Under x y u v}) : {v // Under x y u v} :=
  if h : .list a = b then
    match Directives.Linker.sameSyntaxWith cmp u.erase (h ▸ x).erase with
    | some ⟨eq⟩ => ⟨h ▸ y, by cases h; rw [Term.erase_injective eq]; exact fun _ _ _ _ e => e⟩
    | none => otherwise
  else otherwise

/-- Compare identities, schemes, type arguments and local indices.
An opaque symbol cannot justify a replacement. -/
def replaceTail (cmp : Directives.Linker.SymbolEq F) {d : Nat} {Γ : Ctx n d}
    (x y : Term F Γ (.list a)) {b : Ty n} (u : Term F Γ b) : {v // Under x y u v} :=
  match u with
  | .lam t =>
    let r := shift Γ _
    let v := replaceTail cmp (rename r x) (rename r y) t
    ⟨.lam v.val, v.property.lam⟩
  | .app f arg =>
    let g := replaceTail cmp x y f
    let v := replaceTail cmp x y arg
    replaceHere cmp x y (.app f arg) ⟨.app g.val v.val, fun I M δ ρ h =>
      congrArg₂ (fun k z => k z) (g.property I M δ ρ h) (v.property I M δ ρ h)⟩
  | .var i => ⟨.var i, fun _ _ _ _ _ => rfl⟩
  | .global r => ⟨.global r, fun _ _ _ _ _ => rfl⟩
  | .bool p => ⟨.bool p, fun _ _ _ _ _ => rfl⟩

/-- The law required of the particular *resolved* symbol at every
assignment, including assignments containing user datatypes. -/
def Constructor {I : TypeModel} (sym : F.Const Cons.scheme) (M : Model F) : Prop :=
  ∀ δ, M Cons.scheme sym δ = List.cons

structure Scoped (v : Elaboration.Frame) where
  sym : v.frag.Const Cons.scheme
  found : v.lookup Cons.key = some ⟨Cons.scheme, sym⟩
  law : @Constructor v.frag v.types sym v.runtime

def scopedAt (w : Elaboration.World) (active : w.rules.isSome)
    (s : Scheme) (sym : w.frag.Const s)
    (u : Elaboration.Body w.frag s) (found : w.lookup Cons.key = some ⟨s, sym⟩)
    (law : ∀ δ, w.runtime s sym δ = @Term.value _ w.types _ _ w.runtime u δ)
    (eq : s = Cons.scheme) : Option (Scoped w.frame) := by
  subst s
  exact (Directives.Linker.compareBodiesWith w.symbolEq u (Cons.body w)).map fun ⟨ev⟩ =>
    ⟨sym, found, fun δ => (law δ).trans ((congrFun (ev _ w.runtime) δ).trans
      (Cons.value w w.runtime (w.listsLaw active) δ))⟩

/-- The spelling alone says nothing about the value. Check the original
saved expansion against the intrinsic constructor, at the exact scheme. -/
def scopedCons? (w : Elaboration.World) : Option (Scoped w.frame) := do
  let saved ← w.bodyAt Cons.key
  if active : w.rules.isSome then
    if eq : saved.scheme = Cons.scheme then
      scopedAt w active _ saved.sym saved.term saved.found saved.agrees eq
    else none
  else none

abbrev longCtx (a t : Ty n) := (((one t).push a).push a).push (.list a)
abbrev fullCtx (a t : Ty n) := (((rowCtx a t).push a).push a).push (.list a)

def insertTail (a t : Ty n) : Ren (longCtx a t) (fullCtx a t) :=
  ((((shift Fin.elim0 (.list a)).push t).push a).push a).push (.list a)

/-- In the long row the original smaller list is at index four.
The scoped expression reconstructs it from variables one and zero. -/
def rebuilt (sym : F.Const Cons.scheme) (a t : Ty n) : Term F (fullCtx a t) (.list a) :=
  .app (.app (.global ⟨Cons.scheme, sym, fun _ => a⟩) (.var 1)) (.var 0)

structure Long (v : Elaboration.Frame) (a t : Ty n) where
  op : Scoped v
  source : Term v.frag (longCtx a t) t
  reduced : Term v.frag (fullCtx a t) t
  same : Under (rebuilt op.sym a t) (.var 4) (rename (insertTail a t) source) reduced

abbrev unary (a b : Ty n) := Ty.arr (.list a) b

def nested (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    (z : Term F (one (unary a b)) (unary a b)) (s : Term F (one (unary a b)) (.arr a (unary a b)))
    (c : Term F (fullCtx a (unary a b)) (unary a b)) : Arms F a (unary a b) :=
  let t := unary a b
  let small := supply (rename ((shift Fin.elim0 (.list a)).push t) s)
  let large := supply (.lam (.lam (.lam c)))
  let choose := inspect (data.comp Hom.left) (lists.comp Hom.left) a t
  ⟨.here _, bindSelf z, .app (.app (.app choose (.var 0)) small) large⟩

/-- Each original body sees the whole input. The source has no
binder for the intermediate tail in the third case. -/
def nestedValue {I : TypeModel} (N : Model (F.sum (decl (unary a b)))) (δ : TyEnv n)
    (z : Term F (one (unary a b)) (unary a b)) (s : Term F (one (unary a b)) (.arr a (unary a b)))
    (c : Term F (longCtx a (unary a b)) (unary a b)) (xs : List (Val δ a)) : Val δ b :=
  let M := N.reduct Hom.left
  let ρ := (emptyEnv δ).push (N _ (.inr .fresh) δ)
  match xs with
  | [x] => s.eval M δ ρ x xs
  | x :: y :: ys => c.eval M δ (((ρ.push x).push y).push (a := .list a) ys) xs
  | [] => z.eval M δ ρ xs

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
