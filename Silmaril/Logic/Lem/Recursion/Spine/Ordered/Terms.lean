module

public import Silmaril.Logic.Lem.Recursion.Spine.Source

/-! # Residual list cases in a structural recursion -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core Indreln.Binders

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a b r t : Ty n}

abbrev branch (a r : Ty n) := Ty.arr a (.arr (.list a) r)
abbrev cases (a r : Ty n) := Ty.arr r (.arr (branch a r) r)

/-- Delay both arms until the fold has identified the outer constructor.
The state carries the actual list for use as the tail at the next step. -/
def inspect (data : Hom Data.fragment F) (lists : Hom Lists.fragment F) (a r : Ty n) :
    Term F Γ (.arr (.list a) (cases a r)) :=
  let state := Ty.prod (.list a) (cases a r)
  let seed : Term F (Γ.push (.list a)) state :=
    .app (.app ((Data.pair _ _).map data) ((Lists.nil a).map lists)) (.lam (.lam (.var 1)))
  let step : Term F (Γ.push (.list a)) (.arr a (.arr state state)) :=
    .lam (.lam (.app (.app ((Data.pair _ _).map data)
      (.app (.app ((Lists.cons a).map lists) (.var 1)) (.app ((Data.fst _ _).map data) (.var 0))))
      (.lam (.lam (.app (.app (.var 0) (.var 3)) (.app ((Data.fst _ _).map data) (.var 2)))))))
  .lam (.app ((Data.snd _ _).map data) (.app (.app (.app ((Lists.foldr a state).map lists) step) seed) (.var 0)))

abbrev binary (a b r : Ty n) := Ty.arr (.list a) (.arr (.list b) r)

/-- Select by one list argument while retaining the entire original
function type. Both rows receive all the parameters. -/
def dispatchAt (data : Hom Data.fragment F) (lists : Hom Lists.fragment F) (p : Focus b t)
    (z : Term F Γ t) (c : Term F Γ (branch b t)) : Term F Γ t :=
  let sel : Term F Γ (.arr t (.arr (branch b t) t)) :=
    .lam (.lam (p.close (.lam (.app (.app (.app (inspect data lists b t) (.var 0)) (.var 2)) (.var 1)))))
  .app (.app sel z) c

/-- Both original parameters are available in the selected row. -/
def dispatch (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    (z : Term F Γ (binary a b r)) (c : Term F Γ (branch b (binary a b r))) :
    Term F Γ (binary a b r) :=
  dispatchAt data lists (.next (.list a) (.here r)) z c

def weaken {l : Nat} {Δ : Ctx n l} (u : Term F Fin.elim0 t) : Term F Δ t :=
  rename (fun i => i.elim0) u

theorem weaken_eval {I : TypeModel} (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) (u : Term F Fin.elim0 t) :
    (weaken u).eval M δ ρ = u.value M δ := by
  unfold weaken Term.value
  rw [eval_rename]
  exact congrArg _ (funext fun i => i.elim0)

/-- A checked whole function used unchanged on either list constructor. -/
def constant (pos : Focus a t) (u : Term F (one t) t) : Arms F a t :=
  ⟨pos, bindSelf u, weaken (bindSelf u)⟩

abbrev rowCtx (a t : Ty n) := (one (.list a)).push t

def supply (c : Term F (rowCtx a t) (.arr a b)) : Term (F.sum (decl t)) (stepCtx a) b :=
  let ren := ((Directives.Inline.shift Fin.elim0 a).push (.list a)).push t
  .app (Directives.Inline.apply (.lam ((rename ren c).map Hom.left)) (self t)) (.var 1)

/-- Only the fourth row binds heads and tails. Its left tail is in
the decreasing slot. No variable from that row enters the other three. -/
def matrix (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    (left : Focus a t) (right : Focus b t)
    (nn nc cn : Term F (one t) t) (cc : Term F (rowCtx a t) (.arr a (branch b t))) : Arms F a t :=
  let D := data.comp Hom.left
  let L := lists.comp Hom.left
  ⟨left, dispatchAt D L right (bindSelf nn) (.lam (.lam (weaken (bindSelf nc)))),
    dispatchAt D L right (weaken (bindSelf cn)) (supply cc)⟩

/-- Direct interpretation of the four original rows, in source order.
The local recursive name denotes an arbitrary candidate. -/
def matrixValue {I : TypeModel} (N : Model (F.sum (decl t))) (δ : TyEnv n)
    (nn nc cn : Term F (one t) t) (cc : Term F (rowCtx a t) (.arr a (branch b t))) :
    List (Val δ a) → List (Val δ b) → Val δ t :=
  let M := N.reduct Hom.left
  let f := N _ (.inr .fresh) δ
  fun xs ys => match xs, ys with
    | [], [] => nn.eval M δ ((emptyEnv δ).push f)
    | [], _ :: _ => nc.eval M δ ((emptyEnv δ).push f)
    | _ :: _, [] => cn.eval M δ ((emptyEnv δ).push f)
    | x :: xt, y :: yt => cc.eval M δ (((emptyEnv δ).push (a := .list a) xt).push f) x y yt

/-- The fallback is closed over the original parameters *before* it
enters the cons arm. No pattern binder can capture one of its imports. -/
def paired (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    (z w : Term F (one (binary a b r)) (binary a b r))
    (c : Term F (rowCtx a (binary a b r)) (.arr a (branch b (binary a b r)))) :
    Arms F a (binary a b r) :=
  matrix data lists (.here _) (.next (.list a) (.here r)) z w w c

variable {I : TypeModel} (N : Model (F.sum (decl (binary a b r)))) (δ : TyEnv n)

/-- First-match value of a cons/cons row, a nil/nil row (possibly
the fallback itself), and a final wildcard. Evaluate the original
checked functions with the candidate used for recursive calls. -/
def pairValue (z w : Term F (one (binary a b r)) (binary a b r))
    (c : Term F (rowCtx a (binary a b r)) (.arr a (branch b (binary a b r)))) :
    List (Val δ a) → List (Val δ b) → Val δ r :=
  let M := N.reduct Hom.left
  let f := N _ (.inr .fresh) δ
  fun xs ys => match xs, ys with
    | x :: xt, y :: yt => c.eval M δ (((emptyEnv δ).push (a := .list a) xt).push f) x y yt xs ys
    | [], [] => z.eval M δ ((emptyEnv δ).push f) xs ys
    | _, _ => w.eval M δ ((emptyEnv δ).push f) xs ys

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
