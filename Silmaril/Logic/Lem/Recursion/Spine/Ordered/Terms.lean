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

/-- Both original parameters are available in the selected row. -/
def dispatch (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    (z : Term F Γ (binary a b r)) (c : Term F Γ (branch b (binary a b r))) :
    Term F Γ (binary a b r) :=
  let t := binary a b r
  let select : Term F Γ (.arr t (.arr (branch b t) t)) :=
    .lam (.lam (.lam (.lam (.app (.app (.app (.app
      (.app (inspect data lists b t) (.var 0)) (.var 3)) (.var 2)) (.var 1)) (.var 0)))))
  .app (.app select z) c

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

/-- The fallback is closed over the original parameters *before* it
enters the cons arm. No pattern binder can capture one of its imports. -/
def paired (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    (z w : Term F (one (binary a b r)) (binary a b r))
    (c : Term F (rowCtx a (binary a b r)) (.arr a (branch b (binary a b r)))) :
    Arms F a (binary a b r) :=
  let D := data.comp Hom.left
  let L := lists.comp Hom.left
  let fallback := bindSelf w
  ⟨.here _, dispatch D L (bindSelf z) (.lam (.lam (weaken fallback))),
    dispatch D L (weaken fallback) (supply c)⟩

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
