module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Adequacy.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Agreement

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
open Typed Concrete CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j k o s : Shape T} {ws : Code A N P} {d : Dictionary A N P}
  {m : Type → Type} [Monad m] [LawfulMonad m]

section
variable (t : A → Bool) (h : Prefix S m) (b : Bodies S sig d)

theorem next_lit (a : A) (f : HasType S sig ws (S.lit a :: i) j) (ks : Kont S sig o j)
    (x : Stack S i) :
    next (model t h) b ⟨point (.cons (.lit a) f) ks, x⟩ =
      pure (.inr ⟨point f ks, x.push a⟩) := by
  change ((model t h).algebra.lit a i ≫ jump (point f ks)).of x = _
  rw [Concrete.Proofs.comp_apply]
  dsimp only
  erw [Concrete.Proofs.lit_of, pure_bind]
  rfl

theorem next_prim {p : P} (hp : PrimType S p i j) (f : HasType S sig ws j k)
    (ks : Kont S sig o k) (x : Stack S i) :
    next (model t h) b ⟨point (.cons (.prim hp) f) ks, x⟩ =
      handler h p hp x >>= fun y => pure (.inr ⟨point f ks, y⟩) := by
  change ((model t h).algebra.prim p hp ≫ jump (point f ks)).of x = _
  rw [Concrete.Proofs.comp_apply]
  dsimp only
  erw [Concrete.Proofs.prim_of]
  rfl

theorem next_branch {u : T} (ok : S.flag u) {l r : N}
    (hl : CallType sig l i j) (hr : CallType sig r i j)
    (f : HasType S sig ws j k) (ks : Kont S sig o k) (x : Stack S (u :: i)) :
    next (model t h) b ⟨point (.cons (.branch ok hl hr) f) ks, x⟩ =
      if t x.pop.1.val then pure (.inr ⟨point (.cons (.call hl) .nil) (.save f ks), x.pop.2⟩)
      else pure (.inr ⟨point (.cons (.call hr) .nil) (.save f ks), x.pop.2⟩) :=
  Concrete.Proofs.branch_pop t h ok _ _ x

end

variable {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W m)}

theorem realizes_frame (hm : Realizes raw h) {p : P} (hp : PrimType S p i j)
    (x : Stack S i) (y : Stack S s) (w : W) :
    raw p ⟨x.val ++ y.val, w⟩ = observe y <$> (handler h p hp x).run w := by
  rw [← Data.append_val x y, hm p _ _ (hp.frame s), handler_frame]
  simp [StateT.run_map, reply]
  rfl

theorem square (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)
    (hm : Realizes raw h) (tail : Stack S s) (z : Live S sig o × W) :
    Effects.stepM rules raw (erase tail z) =
      Elgot.StateT.body (next (model rules.test h) b) z >>=
        pure ∘ Sum.elim (Sum.inl ∘ observe tail) (Sum.inr ∘ erase tail) := by
  obtain ⟨⟨⟨i, j, ws, f, ks⟩, x⟩, w⟩ := z
  change Stack S i at x
  unfold Elgot.StateT.body
  dsimp only
  cases f with
  | nil =>
    cases ks with
    | stop =>
      change _ = (pure (Sum.inl x, w) >>= _) >>= _
      simp only [Function.comp_apply, pure_bind]
      rfl
    | save f k =>
      change _ = (pure (Sum.inr (⟨point f k, x⟩ : Live S sig o), w) >>= _) >>= _
      simp only [Function.comp_apply, pure_bind]
      rfl
  | cons instr f =>
    cases instr with
    | lit a =>
      erw [next_lit]
      simp only [Function.comp_apply, StateT.run_pure, pure_bind]
      rfl
    | prim hp =>
      erw [next_prim]
      simp only [erase, Effects.stepM, Effects.dispatch, Effects.Config.store]
      rw [realizes_frame hm hp x tail w]
      simp [StateT.run_bind, ← bind_pure_comp, bind_assoc, Elgot.StateT.distribute,
        Function.comp_def, observe, Effects.resume, erase]
    | @call n _ _ hp =>
      change _ = (pure (Sum.inr (⟨point (b.resolve hp) (.save f ks), x⟩ : Live S sig o), w)
        >>= _) >>= _
      simp only [Function.comp_apply, pure_bind, Effects.stepM, erase, Effects.dispatch,
        b.found n hp.effect hp.valid]
      rfl
    | branch ok l r =>
      erw [next_branch]
      rw [← Data.cons_pop x]
      generalize x.pop = pair
      obtain ⟨a, xs⟩ := pair
      cases ht : rules.test a.val <;>
        simp [Effects.stepM, Effects.dispatch, erase, Data.cons, Stack.pop, ht,
          Elgot.StateT.distribute, Kont.erase]

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
