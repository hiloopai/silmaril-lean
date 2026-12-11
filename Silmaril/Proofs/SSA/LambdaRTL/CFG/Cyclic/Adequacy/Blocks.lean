module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Defs
import Silmaril.SSA.LambdaRTL.CFG.Lexical.Thms

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Proofs

open Silmaril.Elgot

universe u
variable {V K F α A T R : Type u} {M : Type u → Type u}
  [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]

private theorem uniform (f : A → M (R ⊕ A)) (g : T → M (R ⊕ T)) (h : A → T)
    (eq : ∀ a, Sum.map id h <$> f a = g (h a)) (a : A) : iter f a = iter g (h a) := by
  have comm : f >=> liftPure (Sum.map id h) = liftPure h >=> g := by
    funext a
    change (f a >>= fun q => pure (Sum.map id h q)) = (pure (h a) >>= g)
    rw [bind_pure_comp, pure_bind, eq]
  have got := congrFun (LawfulElgotMonad.uniformity f g h comm) a
  exact got.trans (pure_bind _ _)

private def resolve (jump : T → R ⊕ A) (body : A → M T) (t : T) : M (R ⊕ T) :=
  (jump t).elim (fun r => pure (.inl r)) (fun a => Sum.inr <$> body a)

/-- Move the iteration boundary from the pending transfer to the start of
the block. Mark the final resolution as an inner recursive step. Flattening
the two iterations recovers the transfer machine by pure uniformity. -/
private theorem rotate (jump : T → R ⊕ A) (body : A → M T) (a : A) :
    iter (fun b => jump <$> body b) a = (body a >>= iter (resolve jump body)) := by
  let mark : R ⊕ A → (R ⊕ (R ⊕ A)) ⊕ (R ⊕ A)
    | .inl r => .inr (.inl r)
    | .inr b => .inl (.inr (.inr b))
  let f : R ⊕ A → M ((R ⊕ (R ⊕ A)) ⊕ (R ⊕ A))
    | .inl r => pure (.inl (.inl r))
    | .inr b => (fun t => mark (jump t)) <$> body b
  have stop (r : R) : iter f (.inl r) = pure (.inl r) := by
    rw [congrFun (LawfulElgotMonad.fixpoint f) (.inl r)]
    exact pure_bind _ _
  have inner (b : A) : Sum.map id Sum.inr <$> (jump <$> body b) = iter f (.inr b) := by
    rw [congrFun (LawfulElgotMonad.fixpoint f) (.inr b)]
    change _ = ((fun t => mark (jump t)) <$> body b) >>= Sum.elim pure (iter f)
    rw [← bind_pure_comp, bind_map_left, bind_map_left]
    apply bind_congr
    intro t
    cases jump t with
    | inl r => exact (stop r).symm
    | inr b => rfl
  have flat (b : A) : flattenBody f (.inr b) = (fun t => Sum.inr (jump t)) <$> body b := by
    change ((fun t => mark (jump t)) <$> body b) >>= liftPure Silmaril.Elgot.flatten = _
    rw [bind_map_left, ← bind_pure_comp]
    apply bind_congr
    intro t
    cases jump t <;> rfl
  have link (t : T) : Sum.map id jump <$> resolve jump body t = flattenBody f (jump t) := by
    unfold resolve
    cases jump t with
    | inl r =>
        change Sum.map id jump <$> pure (.inl r) = (pure (.inl (.inl r)) >>= liftPure Silmaril.Elgot.flatten)
        rw [map_pure, pure_bind]
        rfl
    | inr b =>
        rw [flat]
        simp only [Sum.elim_inr, ← bind_pure_comp, bind_assoc, pure_bind, Sum.map_inr]
  rw [uniform _ (iter f) Sum.inr inner, LawfulElgotMonad.codiagonal,
    congrFun (LawfulElgotMonad.fixpoint (flattenBody f)) (.inr a), flat, bind_map_left]
  exact bind_congr fun t => (uniform _ _ jump link t).symm

variable [DecidableEq V] [DecidableEq K] (m : Model F M α) (g : CFG V K F)

theorem rtl (σ : V → α) : denoteRTL m g σ = Cyclic.run m g σ := by
  let body := fun c : Call V K F α => c.1.toRegion.evalRTL m c.2
  have steps : resolve (rtlRoute g.blocks) body = Cyclic.step m g.blocks := by
    funext t
    unfold resolve rtlRoute Cyclic.step
    cases g.blocks.lookup t.1 with
    | none => rfl
    | some b =>
        simp only [Sum.elim_inr, Body.exec_eq_evalRTL]
        exact (bind_pure_comp _ _).symm
  rw [Cyclic.run, Body.exec_eq_evalRTL, ← steps]
  exact rotate (rtlRoute g.blocks) body (g.entry, σ)

theorem ssa (ρ : V → α) : denoteSSA m g ρ = Cyclic.runSSA m g ρ := by
  let body := fun c : Call V K F α => c.1.toRegion.evalSSA m c.2
  have steps : resolve (ssaRoute g.blocks ρ) body = Cyclic.stepSSA m g.blocks ρ := by
    funext t
    unfold resolve ssaRoute Cyclic.stepSSA
    cases g.blocks.lookup t.1 with
    | none => rfl
    | some b => simp only [Sum.elim_inr, Body.evalJump_eq_evalSSA, body]
  rw [Cyclic.runSSA, Body.evalJump_eq_evalSSA, ← steps]
  exact rotate (ssaRoute g.blocks ρ) body (g.entry, ρ)

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Proofs
