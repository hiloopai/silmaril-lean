module

public import Silmaril.SSA.BasePreservation.ProducerTest.Defs
public import Silmaril.SSA.BasePreservation.BindBeta.Thms

/-! Track the three ghost binders of the written replacement. At its end
the inserted jump is a value expansion with a syntactic section. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {t : RTm (model N) Γ l (.lab (.arr A))} {c : RTm (model N) Γ (.arr A) .reg}
  {r : RTm (model N) Γ l .reg} {i : Nat}

inductive Spell : {Γ : Ctx sig} → Nat → RTm (model N) Γ l (.lab (.arr A)) →
    RTm (model N) Γ (.arr A) .reg → RTm (model N) Γ l .reg → Prop
  | jump {Γ : Ctx sig} {t : RTm (model N) Γ l (.lab (.arr A))} {r : RTm (model N) Γ l .reg}
      (v : Tm sig .pure Γ A) : BindBeta.ThroughPar r (.app t v) → Spell 0 t (.app .stoup v) r
  | receive {Γ : Ctx sig} {t : RTm (model N) Γ l (.lab (.arr A))} (Q : Assn (model N) (A :: Γ)) {c : _} {r : _} :
      Spell 0 t.wk c r → Spell 1 t (.inhale A Q c) (.inhale A Q r)
  | fresh {Γ : Ctx sig} {t : RTm (model N) Γ l (.lab (.arr A))} {c : _} {r : _} :
      Spell 1 t.wk c r → Spell 2 t (.new c) (.new r)
  | release {Γ : Ctx sig} {t : RTm (model N) Γ l (.lab (.arr A))} (P : Assn (model N) (.unit :: Γ)) {c : _} {r : _} :
      Spell 2 t.wk c r → Spell 3 t (.exhale .unit P c) (.exhale .unit P r)

private theorem lift {ρ : Ren Γ Δ} (h : ∀ X, Function.Injective (@ρ X)) :
    ∀ X, Function.Injective (fun x : Var (B :: Γ) X => ρ.lift x) := by
  intro X x y e
  cases x <;> cases y
  · rfl
  · cases e
  · cases e
  · exact congrArg Var.s (h _ (Var.s.inj e))

private theorem move (t : RTm (model N) Γ l (.lab (.arr A))) (ρ : Ren Γ Δ) :
    (t.wk (A := B)).ren ρ.lift = (t.ren ρ).wk := by
  rw [← subst_ofRen, ← Subst.lift_ofRen, subst_wk, subst_ofRen]

private theorem renamed (b : Spell i t c r) (ρ : Ren Γ Δ) (h : ∀ X, Function.Injective (@ρ X)) :
    Spell i (t.ren ρ) (c.ren ρ) (r.ren ρ) := by
  induction b generalizing Δ with
  | jump v a => exact .jump _ (a.rename ρ h)
  | receive Q _ ih => exact .receive _ (by rw [← move]; exact ih _ (lift h))
  | fresh _ ih => exact .fresh (by rw [← move]; exact ih _ (lift h))
  | release P _ ih => exact .release _ (by rw [← move]; exact ih _ (lift h))

theorem under (b : Spell i t c r) : Spell i (t.wk (A := B)) c.wk r.wk :=
  renamed b Ren.wk (fun _ _ _ e => Var.s.inj e)

theorem written (P : Assn (model N) Γ) (Q : Assn (model N) (A :: Addr :: Γ))
    (u : RTm (model N) (A :: Γ) l .reg) :
    Spell 3 (.lam u) (RTm.specTm P Q) (statement P Q u) := by
  refine .release _ (.fresh (.receive _ (.jump (.var .z) (.insert ?_))))
  have a : BindBeta.aliasSubst (Γ := A :: Addr :: .unit :: Γ) .z = Subst.ofRen Ren.wk.lift := by
    funext _ x
    cases x <;> rfl
  have h := BindBeta.Insert.arrow (r := (u.ren (Ren.wk (A := .unit)).lift).ren (Ren.wk (A := Addr)).lift)
    (.var .z) _ (BindBeta.alias_section .z)
  rw [a, subst_ofRen] at h
  exact h

end SSA.BasePreservation.ProducerTest.Proofs
