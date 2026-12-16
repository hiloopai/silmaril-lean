module

public import Silmaril.Proofs.Calculi.SSABridge.Reflection.Lift

/-! # Lifting compatible closures at arbitrary bound contexts -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope LetIter.LocallyNameless

variable {S : SSA.Sig} {n : Nat} {β : BoundCtx (Ty S.Base) n} {Γ : SSA.Ctx S}
  {a a' b b' : Tm Empty (Op S) n} {l l' r r' : Tm Empty (Op S) (n + 1)}
  {d d' : Tm Empty (Op S) (n + 2)} {A B C : Ty S.Base}

theorem extend {ρ : Fin n → Fin Γ.length} (h : β.Ren (context Γ) ρ) (T : Ty S.Base) :
    (β.snoc T).Ren (context (sourceType T :: Γ)) (Tm.up ρ) := by
  rw [context, typeCode_sourceType]
  exact h.up T

/-- Generalize to a typed positional assignment so that adding a native
binder never requires transporting the code along a length equality. -/
def Lifts : TypedRelation Empty (Op S) (Ty S.Base) :=
  fun {n} β a b T => ∀ {Γ : SSA.Ctx S} {ρ : Fin n → Fin Γ.length},
    β.Ren (context Γ) ρ → Lift Γ (a.rename ρ) (b.rename ρ) (sourceType T)

namespace Lifts

theorem refl (h : HasType (Op S) .nil β a A) : Lifts β a a A := by
  intro Γ ρ e
  obtain ⟨x, hx⟩ := rep (h.renameAlong e)
  exact lift_of (.refl x) hx hx

theorem op {f : Op S} (h : Lifts β a a' (instrSrc f)) :
    Lifts β (.op f a) (.op f a') (instrTrg f) := by
  intro Γ ρ e
  have k := h e
  cases f with
  | pure p =>
    change Lift _ _ _ (sourceType (typeCode (S.psrc p))) at k
    change Lift _ _ _ (sourceType (typeCode (S.ptrg p)))
    rw [sourceType_typeCode] at k ⊢
    obtain ⟨_, _, hx, hl, hr⟩ := k
    exact lift_of (.pop_congr p hx) (congrArg (Tm.op (Op.pure p)) hl) (congrArg (Tm.op (Op.pure p)) hr)
  | imp f =>
    change Lift _ _ _ (sourceType (typeCode (S.esrc f))) at k
    change Lift _ _ _ (sourceType (typeCode (S.etrg f)))
    rw [sourceType_typeCode] at k ⊢
    obtain ⟨_, _, hx, hl, hr⟩ := k
    exact lift_of (.eop_congr f hx) (congrArg (Tm.op (Op.imp f)) hl) (congrArg (Tm.op (Op.imp f)) hr)

theorem let₁ (h : Lifts β a a' A) (k : Lifts (β.snoc A) l l' B) :
    Lifts β (.let₁ a l) (.let₁ a' l') B := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  obtain ⟨_, _, hy, s, t⟩ := k (extend e A)
  exact lift_of (.let_congr hx hy) (congrArg₂ Tm.let₁ p s) (congrArg₂ Tm.let₁ q t)

theorem pair (h : Lifts β a a' A) (k : Lifts β b b' B) :
    Lifts β (.pair a b) (.pair a' b') (product A B) := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  obtain ⟨_, _, hy, s, t⟩ := k e
  exact lift_of (.pair_congr hx hy) (congrArg₂ Tm.pair p s) (congrArg₂ Tm.pair q t)

theorem let₂ (h : Lifts β a a' (product A B)) (k : Lifts ((β.snoc A).snoc B) d d' C) :
    Lifts β (.let₂ a d) (.let₂ a' d') C := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  obtain ⟨_, _, hy, s, t⟩ := k (extend (extend e A) B)
  exact lift_of (.letpair_congr hx hy) (congrArg₂ Tm.let₂ p s) (congrArg₂ Tm.let₂ q t)

theorem inl (h : Lifts β a a' A) : Lifts β (.inl a) (.inl a') (coprod A B) := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  exact lift_of (.inl_congr hx) (congrArg Tm.inl p) (congrArg Tm.inl q)

theorem inr (h : Lifts β b b' B) : Lifts β (.inr b) (.inr b') (coprod A B) := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  exact lift_of (.inr_congr hx) (congrArg Tm.inr p) (congrArg Tm.inr q)

theorem cases (h : Lifts β a a' (coprod A B)) (k : Lifts (β.snoc A) l l' C)
    (j : Lifts (β.snoc B) r r' C) : Lifts β (.case a l r) (.case a' l' r') C := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  obtain ⟨_, _, hy, s, t⟩ := k (extend e A)
  obtain ⟨_, _, hz, u, v⟩ := j (extend e B)
  exact lift_of (.case_congr hx hy hz)
    (congr (congrArg₂ Tm.case p s) u) (congr (congrArg₂ Tm.case q t) v)

theorem abort (h : Lifts β a a' Silmaril.empty) : Lifts β (.abort a) (.abort a') C := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  exact lift_of (.abort_congr hx) (congrArg Tm.abort p) (congrArg Tm.abort q)

theorem iter (h : Lifts β a a' A) (k : Lifts (β.snoc A) l l' (coprod B A)) :
    Lifts β (.iter a l) (.iter a' l') B := by
  intro Γ ρ e
  obtain ⟨_, _, hx, p, q⟩ := h e
  obtain ⟨_, _, hy, s, t⟩ := k (extend e A)
  exact lift_of (.iter_congr hx hy) (congrArg₂ Tm.iter p s) (congrArg₂ Tm.iter q t)

end Lifts
end Silmaril.Calculi.SSABridge.Proofs.Reflection
