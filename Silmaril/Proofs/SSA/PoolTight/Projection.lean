module

public import Silmaril.SSA.PoolTight.Defs

/-! Independent proof of the forward simulation proposed by Neel Krishnaswami.
See `Silmaril/SSA/PoolTight/README.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

universe u
namespace SSA.Pool.Tight.Proofs
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u}

variable [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {E : Env A W F X} {G : Finset A} {sem : F → Set (Part A W F)} {M : Machine A S W}

theorem named [MulAction (FinPerm A) E.Q] (h : E.Named G) : E.tightened.Named G where
  part := h.part
  move := by
    rintro π hp q B N l b q' ⟨e, L, mv⟩
    subst N
    exact ⟨rfl, _, h.move π hp q B L l b q' mv⟩
  known := fun _ _ _ _ _ _ mv => mv.1.symm.subset
  made := by
    rintro s q B _ l b q' hs hq ⟨_, L, mv⟩
    exact h.made s q B L l b q' hs hq mv
  fresh := by
    rintro q B _ l b q' ⟨_, L, mv⟩
    exact h.fresh q B L l b q' mv

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
theorem project (learn : ∀ q B N l b q', E.move q B N l b q' → B ⊆ N) :
    Sys.Sim (sys M sem E) (sys M sem E.tightened) (Projects (E := E)) where
  step := by
    rintro _ ⟨d, p⟩ _ ⟨hd, eq⟩ ⟨fit, act, fresh⟩
    dsimp only at eq hd
    subst p
    exact ⟨_, EStep.mk fit act (fresh.mono_right (Finset.union_subset_union hd subset_rfl)),
      Finset.union_subset_union (Finset.union_subset_union hd subset_rfl) subset_rfl, rfl⟩
  move := by
    rintro _ ⟨d, p⟩ b _ ⟨hd, eq⟩ ⟨fit, mv, act, fit', fresh⟩
    dsimp only at eq hd
    subst p
    have hn := learn _ _ _ _ _ _ mv
    exact ⟨b, _, EMove.mk fit ⟨rfl, _, mv⟩ act fit'
      (fresh.mono_right (Finset.union_subset_union hd subset_rfl)), id,
      Finset.union_subset_union (Finset.union_subset_union hd hn) subset_rfl, rfl⟩
  bot := by
    intro u v h hb
    change v.2.1.AtBot
    rw [h.2]
    exact hb

end SSA.Pool.Tight.Proofs
