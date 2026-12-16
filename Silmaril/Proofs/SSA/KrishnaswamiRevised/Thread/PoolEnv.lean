module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolEnv.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_good_one_of_safeDRev {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₀ D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : M.SafeDRev sem (fun _ => Set.univ) Sp s₀ c p) (hsD : s₀ ⊆ D) {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t c p o) g) :
    GoodRev M sem D (Cfg.one T t c p o) g := by
  refine ⟨hF, fun s c₁ p₁ hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml X).pool.val s = some (c, p) from
      FMap.val_single_self _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    refine h.weaken hsD (fun _ _ _ => Set.Subset.rfl) (fun D₁ _ _ x hq => ?_)
    cases o with
    | none => rw [hSp D₁] at hq; exact hq.elim
    | some Q => exact ⟨Q, FMap.val_single_self _ _, hSp D₁ hq⟩
  · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val s = none from
      FMap.val_single_of_ne hst _] at hs
    cases hs

theorem SafeRetRev.proof_good_one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : SafeRetRev M sem D c p) {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t c p o) g) : GoodRev M sem D (Cfg.one T t c p o) g := by
  refine ⟨hF, fun s c₁ p₁ hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml X).pool.val s = some (c, p) from
      FMap.val_single_self _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact h.weaken (Finset.Subset.refl _) (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ _ _ hq => hq.elim)
  · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val s = none from
      FMap.val_single_of_ne hst _] at hs
    cases hs

section Along

variable {E : Env 𝔸 W Fml X}

theorem EStep.proof_goodRev {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part s s')
    (hG : GoodRev M sem s.1 s.2.1 (part s.2.2)) : GoodRev M sem s'.1 s'.2.1 (part s'.2.2) := by
  cases h with
  | mk hF hs hd =>
    exact (hG.step hs (hd.mono_right Finset.subset_union_left)).mono Finset.subset_union_left

theorem EMove.proof_goodRev {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv s s')
    (hG : GoodRev M sem s.1 s.2.1 (part s.2.2)) : GoodRev M sem s'.1 s'.2.1 (part s'.2.2) := by
  cases h with
  | mk hF hm hmv hfit hd =>
    exact (hG.move hmv hfit).mono
      (Finset.subset_union_left.trans Finset.subset_union_left)

theorem GoodRev.proof_reach {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach s s')
    (hG : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) : GoodRev M sem s'.1 s'.2.1 (E.part s'.2.2) := by
  induction h with
  | refl => exact hG
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · exact EStep.proof_goodRev hs ih
    · exact EMove.proof_goodRev hm ih

end Along

end Pool

end SSA
