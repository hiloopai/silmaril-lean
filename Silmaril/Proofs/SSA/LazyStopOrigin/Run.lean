module

public import Silmaril.SSA.LazyStopOrigin.Defs
import Silmaril.Proofs.SSA.LazyStopOrigin.Transitions
import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg
universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W Fml X : Type u} {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' p p' : Part 𝔸 W Fml}

namespace Proofs

theorem stop_cases {b : 𝔸} (h : Move sem σ g (.node (.stop b p)) σ' g') (hf : FitsAt sem σ g z) :
    (σ.th.val b ≠ none ∧ Sub p g) ∨ (σ.th.val b = none ∧
      (p = emp ∨ ∃ R, NontrivialOrphan sem σ.toTbl z b R ∧ p ∈ sem R)) := by
  cases h with
  | node node _ =>
    cases node with
    | node plain _ => cases plain
    | stop _ _ _ j e k =>
      cases k with
      | stop _ _ _ _ _ split =>
        exact .inl ⟨by simp [e], Sub.trans (Sub.of_join_left split) (Sub.of_join_left j)⟩
    | gone _ R _ j e hm =>
      refine .inr ⟨e, ?_⟩
      by_cases he : p = emp
      · exact .inl he
      · exact .inr ⟨R, ⟨e, Cfg.env_whole hf.prod (runTok_sub (Sub.of_join_right j)),
          p, hm, he⟩, hm⟩

theorem tok_support {H : Finset 𝔸} (hs : Supports (↑H : Set 𝔸) z)
    (e : z.2.2.2.val a = some ⟨Q⟩) : supp Q ⊆ H := by
  have hr : Supports (↑H : Set 𝔸) z.2.2.2 :=
    fun π hπ => congrArg (fun p : Part 𝔸 W Fml => p.2.2.2) (hs π hπ)
  have hR := supports_iff_supp.mpr ((FMap.supp_val_subset e).trans (supp_subset hr))
  apply supp_subset
  intro π hπ
  exact Excl.mk.inj (hR π hπ)

variable [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}
  {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem of_reach (h : (sys M sem E).Reach s s') (hf : FitsAt sem s.2.1 (E.part s.2.2) z)
    (hf' : FitsAt sem s'.2.1 (E.part s'.2.2) z') (hh : NontrivialOrphan sem s'.2.1.toTbl z' a Q) :
    NontrivialOrphan sem s.2.1.toTbl z a Q := by
  induction h generalizing z' with
  | refl => rwa [hf'.prod.func hf.prod] at hh
  | tail _ t ih =>
    rcases t with st | ⟨_, mv⟩
    · cases st with | mk hfit hs _ => exact ih hfit (of_step hs hfit hf' hh)
    · cases mv with | mk hfit _ hm _ _ => exact ih hfit (of_move hm hfit hf' hh)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {q : E.Q}

theorem start_support {c : Tree (thrSigF 𝔸 Fml S).R X} {t : 𝔸} {o : Option Fml}
    (hs : Start E D T t p o q) (hf : FitsAt sem (Cfg.one T t c p o) (E.part q) z) :
    Supports (↑D : Set 𝔸) z := by
  have hbot : Supports (↑D : Set 𝔸) (⊥ : Tree (thrSigF 𝔸 Fml S).R X) := fun π _ => Tree.smul_bot π
  exact Cfg.supports_prod (hs.known hbot).pool
    (supports_iff_supp.mpr (hs.env.supp_part subset_rfl hs.state))
    ((fitsAt_one_iff (c' := ⊥)).mp hf).prod

end Proofs

end SSA.Pool.StopOrigin
