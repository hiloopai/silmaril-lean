module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolIdle.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolIdle.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem Split.proof_start_right {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (hto : t ∉ σ.out.dom) :
    Split σ ((σ.dropThr t).dropTok t) (Cfg.one Tbl.nil t c p (σ.tok.val t)) where
  tbl := rfl
  nil := rfl
  pool := (Mix.single_erase ht).symm
  tok := fun b => by
    show (σ.tok.val b = (σ.tok.erase t).val b ∧ (tokOne t (σ.tok.val t)).val b = none) ∨
      (σ.tok.val b = (tokOne t (σ.tok.val t)).val b ∧ (σ.tok.erase t).val b = none)
    by_cases hb : b = t
    · subst hb
      exact Or.inr ⟨(tokOne_val_self b _).symm, FMap.val_erase_self _ _⟩
    · exact Or.inl ⟨(FMap.val_erase_of_ne _ hb).symm, tokOne_val_of_ne hb _⟩
  tokL := fun s hs => by
    obtain rfl : s = t := (Finset.mem_union.1 hs).elim
      (fun hs => Finset.mem_singleton.1 (show s ∈ ({t} : Finset 𝔸) from hs))
      (fun hs => absurd (show s ∈ (∅ : Finset 𝔸) from hs) (Finset.notMem_empty _))
    exact FMap.val_erase_self _ _
  tokR := fun s hs => by
    have hst : s ≠ t := (Finset.mem_union.1 hs).elim
      (fun hs => Finset.ne_of_mem_erase (show s ∈ σ.pool.dom.erase t from hs))
      (fun hs e => hto (e ▸ (show s ∈ σ.out.dom from hs)))
    exact tokOne_val_of_ne hst _
  out := Mix.empty_right σ.out
  rest := join_emp σ.rest

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

theorem Env.Named.proof_idle
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    (E.idle S sem).Named G where
  part _ _ _ := rfl
  move π hπ x B N l acc x' hm := by
    have hm' : BsEnv sem E x B N l acc x' := hm
    exact hm'.smul hsem hN hπ
  known x B N l acc x' hm := by
    have hm' : BsEnv sem E x B N l acc x' := hm
    exact hm'.known hN
  made s x B N l acc x' hGs hx hm := by
    have hm' : BsEnv sem E x B N l acc x' := hm
    exact hm'.made hN hGs hx
  fresh x B N l acc x' hm := by
    have hm' : BsEnv sem E x B N l acc x' := hm
    exact hm'.fresh hN

end Pool

end SSA
