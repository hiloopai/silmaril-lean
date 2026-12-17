module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolTight.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTight.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

theorem Env.proof_tight_move {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {E : SSA.Pool.Env 𝔸 W Fml X} {q q' : E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : (Env.tight E).move q B N l acc q') : N = B :=
  h.1

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem Env.Named.proof_tight {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : (Env.tight E).Named G where
  part := hN.part
  move π hπ q B N l acc q' h := by
    obtain ⟨rfl, N₀, hm⟩ := h
    exact ⟨rfl, _, hN.move π hπ q N N₀ l acc q' hm⟩
  known q B N l acc q' h := h.1 ▸ Finset.Subset.refl B
  made s q B N l acc q' hs hq h := by
    obtain ⟨-, N₀, hm⟩ := h
    exact hN.made s q B N₀ l acc q' hs hq hm
  fresh q B N l acc q' h := by
    obtain ⟨-, N₀, hm⟩ := h
    exact hN.fresh q B N₀ l acc q' hm

end

theorem proof_tight_sim {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) :
    Sys.Sim (sys M sem E) (sys M sem (Env.tight E)) (fun u v => v.2 = u.2 ∧ v.1 ⊆ u.1) where
  step u v u' hR hs := by
    obtain ⟨D₀, τ⟩ := v
    obtain ⟨rfl, hsub⟩ := hR
    cases hs with
    | @mk D σ σ' q t B N z hF hs hd =>
      exact ⟨(D₀ ∪ N ∪ supp z.1, σ', q),
        EStep.mk hF hs (hd.mono_right (Finset.union_subset_union_left hsub)), rfl,
        Finset.union_subset_union_left (Finset.union_subset_union_left hsub)⟩
  move u v b u' hR hm := by
    obtain ⟨D₀, τ⟩ := v
    obtain ⟨rfl, hsub⟩ := hR
    cases hm with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      have hBN : B ⊆ N := hN.known q B N l b q' hm
      refine ⟨b, (D₀ ∪ B ∪ supp z.1, σ', q'),
        EMove.mk (mv := fun q B N l q' => (Env.tight E).move q B N l b q') hF ⟨rfl, N, hm⟩ hmv hfit
          (hd.mono_right (Finset.union_subset_union_left hsub)), id, rfl, ?_⟩
      exact Finset.union_subset_union_left (Finset.union_subset_union hsub hBN)
  bot u v hR hb := by
    obtain ⟨h, -⟩ := hR
    show v.2.1.AtBot
    rw [h]
    exact hb

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem _root_.SSA.Vc314fd3e.Sys.Sim.proof_live {St St' : Type*} {U : Sys St} {V : Sys St'}
    {R : St → St' → Prop} (hS : Sys.Sim U V R) : Sys.Sim (SSA.V6807f849.Sys.live U) (SSA.V6807f849.Sys.live V) R where
  step := hS.step
  move u v b u' hR hm := by
    rcases hm with hm | ⟨rfl, hs⟩
    · obtain ⟨b', v', hv', hb, hR'⟩ := hS.move u v b u' hR hm
      exact ⟨b', v', Or.inl hv', hb, hR'⟩
    · obtain ⟨v', hv', hR'⟩ := hS.step u v u' hR hs
      exact ⟨true, v', Or.inr ⟨rfl, hv'⟩, fun _ => rfl, hR'⟩
  bot := hS.bot

theorem proof_tight_back_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} (hN : E.Named D₀) :
    Sys.Sim (sys M sem (Env.tight E)) (sys M sem E) (TightRel E D₀) where
  step v u v' hR hs := by
    obtain ⟨hD₀, hK, π, hπ, hu⟩ := hR
    obtain ⟨Du, τ⟩ := u
    change τ = _ at hu
    subst hu
    have hK' := hK.step hW hs
    cases hs with
    | @mk D σ σ' q t B N z hF hs hd =>
      obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := Du) hD₀ hK hπ hd
      have hF' := hF.smul hsem π'
      have hs' := hs.smul hE hsem π'
      rw [← (Env.Named.proof_tight hN).part π' hπ', eσ, eq] at hF' hs'
      have h1 : (sys M sem E).step _ _ := EStep.mk (part := E.part) (D := Du) hF' hs'
        (hd'.mono_right (Finset.union_subset_union_left Finset.subset_union_right))
      exact ⟨_, h1, hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', π',
        hπ', Prod.ext rfl eq.symm⟩
  move v u b v' hR hm := by
    obtain ⟨hD₀, hK, π, hπ, hu⟩ := hR
    obtain ⟨Du, τ⟩ := u
    change τ = _ at hu
    subst hu
    have hK' := hK.move hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
      obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := Du) hD₀ hK hπ hd
      have hF' := hF.smul hsem π'
      have hm' := (Env.Named.proof_tight hN).move π' hπ' q B N l b q' hm
      have hmv' := hmv.smul hsem π'
      have hfit' := hfit.smul hsem π'
      rw [← (Env.Named.proof_tight hN).part π' hπ' q, eσ, eq] at hF'
      rw [eq] at hm'
      rw [← (Env.Named.proof_tight hN).part π' hπ' q, ← (Env.Named.proof_tight hN).part π' hπ' q', eσ, eq] at hmv'
      rw [← (Env.Named.proof_tight hN).part π' hπ' q'] at hfit'
      obtain ⟨-, N₀, hm''⟩ := hm'
      have h1 : (sys M sem E).move _ b _ := EMove.mk (part := E.part)
        (mv := fun q B N l q' => E.move q B N l b q')
        (D := Du) hF' hm'' hmv' hfit'
        (hd'.mono_right (Finset.union_subset_union_left Finset.subset_union_right))
      exact ⟨b, _, h1, id,
        hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', π', hπ', rfl⟩
  bot v u hR hb := by
    obtain ⟨-, -, π, -, hu⟩ := hR
    obtain ⟨t, p, ht⟩ := hb
    show u.2.1.AtBot
    rw [show u.2.1 = π • v.2.1 from congrArg Prod.fst hu]
    exact ⟨π t, π • p, (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

theorem proof_tightRel_start {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q) :
    TightRel E D (D, σ, q) (D, σ, q) :=
  ⟨Finset.Subset.refl _, ⟨Env.Named.proof_tight hK.env, hK.pool, hK.state⟩, 1, fun _ _ => rfl, by
    show (σ, q) = ((1 : FinPerm 𝔸) • σ, (1 : FinPerm 𝔸) • q)
    rw [one_smul, one_smul]⟩

theorem proof_tight_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (h : (sys M sem (Env.tight E)).Inf (D, σ, q)) : (sys M sem E).Inf (D, σ, q) :=
  (proof_tight_back_sim hW hE hsem hK.env).inf (proof_tightRel_start hK) h

theorem proof_tight_live_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (h : (SSA.V6807f849.Sys.live (sys M sem (Env.tight E))).Inf (D, σ, q)) : (SSA.V6807f849.Sys.live (sys M sem E)).Inf (D, σ, q) :=
  (SSA.Vc314fd3e.Sys.Sim.proof_live (proof_tight_back_sim hW hE hsem hK.env)).inf (proof_tightRel_start hK) h

end

theorem proof_tight_div {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : (sys M sem (Env.tight E)).Div (D, σ, q)) : (sys M sem E).Div (D, σ, q) :=
  Sys.div_of (R := Eq) (fun _ _ u' e hs => ⟨u', e ▸ hs, rfl⟩) (fun _ _ e hb => e ▸ hb) rfl h

end SSA.Vc314fd3e.SC.Pool
