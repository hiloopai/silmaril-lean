module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
import Silmaril.Proofs.SSA.Refinement.Context.SyncRoot

/-! Synchronization for Neel Krishnaswami’s SC pools. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [MulAction (FinPerm 𝔸) E.Q] {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ τ : Cfg 𝔸 S W Fml Y} {ρ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {q : E.Q} {t : 𝔸}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
    [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem inject_left (x : Tree (thrSigF 𝔸 Fml S).R Y) (f : Z → Tree (thrSigF 𝔸 Fml S).R Y) :
    Bnd f (x.bind fun y => Tree.ret (.inl y)) x := by
  unfold Bnd
  rw [Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]

/-- Synchronize to the pool with the upper siblings and lower principal.
This order of the two comparisons lets P3 infer fault freedom of the intermediate pool. -/
theorem handoff (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : SyncM M sem d d' t Q D ρ σ τ (E.part q))
    (kl : Known E D σ q) (kr : Known E D τ q) (upper : NoFault.Free M sem E (D, τ, q))
    (token : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ent : ρ.pool.val t = some (Tree.ret (Sum.inr z), p))
    (le : NoFault.LeS M sem Sp D (d z) (d' z) p) :
    Observations.PoolOrder M sem {Observations.dead} E D σ τ q := by
  obtain ⟨_, l, rfl⟩ := h.left.thr ent
  obtain ⟨_, r, rfl⟩ := h.right.thr ent
  simp only [Tree.ret_bind, Sum.elim_inr] at l r
  let mid := τ.setThr t (d z) p
  let shadow := ρ.setThr t ((d z).bind fun y => Tree.ret (Sum.inl y)) p
  have left : PRel (Bnd d) InlRel shadow σ := by
    have e := h.left.setThr t (inject_left (d z) d) p
    rwa [Cfg.setThr_self l] at e
  have right : PRel (Bnd d') InlRel shadow mid := h.right.setThr t (inject_left (d z) d') p
  have fit : Fits sem shadow (E.part q) := left.fits_iff.mp (h.left.fits_iff.mpr h.shadow.fits)
  have no : SyncM M sem d d' t (fun _ => ∅) D shadow σ mid (E.part q) := by
    refine ⟨⟨fit, fun i a b val => ?_⟩, left, right⟩
    by_cases e : i = t
    · subst i
      have atId : shadow.pool.val t = some ((d z).bind (fun y => Tree.ret (Sum.inl y)), p) :=
        FMap.val_insert_self ..
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (val.symm.trans atId))
      exact .inl ⟨_, rfl⟩
    · have original : ρ.pool.val i = some (a, b) := (FMap.val_insert_of_ne _ e _).symm.trans val
      exact (h.shadow.safe i a b original).imp id fun safe =>
        safe.conseq (fun _ _ h z eq => (e (h z eq).1).elim) (fun _ => subset_rfl)
  have h₁ := sync_none hw no kl (Cfg.supports_thr kl.pool l).1
  have atMid : mid.pool.val t = some (d z, p) := FMap.val_insert_self ..
  have restore : mid.setThr t (d' z) p = τ := by
    unfold mid
    rw [Cfg.setThr_setThr, Cfg.setThr_self r]
  have tk : mid.tok = σ.tok := right.tok.trans left.tok.symm
  obtain ⟨_, h₂⟩ := NoFault.Order.replace_of_upper hw hm he hi hs Observations.dead_laws.1 le
    (Finset.Subset.refl _) atMid (kr.setThr r le.left.supports) (right.fits_iff.mpr fit)
    (by rwa [restore]) (by rwa [tk])
  rw [restore] at h₂
  exact ⟨h₁.base.trans h₂.base, fun H h q hit => h₂.extra H h q (h₁.extra H h q hit)⟩

end SSA.Refinement.Context.Proofs
