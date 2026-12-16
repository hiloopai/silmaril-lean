module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
import Silmaril.Proofs.SSA.Refinement.Context.SyncRoot
import Silmaril.Proofs.SSA.Refinement.Context.Heads
import Silmaril.Proofs.SSA.Refinement.Context.Handoff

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

theorem sync (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (mono : Monotone Q) (le : ∀ B z p, (z, p) ∈ Q B → NoFault.LeS M sem Sp B (d z) (d' z) p)
    (h : SyncM M sem d d' t Q D ρ σ τ (E.part q))
    (kl : Known E D σ q) (kr : Known E D τ q) (nf : NoFault.Free M sem E (D, τ, q))
    (id : t ∈ D) (token : StopOk sem Sp (σ.tok.val t)) :
    Observations.PoolOrder M sem {Observations.dead} E D σ τ q := by
  by_cases now : ∃ z p, ρ.pool.val t = some (Tree.ret (Sum.inr z), p)
  · obtain ⟨z, p, ent⟩ := now
    exact handoff hw hm he hi hs h kl kr nf token ent (le _ _ _ (h.no_inr ent).2)
  let L := sys M sem E
  let R := SyncStM M sem E d d' t Q Sp (fun _ => True)
  let H := fun b u v => R b u v ∧ L.Reach (D, τ, q) v
  have pre : L.Until L (R False) (R True) :=
    sync_untilM hw (fun _ _ sub => mono sub) (fun _ _ _ _ => trivial)
  have sim : L.Until L (H False) (H True) := {
    step := fun u v u' r st => by
      obtain ⟨v', st', rel⟩ := pre.step u v u' r.1 st
      have path := r.2.trans (Sys.Reach.step st')
      exact ⟨v', st', rel.imp (fun h => ⟨h, path⟩) (fun h => ⟨h, path⟩)⟩
    move := fun u v b u' r mv => by
      obtain ⟨b', v', mv', mark, rel⟩ := pre.move u v b u' r.1 mv
      have path := r.2.trans (Sys.Reach.move mv')
      exact ⟨b', v', mv', mark, rel.imp (fun h => ⟨h, path⟩) (fun h => ⟨h, path⟩)⟩
    bot := fun u v r => pre.bot u v r.1 }
  refine NoFault.poolOrder_of_until sim ?_ ?_ ?_
    ⟨SyncStM.mk h kl id (fun _ => token) (iff_of_false (fun h => h) now) trivial, .refl _⟩
  · rintro _ _ ⟨⟨r, _⟩, _⟩
    exact ⟨rfl, r.eq_of_empty⟩
  · rintro _ _ ⟨⟨r, _, _, _, nr, _⟩, _⟩ _ rfl live nb disabled
    have roots := sync_heads r (fun z p e => nr.mpr ⟨z, p, e⟩) nb
    exact ⟨_, _, .refl _, roots.pool.dom_eq ▸ live, same_dead roots ⟨nb, disabled⟩⟩
  · rintro _ _ ⟨⟨r, known, _, tok, ret, _⟩, path⟩
    obtain ⟨z, p, ent⟩ := ret.mp trivial
    obtain ⟨_, present, _⟩ := r.left.thr ent
    exact ⟨rfl, rfl, handoff hw hm he hi hs r known (Known.reach hw path kr) (nf.reach path)
      (tok (FMap.mem_dom_of_eq_some present)) ent (le _ _ _ (r.no_inr ent).2)⟩

end SSA.Refinement.Context.Proofs
