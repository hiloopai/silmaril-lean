module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Choice.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolGuess.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

theorem KeptRev.proof_gone {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} (h : KeptRev M sem t Q D σ g)
    (hp : σ.pool.val t = none) (ho : ∀ s, σ.out.val s = none) :
    KeptRev M sem t (fun _ => ∅) D σ g :=
  ⟨⟨h.good.fits, fun s c p hs => (h.good.safe s c p hs).conseq (fun _ _ he => by
      have hst : s ≠ t := fun e => by
        subst e
        rw [hp] at hs
        cases hs
      exact (hst he.1).elim) (fun _ => subset_rfl)⟩,
    fun s x p e => by
      rw [ho s] at e
      cases e⟩

section Take

variable {E : Env 𝔸 W Fml Y}

theorem proof_guess_sim_goneD16 {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) (t : 𝔸) :
    Sys.Sim
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok))
      (fun u v => v = u ∧ KeptRev M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1) :=
  (guess_agree (M := M) (sem := sem) hd F ok).sim_of_inv
    (I := fun u => KeptRev M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1)
    (fun u u' hI hs => KeptRev.sys_step (E := (E.guess M sem Rs F).gate ok)
      (fun _ _ _ => subset_rfl) hI hs)
    (fun u b u' hI hm => KeptRev.sys_move (E := (E.guess M sem Rs F).gate ok)
      (fun _ _ _ => subset_rfl) hI hm)
    (fun u b u' hI hTk => by
      obtain ⟨s, a, r, _, _, ho, _⟩ := hTk
      exact (hI.out s _ _ ho).2)

end Take

end Pool

end SSA
