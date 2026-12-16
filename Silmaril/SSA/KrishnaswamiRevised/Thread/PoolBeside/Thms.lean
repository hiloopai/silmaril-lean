module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolBeside

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBeside.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- **(P2), a step of the second pool, apart.**  A step of a thread of `σ₂`, in `σ`, is a move beside
`σ₁`. -/
theorem Step.split_rightRev (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hsafe : M.SafeDRev sem Q Sp D c p)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' :=
  Step.proof_split_rightRev hW h hsp hside hF hsafe hd hs₂

/-! ## The two simulations -/

section Sims

variable {E : Env 𝔸 W Fml X}

/-- **(P2), apart.**  A good pool `σ` beside `E` is simulated by `σ₁` beside `E` with `σ₂`: a step of a thread
of `σ₁` is its step, a step of a thread of `σ₂` is a move, and a move of `E` is a move.  The names known
are the same. -/
theorem split_simRev (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ GoodRev M sem u.1 u.2.1 (E.part u.2.2)) :=
  proof_split_simRev hW

/-- **(P2), for runs, apart.**  A run of a good pool `σ` beside `E` is a run of `σ₁` beside `E` with `σ₂`. -/
theorem beside_splitRev (hW : NomSepAlg.W1 𝔸 W) (F : E.Q → Prop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hJ : JRel sem E u v) (hD : u.1 = v.1) (hG : GoodRev M sem u.1 u.2.1 (E.part u.2.2))
    (h : (sys M sem E).Reach u u') :
    ∃ v', (sys M sem (E.beside M sem F)).Reach v v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 := by
  obtain ⟨v', hr, hJ', hD', -⟩ := (split_simRev hW).reach ⟨hJ, hD, hG⟩ h
  rw [sys_beside]
  exact ⟨v', Sys3.reach_apart_iff.2 hr, hJ', hD'⟩

end Sims

end Pool

end SSA
