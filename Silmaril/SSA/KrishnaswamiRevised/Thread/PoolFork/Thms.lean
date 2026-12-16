module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFork.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- **(P3), for two threads.**  If `c₁ ≤ c₁'` and `c₂ ≤ c₂'`, a good pool with the thread `t₁` at `c₁` and the
thread `t₂` at `c₂` is below the pool with `t₁` at `c₁'` and `t₂` at `c₂'`. -/
theorem LeSRev.poolLe₂ (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : LeSRev M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : LeSRev M sem Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  LeSRev.proof_poolLe₂ hW hM hE hI hsem h₁ h₂ hs₁ hs₂ hne ht₁ ht₂ hK hG hSp₁ hSp₂

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {t : 𝔸} {p : Part 𝔸 W Fml}

/-- **Until the thread forks**, the two pools take the same moves.  The step of `fork` is the same in
both, and after it the pools are in the order, by (P3) for the child and for the parent. -/
theorem fork_untilRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeSRev M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeSRev M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    (sys M sem E).Until (sys M sem E)
      (ForkStRev M sem E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p)
      (fun u v => v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2) :=
  proof_fork_untilRev hW hM hE hI hsem hchild hparent

/-- **(P4), `fork`.**  Let the two trees be safe.  Let the child of `κ` be below the child of `κ'`, at each
part in `P` that the part has, for a thread that stops with a part of `Qf`.  Let the parent of `κ` be
below the parent of `κ'`, at the other part with the handle of the child.  Both are asked knowing
the id of the child, which is new.  Then `fork[P, Qf]` followed by `κ` is below `fork[P, Qf]` followed
by `κ'`. -/
theorem LeSRev.fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeSRev M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeSRev M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    LeSRev M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p :=
  LeSRev.proof_fork hW hM hE hI hsem hs hs' hchild hparent

end Pool

end SSA
