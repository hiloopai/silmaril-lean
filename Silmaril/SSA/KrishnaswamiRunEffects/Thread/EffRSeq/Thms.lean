module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRFork.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Thread.EffRSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSeq.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- On an admitted return check the continuation at the unchanged part. -/
theorem RoR.bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D sd : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : RoR M sem D c p)
    (hk : HasStart S Z sem D p → ∀ e, LeRet M sem D c (Tree.ret e) p → RoR M sem D (d e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    RoR M sem D (Tree.bind c d) p :=
  RoR.proof_bind hW hM hE hI hsem hd hsd hc hk hv

section Enabled

variable {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml}
  {t : 𝔸} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem not_dead_thr (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ) {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val t = some (Tree.node ⟨.inr k, v⟩ κ, p)) (hj : k ≠ .join)
    (ha : k ≠ .acquire) : ¬ (sys M sem E).Dead (D, σ, q) :=
  proof_not_dead_thr hF hn ht hj ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem not_dead_act (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ) {k : S.Kind}
    {v : S.Arg k} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hO : ∀ O, M.step ⟨k, v⟩ z.1 = some O → O.Nonempty) : ¬ (sys M sem E).Dead (D, σ, q) :=
  proof_not_dead_act hF hn ht hO

end Enabled

section Two

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- Two valid nonblocking threads cannot jointly deadlock their observer. -/
theorem NbR.pool_two (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (hv₁ : ValidRuns M sem (fun _ => Set.univ) Sp₁ s₁ c₁ p₁)
    (hv₂ : ValidRuns M sem (fun _ => Set.univ) Sp₂ s₂ c₂ p₂)
    (hn₁ : NbR M sem Sp₁ s₁ c₁ p₁) (hn₂ : NbR M sem Sp₂ s₂ c₂ p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸}
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅) {q : E.Q}
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) (q' : E.Q) :
    ¬ StuckAt M sem E D σ q q' :=
  NbR.proof_pool_two hW hM hE hI hsem hv₁ hv₂ hn₁ hn₂ hs₁ hs₂ ht₁ ht₂ hdom hout hK hfit hSp₁ hSp₂ q'

end Two

section Fork

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- Check the spawned child and the parent at each fresh identifier and legal split. -/
theorem NbR.fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ValidRuns M sem (fun _ => Set.univ) (fun _ => sem Qf) (insert a D₀)
        (κ (Sum.inr PUnit.unit)) pc ∧
      NbR M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem (fun _ => Set.univ) Sp (insert a D₀) (κ (Sum.inl a)) pp' ∧
      NbR M sem Sp (insert a D₀) (κ (Sum.inl a)) pp') :
    NbR M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p :=
  NbR.proof_fork hW hM hE hI hsem hv hchild hparent

end Fork

end Pool

end SSA

-- Original SC spellings resolve to the same constants.

namespace SSA.SC.Pool.NbR
export _root_.SSA.Pool.NbR (fork pool_two)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (bind)
end SSA.SC.Pool.RoR

namespace SSA.SC.Pool
export _root_.SSA.Pool (not_dead_act not_dead_thr)
end SSA.SC.Pool
