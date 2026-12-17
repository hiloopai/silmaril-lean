module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepLem.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The tree is a result. -/
def TreeIsRet (c : Tree (thrSigF 𝔸 Fml S).R Zr) : Prop := ∃ v : Zr, c = Tree.ret v

/-- The tree is at an action of the model. -/
def TreeIsAct (c : Tree (thrSigF 𝔸 Fml S).R Zr) : Prop :=
  ∃ (k : S.Kind) (v : S.Arg k) (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Zr),
    c = Tree.node ⟨.inl k, v⟩ κ

/-- The tree is at a thread node of the kind `o`. -/
def TreeIsOp (o : ThrKind.{u}) (c : Tree (thrSigF 𝔸 Fml S).R Zr) : Prop :=
  ∃ (v : (thrSigF 𝔸 Fml S).Arg (.inr o))
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr o, v⟩ → Tree (thrSigF 𝔸 Fml S).R Zr),
    c = Tree.node ⟨.inr o, v⟩ κ

/-- **`FwdStepOk` for the steps of a thread whose tree is of the form `K`.**  The real step is taken
apart: the names known `D`, the pool `σr` before and `σr'` after, the state `q` of the environment, the
thread `t`, the names `B` made and `N` learnt, the whole `z`; the tree of `t` is `c`, of the form `K`. -/
def FwdStepCase (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (K : Tree (thrSigF 𝔸 Fml S).R Zr → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q : (Env.goOn M sem E F d).Q) (t : 𝔸)
    (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (c : Tree (thrSigF 𝔸 Fml S).R Zr) (p : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr ((Env.goOn M sem E F d).part q) z →
    Step M sem σr ((Env.goOn M sem E F d).part q) t B N σr' →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    σr.pool.val t = some (c, p) → K c →
    CopyKept θ pre x σr σr' → SafeActs M l.2.1 →
    (q.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
      (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) ∧
      FwdAt M sem E own G Rs F τz d θ' pre gh' x (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q) l'

end

end SSA.V15c66f83.SC.Pool
