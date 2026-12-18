module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyS4.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolTight.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V96c4f21a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)
open scoped Pointwise ProdAlg

section Stage

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- **(S3) on runs, with (S4) in it: what is to be shown.**  The hypotheses: those of (S3) at `E`; those
of (PE); `GivenChainOk` at the type of the results of `c'`; (S3) on a transition at every environment
(it is used at `E` and at `Env.roundEnv M sem E F`); the hypotheses of uniformity on runs, the
premise of `fix-unif`, and that a result that is valid for a round has `Jr`.  Then there is a relation `R` between the real states and the lazy states of a
stage, at a renaming, a list of stand-ins, a ghost and a state of the rest layer, such that: `R` is
inside `FwdAt`; the first states of a stage are in `R`; a step of the real pool from a state of `R` is
a step of the lazy pool, the state of the lazy environment stays, and the states after are in `R`; a
move of the real environment with the mark `acc` is a move of the lazy environment with the mark `acc`
and then moves that are not marked, to a state in `R`.  The renaming after agrees with the one before
at each name known whose image the lazy side knows.  **`CopyKept`, the hypothesis on a take of a thread of the rest, and the
hypothesis on what the pool gives to a move of the liberal environment, are not hypotheses**: (S4)
owes the three.  What stays of the hypotheses of `FwdStepOk` and `FwdMoveOk` on a transition: the actions
of the lazy pool are safe; the results of the real pool are good; the real rest has no result; if the
pool of the real rest has a thread (the result of the round is taken) it has one after a move, and
the real pool has no result.  `R` is the invariant of (S4)
(refinement.md): a lazy reading of every round begun.  A proposition: it is not proved. -/
def FwdRunOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Y ⊕ A' → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  FwdHyp M sem E fz own G Rs F (Sum.map id τ) (Tree.go c) Jr →
  PEHyp M sem own →
  GivenChainOk (X := Y ⊕ A') M sem (fun _ => ∅) own →
  (∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
      (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
      (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
      FwdStepOk M sem E' fz own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr' ∧
      FwdMoveOk M sem E' fz own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr') →
  UnifHypR M sem J J' sd c c' τ →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  (∀ (D : Finset 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), G ⊆ D →
    (z, p) ∈ sumPost Set.univ (J D) → Jr z p) →
  ∃ R : FinPerm 𝔸 → List (𝔸 × 𝔸) → BkGh 𝔸 → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q → Prop,
    (∀ θ pre gh x r l, R θ pre gh x r l →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l) ∧
    (∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
        (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
      RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
      PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
      Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
        Disjoint s o.free) →
      Disjoint (tkn g) o.free → Disjoint G o.free →
      Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
      (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
      g = (SSA.SC.Pool.Env.liberal M sem E F).part o →
      Known (Env.goOn M sem E F (Tree.go c)) D σr
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
      StageOk M sem J sd G c c' τ D σr g o →
      R 1 [] ⟨∅⟩ (LzSt.start S Y g o sn)
        (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
        (D, σ, Sum.inl (LzSt.start S Y g o sn))) ∧
    (∀ θ pre gh x r r' l, R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' → SafeActs M l.2.1 →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre gh' x r' l') ∧
    (∀ θ pre gh x r r' l (acc : Bool), R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F (Tree.go c))).move r acc r' →
      (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p) →
      r'.2.2.1.out = FMap.empty →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty) →
      (r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
        (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
        Relation.ReflTransGen
          (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre' gh' x' r' l')

end Stage

end SSA.V96c4f21a.SC.Pool
