module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyMerge.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyMerge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyMerge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Infinite 𝔸] in
/-- A node of the model is not a thread node. -/
theorem not_isThr_node {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X} :
    ¬ IsThr (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :=
  proof_not_isThr_node

/-- An exchange keeps the results. -/
theorem Exch.out_eq {K : KMap 𝔸} {t : 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ σ₀) :
    σ₀.out = σ.out :=
  Exch.proof_out_eq hx

section Rel

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {s t : 𝔸} {D₁ B N : Finset 𝔸} {σ₁ σ₁' σ₂ : Cfg 𝔸 S W Fml X} {b b' : Option ℕ}
  {K₂ : KMap 𝔸} {g₁ : Part 𝔸 W Fml} {q : E.Q}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool} {z : Part 𝔸 W Fml}

/-- The relation holds with more names known beside `E.sloppy`. -/
theorem SRel.mono {D₁' : Finset 𝔸}
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    (hD : D₁ ⊆ D₁') :
    SRel M sem E F s (D₁', σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u :=
  SRel.proof_mono hR hD

/-- The pools side by side. -/
theorem SRel.split
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u) :
    Split u.2.1 σ₁ σ₂ ∧ u.2.2.2.2 = q :=
  SRel.proof_split hR

/-- A step of the thread in front at a node of the model: a step with no exchange, which costs
nothing. -/
theorem SRel.front (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    {k₀ : S.Kind} {v₀ : S.Arg k₀} {κ₀ : S.Ret k₀ → Tree (thrSigF 𝔸 Fml S).R X}
    {ps : Part 𝔸 W Fml}
    (hcs : σ₁.pool.val s = some (Tree.node (⟨.inl k₀, v₀⟩ : (thrSigF 𝔸 Fml S).Act) κ₀, ps))
    (hF₁ : FitsAt sem σ₁ g₁ z) (hst : Step M sem σ₁ g₁ s B N σ₁')
    (hd : Disjoint B (D₁ ∪ supp z.1)) (hacc : acc = true → F q) :
    ∃ u', (gsys M sem E F).move u acc u' ∧
      SRel M sem E F s
        (D₁ ∪ N ∪ supp z.1, σ₁', ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u' :=
  SRel.proof_front hW hM hI hR hcs hF₁ hst hd hacc

/-- A step of a thread of the environment after its exchange: a step of the thread of the pool
after the exchange. -/
theorem SRel.back (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    {σ₀₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hF₁ : FitsAt sem σ₁ g₁ z) (hx₂ : Exch M sem K₂ t σ₂ σ₀₂)
    (hb : BStep M sem σ₀₂ t B N l σ₂') (hside' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁')
    (hbud : BudStep (AtThr σ₂ t ∧ ¬ F q) b b') (hacc : acc = true → F q)
    (hmv : Move sem σ₁ g₁ l σ₁' g₁') (hfit₁ : Fits sem σ₁' g₁')
    (hd : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ u', (gsys M sem E F).move u acc u' ∧
      SRel M sem E F s (D₁ ∪ N ∪ supp z.1, σ₁',
        ((b', K₂.add t B, σ₂', g₁', q) : (E.sloppy M sem F).Q)) u' :=
  SRel.proof_back hW hM hR hF₁ hx₂ hb hside' hbud hacc hmv hfit₁ hd

/-- A move of `E` beside the pool of the environment: a move of `E`. -/
theorem SRel.env (hW : NomSepAlg.W1 𝔸 W)
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u)
    {l : MvLbl 𝔸 W Fml X} {y : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q}
    (hF₁ : FitsAt sem σ₁ g₁ z) (hbe : BsEnv sem E (σ₂, g₁, q) B N l acc y)
    (hmv : Move sem σ₁ g₁ l σ₁' y.2.1) (hfit₁ : Fits sem σ₁' y.2.1)
    (hd : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ u', (gsys M sem E F).move u acc u' ∧
      SRel M sem E F s (D₁ ∪ N ∪ supp z.1, σ₁',
        ((if acc = true then none else b, K₂, y) : (E.sloppy M sem F).Q)) u' :=
  SRel.proof_env hW hR hF₁ hbe hmv hfit₁ hd

/-- **The pool with exchanges, with one thread in front, together.**  A run of the first segment
of the thread `s` beside `E.sloppy` is a run of the pool with exchanges beside `E`. -/
theorem merge_sloppy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (s : 𝔸) : Sys.Sim (segMark M sem E F s) (gsys M sem E F) (SRel M sem E F s) :=
  proof_merge_sloppy hW hM hI s

end Rel

end Pool

end SSA
