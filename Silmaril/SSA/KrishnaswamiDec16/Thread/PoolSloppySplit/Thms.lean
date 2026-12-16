module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppySplit.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppySplit

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppySplit.lean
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

/-- **A step at a node of the model, seen from the thread.**  A thread that is safe knowing `Ks`,
with a part whose names are in `Ks`, steps with a frame, and the step makes the names `B`.  Then
its continuation is safe knowing `Ks` and `B`, and the names of its part are among these: the
step is a step from the part alone, and an action invents no name. -/
theorem safeD_base_local (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {Ks B : Finset 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g₀ w w' h' : W} {b : S.Ret k}
    (hs : M.SafeDRev sem Q Sp Ks (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hp : supp p ⊆ Ks) (hj : Join p.1 g₀ w) (hact : M.ActStep ⟨k, v⟩ w B b w')
    (hj' : Join h' g₀ w') (hB : Disjoint B Ks) :
    M.SafeDRev sem Q Sp (Ks ∪ B) (κ b) (h', p.2) ∧ supp ((h', p.2) : Part 𝔸 W Fml) ⊆ Ks ∪ B :=
  proof_safeD_base_local hW hM hI hQ hSp hs hp hj hact hj' hB

section Rel

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem atThr_congr {σ τ : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : τ.pool.val t = σ.pool.val t) :
    AtThr τ t ↔ AtThr σ t :=
  proof_atThr_congr h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- A thread at a thread node is at an end of its first segment. -/
theorem AtThr.atEnd {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : AtThr σ t) : σ.AtEnd t :=
  AtThr.proof_atEnd h

variable {s t : 𝔸} {D₀ D B N : Finset 𝔸} {σ σ₀ σ' : Cfg 𝔸 S W Fml X} {b b' : Option ℕ}
  {K : KMap 𝔸} {q : E.Q} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q} {acc : Bool}
  {z : Part 𝔸 W Fml}

/-- A step of the thread in front, which is not at an end of its first segment: it is a step at
a node of the model. -/
theorem UCore.front (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v) (hne : ¬ v.2.1.AtEnd s)
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) (hacc : acc = true → F q)
    (hI' : GInv M sem E (D ∪ N ∪ supp z.1, σ', (b, K.add s B, q))) :
    ∃ v', (segMark M sem E F s).move v acc v' ∧
      UCore M sem E F s D₀ (D ∪ N ∪ supp z.1, σ', (b, K.add s B, q)) v' :=
  UCore.proof_front hW hM hI hC hne hF hst hd hacc hI'

/-- A step of another thread, after an exchange: it is a move of `E.sloppy`. -/
theorem UCore.back (hW : NomSepAlg.W1 𝔸 W)
    (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v) (hts : s ≠ t)
    (hx : Exch M sem K t σ σ₀) (hF : FitsAt sem σ₀ (E.part q) z)
    (hst : Step M sem σ₀ (E.part q) t B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hbud : BudStep (AtThr σ t ∧ ¬ F q) b b') (hacc : acc = true → F q)
    (hI' : GInv M sem E (D ∪ N ∪ supp z.1, σ', (b', K.add t B, q))) :
    ∃ v', (segMark M sem E F s).move v acc v' ∧
      UCore M sem E F s D₀ (D ∪ N ∪ supp z.1, σ', (b', K.add t B, q)) v' :=
  UCore.proof_back hW hC hts hx hF hst hd hbud hacc hI'

/-- A move of a thread at `⊥`. -/
theorem UCore.spin (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v) {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p))
    (hacc : acc = true → F q) : (segMark M sem E F s).move v acc v :=
  UCore.proof_spin hC ht hacc

/-- A move of `E`: it is a move of `E.sloppy`. -/
theorem UCore.env (hC : UCore M sem E F s D₀ (D, σ, (b, K, q)) v)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hmove : (sys M sem E.ghost).move (D, σ, (b, K, q)) acc u') (hI' : GInv M sem E u') :
    ∃ v', (segMark M sem E F s).move v acc v' ∧ UCore M sem E F s D₀ u' v' :=
  UCore.proof_env hC hmove hI'

/-- **The pool with exchanges, with one thread in front, apart.**  A move of the pool with
exchanges beside `E` is a step of the first segment of the thread `s`, or a move of `E.sloppy`,
until `s` is at an end of its first segment. -/
theorem split_until (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (s : 𝔸) (D₀ : Finset 𝔸) :
    Sys.Until (gsys M sem E F) (segMark M sem E F s)
      (fun u v => UCore M sem E F s D₀ u v ∧ ¬ v.2.1.AtEnd s)
      (fun u v => UCore M sem E F s D₀ u v ∧ v.2.1.AtEnd s) :=
  proof_split_until hW hM hI s D₀

end Rel

end Pool

end SSA
