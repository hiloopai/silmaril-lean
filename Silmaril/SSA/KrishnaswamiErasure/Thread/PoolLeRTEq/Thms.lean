module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRTEq.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section StuckLe

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem StuckLe.trans (h : StuckLe M sem E G u v) (h' : StuckLe M sem E G v w) :
    StuckLe M sem E G u w :=
  StuckLe.proof_trans h h'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A state is stuck where a state that it comes to is. -/
theorem StuckLe.of_reach (h : (sys M sem E).Reach v u) : StuckLe M sem E G u v :=
  StuckLe.proof_of_reach h

/-- A state whose names are known, renamed and with other names known, is stuck where the state
is. -/
theorem StuckLe.catch (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hG : G ⊆ u.1)
    (hK : Known E u.1 u.2.1 u.2.2) (hπ : ∀ a ∈ G, π a = a) :
    StuckLe M sem E G u (Dp, π • u.2.1, π • u.2.2) :=
  StuckLe.proof_catch hW hE hsem hN hG hK hπ

variable {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- The fifth clause of two pools, as an order of states. -/
theorem stuckLe_of (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q)
    (h : ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q') :
    StuckLe M sem E G (D, σ, q) (D, σ', q) :=
  proof_stuckLe_of hW hE hsem hK h

/-- From a state that is stuck where `u` is, the pool is stuck at each state of `E` at which `u` is. -/
theorem StuckLe.stuckAt (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : StuckLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂))
    (hne : σ₂.pool.dom ≠ ∅) (hd : (sys M sem E).Dead (D₂, σ₂, q₂)) :
    StuckAt M sem E D σ' q q₂ :=
  StuckLe.proof_stuckAt hW hE hsem h hK' hr hne hd

end StuckLe

/-! ## A thread node -/

section Thr

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- **(P4) at a thread node, on runs, by what its clause gives.**  Let the node followed by `κ` and the
node followed by `κ'` be safe.  Let `κ r ≤ κ' r` on runs at each result `r` and each part that the clause
of the node gives, knowing the names that it gives: for a thread that may stop with a part of `Sp`,
and, for a child of a `fork`, with a part of the formula of the `fork`.  Then the node followed by `κ`
is below the node followed by `κ'`, on runs. -/
theorem LeR.thr (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hle : ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
      Gives sem G p k v r m G' p' → LeR M sem (m.stop sem Sp) G' (κ r) (κ' r) p') :
    LeR M sem Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  LeR.proof_thr hW hM hE hI hsem hSpm hs hs' hle

end Thr

/-! ## The roots of a tree and of the tree cut at a depth, the other way -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Two trees with the same root, the other way, with nothing said of the subtrees. -/
theorem Head.triv_flip
    {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {a b : Tree (thrSigF 𝔸 Fml S).R X} (h : Head Rt Eq a b) :
    Head (fun _ _ => True) Eq b a :=
  Head.proof_triv_flip h

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : TEqRel 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml}
  {o : Option Fml}

open Pool in
/-- **From the end of the first segment, for the fifth clause.**  Let `c` and `c'` be in one unfolding
of `≈_T` over a relation `R` that is inside `≤` with the fifth clause.  Where the thread of the pool of
`c` is at an end of its first segment, the pool of `c'` is stuck, from its start, where the pool of `c`
is from there, renamed by a permutation that fixes the names known at the start.  The proof is that
of `TEqFRev.at_end`. -/
theorem TEqFRev.at_end_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p →
      LeSRev M sem Sp D c c' p ∧ ShowsStuckS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) :
    StuckLe M sem E D u₁ (D, Cfg.one T t c' p o, q) :=
  TEqFRev.proof_at_end_stuck hW hM hE hI hsem hR hSpm hF hD hS hSp hfit hr he

open Pool in
/-- **The fifth clause is closed under one unfolding of `≈_T`**, where no action blocks.  Let `c` and
`c'` be in one unfolding of `≈_T` over a relation `R`, and let trees in `R` be in `≤` with the fifth
clause.  Then where the pool of `c` is stuck, the pool of `c'` is. -/
theorem TEqFRev.showsStuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p →
      LeSRev M sem Sp D c c' p ∧ ShowsStuckS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) :
    ShowsStuckS M sem Sp D₀ c c' p :=
  TEqFRev.proof_showsStuck hW hM hE hI hsem hnb hR hSpm hF

/-- **Two trees equal at a type, cut at the same depth, have the fifth clause**, where no action
blocks.  By induction on the depth, as `TEqRev.le_trunc`. -/
theorem TEqRev.stuck_trunc (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (k : ℕ) (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D c c' p) :
    Pool.ShowsStuckS M sem Sp D (Tree.trunc k c) (Tree.trunc k c') p :=
  TEqRev.proof_stuck_trunc hW hM hE hI hsem hnb k hQ hSp h

open Pool in
/-- **(P7), for the fifth clause.**  Let `c` and `c'` be equal at a type, for postconditions that grow
with the names known, and let no action block.  Beside every environment with names, where the pool
of `c` is stuck, the pool of `c'` is.

A run of the pool of `c` to a dead state is a run of the pool of `c` cut at a depth, to a state with the
same roots, which is dead.  The trees cut are in the order with the clause (`TEqRev.stuck_trunc`), so the
pool of `c'` cut has such a run; and it is a run of the pool of `c'`, to a state with the same roots. -/
theorem TEqRev.showsStuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p) :
    ShowsStuckS M sem Sp D₀ c c' p :=
  TEqRev.proof_showsStuck hW hM hE hI hsem hnb hQ hSp h

open Pool in
/-- **(P7), on runs: two trees equal at a type are in the order on runs**, where no action blocks. -/
theorem TEqRev.leR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p) :
    LeR M sem Sp D₀ c c' p :=
  LeR.of_leS (fun _ _ hD => hSp hD) (h.equivS hW hM hE hI hsem hQ hSp).1
    (h.showsStuck hW hM hE hI hsem hnb hQ hSp)

open Pool in
/-- **(P7), on runs: two trees equal at a type are equal on runs**, where no action blocks. -/
theorem TEqRev.equivR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p) :
    EquivR M sem Sp D₀ c c' p :=
  ⟨h.leR hW hM hE hI hsem hnb hQ hSp, h.symm.leR hW hM hE hI hsem hnb hQ hSp⟩

end Machine

end SSA
