module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
import Silmaril.Proofs.SSA.KrishnaswamiErasure.Thread.PoolLeRCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCut.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## A dead state, where no action blocks -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- With (I0), an action that does not fault has an outcome whose new names are apart from a finite
set. -/
theorem not_waits_act (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅) {a : S.Act} {w : W}
    (hne : M.step a w ≠ none) (D : Finset 𝔸) :
    ∃ B b w', M.ActStep a w B b w' ∧ Disjoint B D :=
  proof_not_waits_act hnb hne D

/-- **With (I0), in a dead state with no fault each thread is at an end of its first segment**: it
waits, and not at an action of the model, so at a `join` or at an `acquire`. -/
theorem atEnd_of_dead {E : Env 𝔸 W Fml X} (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    (hd : (sys M sem E).Dead (D, σ, q)) (hF : FitsAt sem σ (E.part q) z)
    (hn : ¬ LFault M sem D σ) {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) : σ.AtEnd t :=
  proof_atEnd_of_dead hnb hd hF hn ht

/-! ## A stuck state, renamed -/

section Rename

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- A dead state, renamed by a permutation that fixes the names that the environment has for good,
is dead. -/
theorem dead_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q' : E.Q} (hd : (sys M sem E).Dead (D₂, σ₂, q')) :
    (sys M sem E).Dead (D₂.map π.toEmbedding, π • σ₂, π • q') :=
  proof_dead_smul hE hsem hN hπ hd

/-- From a state whose names are known, a run to a pool and a state of the environment renamed, by a
permutation that fixes the names known, where the pool and the state are dead with some names
known, is a run to a stuck state. -/
theorem StuckAt.of_reach_smul (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {Dp D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) (Dp, π • σ₂, π • q')) (hne : σ₂.pool.dom ≠ ∅)
    (hd : (sys M sem E).Dead (D₂, σ₂, q')) : StuckAt M sem E D σ q q' :=
  StuckAt.proof_of_reach_smul hW hE hsem hK hπ hr hne hd

/-- From a state whose names are known, a pool that is stuck at a state of the environment renamed
is stuck at the state: the permutation fixes the names known. -/
theorem StuckAt.rename (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {q' : E.Q}
    (h : StuckAt M sem E D σ q (π • q')) : StuckAt M sem E D σ q q' :=
  StuckAt.proof_rename hW hE hsem hK hπ h

end Rename

/-! ## The same first segment -/

section Same

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- With (I0), a run of a pool of one thread, with the invariant, to a dead state comes to an end of the
first segment of the thread: at the dead state the thread is at one, or it was at one before. -/
theorem reach_end_of_dead (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hG : Sound M sem E (D, σ, q)) (h1 : σ.pool.dom = {t}) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q' : E.Q} (hr : (sys M sem E).Reach (D, σ, q) (D₂, σ₂, q'))
    (hd : (sys M sem E).Dead (D₂, σ₂, q')) :
    ∃ u₁, (segSys M sem E t).Reach (D, σ, q) u₁ ∧ u₁.2.1.AtEnd t ∧
      (sys M sem E).Reach u₁ (D₂, σ₂, q') :=
  proof_reach_end_of_dead hnb hG h1 hr hd

/-- **If the first segment of `c'` has beside `E.seg` the exits of that of `c`, then where the pool of `c`
is stuck the pool of `c'` is**, if no action blocks and the pool of `c` has the invariant.  The two
pools have the one thread `t`, with the same part, and are the same but for its tree.  At the dead
state the thread is at an end of its first segment, or was at one before; the pool of `c'` comes
there too, renamed, and the two pools are one from there. -/
theorem stuck_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (h1 : σ.pool.dom = {t})
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ N s₁ o, M.AExitsTo (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) N s₁ o →
      M.AExitsTo (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) N s₁ o)
    (hG : Sound M sem E (D, σ, q)) {q' : E.Q} (hs : StuckAt M sem E D σ q q') :
    StuckAt M sem E D σ' q q' :=
  proof_stuck_of_cut hW hE hI hsem hnb hK ht hK' ht' hh h1 hF₀ hf hex hG hs

end Same

/-! ## Refinement of the first segments -/

section Bridge

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- **Refinement along frames of the first segments gives the fifth clause**, if no action blocks and
`c` is valid on runs. -/
theorem ShowsStuckS.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hv : ValidRuns M sem Post Sp D c p)
    (hc' : Supports (↑D : Set 𝔸) c') (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) :
    ShowsStuckS M sem Sp D c c' p :=
  ShowsStuckS.proof_of_cut hW hE hI hsem hnb hv hc' href

/-- **Refinement along frames of the first segments gives the order on runs**, for two trees valid on
runs, if no action blocks. -/
theorem LeR.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) : LeR M sem Sp D c c' p :=
  ⟨hv, hv', ShowsLeS.of_cut hW hE hI hsem hv.sup hv'.sup href,
    ShowsStuckS.of_cut hW hE hI hsem hnb hv hv'.sup href⟩

/-- Agreement along frames of the first segments gives `≃` on runs, for two trees valid on runs, if
no action blocks. -/
theorem EquivR.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) : EquivR M sem Sp D c c' p :=
  ⟨LeR.of_cut hW hE hI hsem hnb hv hv' (agreeNom_iff.1 hag).1,
    LeR.of_cut hW hE hI hsem hnb hv' hv (agreeNom_iff.1 hag).2⟩

end Bridge

end Pool

end SSA
