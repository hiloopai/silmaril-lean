module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyNode.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyNode.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

section Ret

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X']

/-- Two trees at `ret` that agree along frames with related ends have related results, knowing
the names known. -/
theorem RelNom.ret_inv {ρ : Finset 𝔸 → X → X' → W → Prop} {s : Finset 𝔸} {x : X} {x' : X'}
    {h : W} (hr : M.RelNom ρ s (Tree.ret x : Tree S.R X) (Tree.ret x' : Tree S.R X') h) :
    ρ s x x' h :=
  RelNom.proof_ret_inv hr

end Ret

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- Two trees at thread nodes that are equal at the type are at the same node, and their
continuations are related at each result and each part that the clause of the node gives. -/
theorem TEqRev.thr_inv {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : M.TEqRev sem Q Sp D c c' p) (hc : Pool.IsThr c) (hc' : Pool.IsThr c') :
    ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
      (κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧
      c' = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧
      NodeRel sem (M.TEqRev sem) Q Sp D k v κ κ' p :=
  TEqRev.proof_thr_inv h hc hc'

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-- **An infinite run is pushed along links.** -/
theorem push_links (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {q : E.Q}
    (hL : Links M sem D₀ σ τ) {D : Finset 𝔸} {K : KMap 𝔸} (hD : D₀ ⊆ D) (hFm : E.Marks F D)
    (hG : GInv M sem E (D, σ, (b, K, q))) (hi : (gsys M sem E F).Inf (D, σ, (b, K, q))) :
    ∃ (D' : Finset 𝔸) (K' : KMap 𝔸), D ⊆ D' ∧ GInv M sem E (D', τ, (b, K', q)) ∧
      (gsys M sem E F).Inf (D', τ, (b, K', q)) :=
  proof_push_links hW hM hE hI hsem hL hD hFm hG hi

/-- **A step at a thread node, with other continuations.**  The continuations `κ'` are related
to those of the node of the thread `t`, at what the clause of the node gives, knowing `G`; the
names that the step makes are not in `G`.  Then the pool in which `t` has the node with `κ'` has
the same step, and the pools after the two steps are linked. -/
theorem Step.node_link {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {B N G : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ, p))
    (hn : NodeRel sem (M.TEqRev sem) (fun _ => Set.univ) (σ.stopPost sem t) G k v κ κ' p)
    (hB : Disjoint B G) (hs : Step M sem σ g t B N σ') :
    ∃ σ'', Step M sem (σ.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p) g t
      B N σ'' ∧ Links M sem (G ∪ N) σ' σ'' :=
  Step.proof_node_link hF ht hn hB hs

/-! ## A link that knows the names of the state -/

omit [Infinite 𝔸] in
/-- The postcondition at `stop` of a thread has the names of the pool. -/
theorem stopPost_supports
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} (hσ : Supports (↑D : Set 𝔸) σ) (ht : t ∈ D)
    (D₁ : Finset 𝔸) : Supports (↑D : Set 𝔸) (σ.stopPost sem t D₁) :=
  proof_stopPost_supports hsem hσ ht D₁

/-- **A link that knows the names of the state.**  A link of `≈_T` from the tree of a thread,
which is safe knowing `D`, to a tree with names in `D`, knows any names; the second tree is safe
knowing `D`, and the link is one that knows `D`. -/
theorem link_known (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hσ : Supports (↑D : Set 𝔸) σ) (ht : t ∈ D) (hp : supp p ⊆ D)
    (hc : M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c p)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hl : M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem t) I c c' p) :
    M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c' p ∧
      M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem t) D c c' p :=
  proof_link_known hW hE hI hsem hσ ht hp hc hc' hl

/-! ## The step of the thread, without the exchange -/

/-- **A step after an exchange is a step of the thread.**  The thread `t` of a state of the pool
with exchanges, at a thread node, exchanges its tree for the tree at the end of a chain and
steps; the state after the step has an infinite run.  Then the thread has the same step from its
own tree, to a pool that has an infinite run of the pool with exchanges, with the same budget,
knowing more names.  By induction on the chain from its end: a link is a relation of the
continuations of the two nodes (`TEq.thr_inv`), the two nodes have the same step
(`Step.node_link`), and the run is pushed along the links of the pools after the steps
(`push_links`). -/
theorem unexchange (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {b b' : Option ℕ} {K K₁ : KMap 𝔸} {q : E.Q}
    {t : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hG : GInv M sem E (D, σ, (b, K, q)))
    (ht : σ.pool.val t = some (c, p)) (hc : IsThr c)
    (hch : Chain M sem (σ.stopPost sem t) (K.get t) p c c')
    (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem (σ.setThr t c' p) (E.part q) t B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) (hD₁ : D ∪ N ∪ supp z.1 ⊆ D₁) (hFm : E.Marks F D₁)
    (hG₁ : GInv M sem E (D₁, σ', (b', K₁, q)))
    (hi : (gsys M sem E F).Inf (D₁, σ', (b', K₁, q))) :
    ∃ (σ'' : Cfg 𝔸 S W Fml X) (D'' : Finset 𝔸) (K'' : KMap 𝔸),
      Step M sem σ (E.part q) t B N σ'' ∧ D₁ ⊆ D'' ∧
      GInv M sem E (D'', σ'', (b', K'', q)) ∧ (gsys M sem E F).Inf (D'', σ'', (b', K'', q)) :=
  proof_unexchange hW hM hE hI hsem hG ht hc hch hF hs hd hD₁ hFm hG₁ hi

end Pool

end SSA
