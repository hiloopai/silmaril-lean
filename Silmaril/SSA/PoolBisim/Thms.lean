module

public import Silmaril.SSA.PoolBisim.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridgeFin.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
import Silmaril.Proofs.SSA.PoolBisim.All
import Silmaril.Proofs.SSA.PoolBisim.Inversion
import Silmaril.Proofs.SSA.PoolBisim.Refine
import Silmaril.Proofs.SSA.PoolBisim.Strict
import Silmaril.Proofs.SSA.PoolBisim.Trans

/-!
# Unbounded pool refinement, programs with holes and the interpretation of resumptions

New results for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8, G6 and G4.
See `docs/ssa/guides/ssa-pool-bisim.md` for hypotheses, attribution and source correspondences.
-/

public section

universe u

namespace SSA
open Nom SepAlg Pool PoolBisim
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
  {c d : Tree (thrSigF 𝔸 Fml S).R X} {σ τ : Cfg 𝔸 S W Fml X}
  (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

/-- In particular, a machine that never faults satisfies local enabling. -/
theorem PoolBisim.localEnabled_of_noFault (h : ∀ a w, M.step a w ≠ none) : LocalEnabled M :=
  fun a w _ _ _ _ _ _ _ _ _ _ => h a w

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Set inclusion is exactly Krishnaswami's four-clause open-pool order. -/
theorem PoolBisim.observations_subset_iff : observations M sem E D σ q ⊆ observations M sem E D τ q ↔
    PoolLe M sem E D σ τ q :=
  PoolBisim.Proofs.observations_subset

/-! ## Typed refinement (P8) -/

namespace Machine

variable {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- Reflexivity on safe trees with precise locks and monotone postconditions. -/
theorem TRef.refl (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (hL : LocksPrecise sem p) (hs : M.SafeD sem Q Sp D c p) :
    M.TRef sem Q Sp D c c p :=
  (TEq.refl hI hW hsemL hQ hSp hp hL hs).tRef

/-- Preserve refinement when more names are known and the postconditions are weakened. -/
theorem TRef.weaken {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D' : Finset 𝔸} (h : M.TRef sem Q Sp D c c' p)
    (hD : D ⊆ D') (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) : M.TRef sem Q' Sp' D' c c' p :=
  PoolBisim.Proofs.ref_weaken h hD hQ hSp

/-- Transport a refinement along a finite permutation, including its postconditions. -/
theorem TRef.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (h : M.TRef sem Q Sp D c c' p) :
    M.TRef sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  PoolBisim.Proofs.ref_smul hE hsem π hQ hSp h

/-- A common thread action preserves refinement at every result and split,
including fresh names and both continuations of a fork. -/
theorem TRef.thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : ∀ G, D ⊆ G → NodeRel sem (M.TRef sem) Q Sp G k v κ κ' p) :
    M.TRef sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  PoolBisim.Proofs.ref_thr hp hs hs' hκ

/-- Related continuations remain related with more names known. -/
theorem TRef.nodeRel_weaken (hQ : Monotone Q) (hSp : Monotone Sp) {G G₂ : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hG : G ⊆ G₂)
    (h : NodeRel sem (M.TRef sem) Q Sp G k v κ κ' p) :
    NodeRel sem (M.TRef sem) Q Sp G₂ k v κ κ' p := fun r m G₂' p' hg => by
  obtain ⟨G', hG', hg'⟩ := hg.anti hG
  exact (h r m G' p' hg').weaken hG' (m.post_sub fun _ _ h => hQ h)
    (m.stop_sub sem fun _ _ h => hSp h)

/-- For monotone postconditions it suffices to check continuations at the initial names. -/
theorem TRef.thr' (hQ : Monotone Q) (hSp : Monotone Sp) {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : NodeRel sem (M.TRef sem) Q Sp D k v κ κ' p) :
    M.TRef sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  TRef.thr hp hs hs' fun _ hG => TRef.nodeRel_weaken hQ hSp hG hκ

/-- On safe machine trees, nominal first-segment refinement gives typed refinement. -/
theorem TRef.thrF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hs : M.SafeD sem Q Sp D (Tree.thrF c) p) (hs' : M.SafeD sem Q Sp D (Tree.thrF c') p)
    (href : M.RefNom D c c' p.1) : M.TRef sem Q Sp D (Tree.thrF c) (Tree.thrF c') p :=
  PoolBisim.Proofs.ref_thrF hE hI hW hp hc hc' hs hs' href

/-- On two safe machine trees with known names the order is exactly
Krishnaswami's original refinement along frames. -/
theorem TRef.thrF_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hs : M.SafeD sem Q Sp D (Tree.thrF c) p) (hs' : M.SafeD sem Q Sp D (Tree.thrF c') p) :
    M.TRef sem Q Sp D (Tree.thrF c) (Tree.thrF c') p ↔ M.RefNom D c c' p.1 :=
  ⟨PoolBisim.Proofs.ref_nom hE hI hW, TRef.thrF hE hI hW hp hc hc' hs hs'⟩

/-- At a common thread action the sufficient continuation test of `thr`
is also necessary. Test the immediate exit in an idle environment. -/
theorem TRef.thr_iff {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p) :
    M.TRef sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p ↔
      ∀ G, D ⊆ G → NodeRel sem (M.TRef sem) Q Sp G k v κ κ' p :=
  ⟨fun hr _ hG => PoolBisim.Proofs.ref_node_inv hr hG, TRef.thr hp hs hs'⟩

variable {Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D₁ D₂ : Finset 𝔸} {c'' : Tree (thrSigF 𝔸 Fml S).R X}

/-- Compose simulations at different postconditions and known names.
The outer trees must be safe at the common target type. -/
theorem TRef.trans' (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hD : D ⊆ D₁ ∪ D₂) (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    (h₁ : M.TRef sem Q₁ Sp₁ D₁ c c' p) (h₂ : M.TRef sem Q₂ Sp₂ D₂ c' c'' p)
    (hs : M.SafeD sem Q Sp D c p) (hs'' : M.SafeD sem Q Sp D c'' p) :
    M.TRef sem Q Sp D c c'' p :=
  PoolBisim.Proofs.ref_trans hE hI hW hsem hsemL hQ hSp hD hp hL h₁ h₂ hs hs''

/-- Transitivity at a fixed type under the hypotheses of Krishnaswami's `TEq.trans`. -/
theorem TRef.trans (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hL : LocksPrecise sem p) (h₁ : M.TRef sem Q Sp D c c' p) (h₂ : M.TRef sem Q Sp D c' c'' p) :
    M.TRef sem Q Sp D c c'' p :=
  TRef.trans' hE hI hW hsem hsemL hQ hSp Finset.subset_union_left h₁.unfold.part hL h₁ h₂
    h₁.unfold.safe h₂.unfold.safe'

end Machine

/-! ## Open pools -/

include hW hM hE hI hsem

/-- Ordered P7 (P8). Every open-pool observation on the left is possible
on the right, even with unbounded thread depth. -/
theorem Machine.TRef.leS (h : M.TRef sem Q Sp D c d p) : Pool.LeS M sem Sp D c d p :=
  PoolBisim.Proofs.ref_le hW hM hE hI hsem h

/-- Both silent divergence and infinitely many marked moves are preserved. -/
theorem Machine.TRef.showsInf (h : M.TRef sem Q Sp D c d p) : ShowsInfS M sem Sp D c d p :=
  (h.leS hW hM hE hI hsem).shows.inf

/-- P7. Typed equality implies pool equivalence on arbitrary thread trees,
including infinite runs. Neither postcondition has to be monotone. -/
theorem Machine.TEq.equivS (h : M.TEq sem Q Sp D c d p) : Pool.EquivS M sem Sp D c d p :=
  ⟨h.tRef.leS hW hM hE hI hsem, h.symm.tRef.leS hW hM hE hI hsem⟩

/-- The two infinite-run clauses left open in P7. -/
theorem Machine.TEq.showsInf (h : M.TEq sem Q Sp D c d p) : ShowsInfS M sem Sp D c d p :=
  (h.equivS hW hM hE hI hsem).1.shows.inf

/-- G4 at a type. Bisimilar trees safe here give equivalent open pools.
Fitting supplies lock precision where needed. There is no global precision
or postcondition monotonicity premise. -/
theorem Machine.Bisim.equivS (hb : M.Bisim c d)
    (hc : M.SafeD sem Q Sp D c p) (hd : M.SafeD sem Q Sp D d p) :
    Pool.EquivS M sem Sp D c d p :=
  PoolBisim.Proofs.bisim_safe hW hM hE hI hsem hb hc hd

/-- G4 on all finitely supported trees of a locally enabled machine.
Symmetry of bisimulation gives the reverse inclusion. -/
theorem Machine.Bisim.showsLeS (hl : LocalEnabled M) (hc : Supports (↑D : Set 𝔸) c)
    (hd : Supports (↑D : Set 𝔸) d) (h : M.Bisim c d) : ShowsLeS M sem Sp D c d p :=
  PoolBisim.Proofs.bisim_shows hW hM hE hI hsem hl hc hd h

namespace PoolBisim

/-- Replacing pointwise bisimilar trees preserves all four observations in any
known, fitting pool of a locally enabled machine. -/
theorem observations_all (hl : LocalEnabled M) (hσ : Known E D σ q) (hτ : Known E D τ q)
    (hf : Fits sem σ (E.part q)) (hr : PRel M.Bisim Eq σ τ) :
    observations M sem E D σ q = observations M sem E D τ q :=
  Proofs.observations_all hW hM hE hI hsem (Or.inl hl) hσ hτ hf hr

/-- Pointwise bisimulation in two good pools suffices without local enabling. -/
theorem observations_all_safe (hσ : Known E D σ q) (hτ : Known E D τ q)
    (hg : Good M sem D σ (E.part q)) (hg' : Good M sem D τ (E.part q)) (hr : PRel M.Bisim Eq σ τ) :
    observations M sem E D σ q = observations M sem E D τ q :=
  Proofs.observations_all hW hM hE hI hsem (Or.inr ⟨hg, hg'⟩) hσ hτ hg.fits hr

/-- Simultaneous forward refinement of the changed threads of a good pool.
All four observations are included, with the same table, outbox, tokens and parts. -/
theorem observations_all_tRef
    (hσ : Known E D σ q) (hτ : Known E D τ q) (hg : Good M sem D σ (E.part q))
    (hr : PRel (fun _ _ => True) Eq σ τ)
    (ht : ∀ t c d p, σ.pool.val t = some (c, p) → τ.pool.val t = some (d, p) →
      c = d ∨ M.TRef sem (fun _ => Set.univ) (σ.stopPost sem t) D c d p) :
    observations M sem E D σ q ⊆ observations M sem E D τ q :=
  observations_subset_iff.2 (Proofs.poolLe_all_tRef hW hM hE hI hsem hσ hτ hg hr ht)

/-- Simultaneous typed replacement in any good, known pool. Only changed
threads need an equality proof, at their own part and stop postcondition. -/
theorem observations_all_tEq
    (hσ : Known E D σ q) (hτ : Known E D τ q) (hg : Good M sem D σ (E.part q))
    (hr : PRel (fun _ _ => True) Eq σ τ)
    (ht : ∀ t c d p, σ.pool.val t = some (c, p) → τ.pool.val t = some (d, p) →
      c = d ∨ M.TEq sem (fun _ => Set.univ) (σ.stopPost sem t) D c d p) :
    observations M sem E D σ q = observations M sem E D τ q :=
  Proofs.observations_all_tEq hW hM hE hI hsem hσ hτ hg hr ht

/-! ## The quotient at a fixed type -/

/-- The pool class obtained from a safe resumption is the class of any
representative safe at that type. This requires no local enabling. -/
theorem safeResToPool_toSafeRes (m : SafeTree M sem Q Sp D p) :
    safeResToPool (toSafeRes hE hI hW m) = Quotient.mk (safePoolSetoid M sem Q Sp D p) m := by
  let r := toSafeRes hE hI hW m
  have hb : M.Bisim r.2.choose.1.1 m.1.1 := Machine.toRes_eq_iff.1 r.2.choose_spec
  exact Quotient.sound (hb.equivS hW hM hE hI hsem r.2.choose.2 m.2)

/-- At any type, the pool quotient is an image of the safe part of the
original resumption monad. -/
theorem safeResToPool_surjective :
    Function.Surjective (safeResToPool : SafeRes M sem Q Sp D p hE hI hW → _) := by
  intro z
  obtain ⟨m, rfl⟩ := Quotient.exists_rep z
  exact ⟨toSafeRes hE hI hW m, safeResToPool_toSafeRes hW hM hE hI hsem m⟩

/-- Two safe representatives map to the same class exactly when they are
equivalent in the original typed open-pool semantics. -/
theorem safeResToPool_eq_iff (c d : SafeTree M sem Q Sp D p) :
    safeResToPool (toSafeRes hE hI hW c) = safeResToPool (toSafeRes hE hI hW d) ↔
      Pool.EquivS M sem Sp D c.1.1 d.1.1 p := by
  rw [safeResToPool_toSafeRes hW hM hE hI hsem, safeResToPool_toSafeRes hW hM hE hI hsem]
  exact ⟨fun e => Quotient.exact e, fun h => Quotient.sound h⟩

/-! ## The map from resumptions to open-pool behavior -/

variable {m m' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X}

omit hM hI in
/-- Equality of pool classes is equality of all open-pool tests at any
common support. No local enabling assumption is required. -/
theorem toPool_eq_iff (hm : Supports (↑D : Set 𝔸) m.1) (hm' : Supports (↑D : Set 𝔸) m'.1) :
    toPool M sem m = toPool M sem m' ↔
      ∀ p, ShowsLe M sem D m.1 m'.1 p ∧ ShowsLe M sem D m'.1 m.1 p :=
  Proofs.toPool_eq_iff hW hE hsem hm hm'

/-- Bisimilar trees have equal pool classes, with no common support to supply. -/
theorem toPool_eq_of_bisim (hl : LocalEnabled M) (hb : M.Bisim m.1 m'.1) :
    toPool M sem m = toPool M sem m' :=
  Proofs.toPool_eq_of_bisim hW hM hE hI hsem hl hb

/-- G4. Interpret every resumption by its open-pool behavior. The kernel
theorem above justifies the quotient lift. -/
@[expose] noncomputable def resToPool (hl : LocalEnabled M) :
    (M.res Fml hE hI hW).T X → PoolClass M sem X :=
  Quotient.lift (toPool M sem) fun _ _ hb => toPool_eq_of_bisim hW hM hE hI hsem hl hb

/-- The lift sends the resumption of a tree to its pool class. -/
theorem resToPool_toRes (hl : LocalEnabled M) (m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) :
    resToPool hW hM hE hI hsem hl ((M.toRes Fml hE hI hW).app m) = toPool M sem m :=
  rfl

/-- Every pool class arises from a resumption. -/
theorem resToPool_surjective (hl : LocalEnabled M) :
    Function.Surjective (resToPool (X := X) hW hM hE hI hsem hl) := by
  intro z
  obtain ⟨m, rfl⟩ := Quotient.exists_rep z
  exact ⟨(M.toRes Fml hE hI hW).app m, rfl⟩

/-- The computation rule determines the map on all resumptions. -/
theorem resToPool_unique (hl : LocalEnabled M) (f : (M.res Fml hE hI hW).T X → PoolClass M sem X)
    (hf : ∀ m, f ((M.toRes Fml hE hI hW).app m) = toPool M sem m) :
    f = resToPool hW hM hE hI hsem hl := by
  funext r
  obtain ⟨m, rfl⟩ := Machine.toRes_surjective r
  exact hf m

section Operations

variable (hl : LocalEnabled M) {Y : Type u} [Nominal 𝔸 Y]
include hl

/-- Return in the resumption monad gives the pool class of a return tree. -/
theorem resToPool_ret (a : X) :
    resToPool hW hM hE hI hsem hl ((M.res Fml hE hI hW).ret a) = toPool M sem (FsTree.ret a) :=
  rfl

/-- Compute the pool class after sequencing by any admissible tree lift. -/
theorem resToPool_bind (b : FsTree 𝔸 (thrSigF 𝔸 Fml S) Y)
    (f : Y → FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (hadm : FsTree.Adm f) :
    resToPool hW hM hE hI hsem hl ((M.res Fml hE hI hW).bind ((M.toRes Fml hE hI hW).app b)
      (fun y => (M.toRes Fml hE hI hW).app (f y))) = toPool M sem (FsTree.bind b f) := by
  rw [← (M.toRes Fml hE hI hW).app_bind b hadm]
  rfl

/-- Compute the pool class after iteration by any admissible tree lift. -/
theorem resToPool_dagger (f : Y → FsTree 𝔸 (thrSigF 𝔸 Fml S) (X ⊕ Y)) (y : Y)
    (hadm : FsTree.Adm f) :
    resToPool hW hM hE hI hsem hl ((M.res Fml hE hI hW).dagger
      (fun z => (M.toRes Fml hE hI hW).app (f z)) y) = toPool M sem (FsTree.dagger f y) := by
  rw [← (M.toRes Fml hE hI hW).app_dagger y hadm]
  rfl

end Operations

/-! ## Evaluating at a concrete pool start -/

/-- Evaluating a resumption gives exactly the open-pool observations of
any representative supported at this start. No safety premise is required. -/
theorem resObservations_toRes (hl : LocalEnabled M)
    (m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (hm : Supports (↑D : Set 𝔸) m.1)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t m.1 p o) (E.part q)) :
    resObservations sem ((M.toRes Fml hE hI hW).app m) E D T t p o q =
      observations M sem E D (Cfg.one T t m.1 p o) q :=
  Proofs.res_eq hW hM hE hI hsem hl m hm hs hf

/-- Without local enabling, the same computation holds at a type for
representatives safe there. -/
theorem safeResObservations_toRes
    (m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (hm : M.SafeD sem (fun _ => Set.univ) Sp D m.1 p)
    (hs : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t m.1 p o) (E.part q)) :
    safeResObservations sem Sp ((M.toRes Fml hE hI hW).app m) E D T t p o q =
      observations M sem E D (Cfg.one T t m.1 p o) q :=
  Proofs.safe_res_eq hW hM hE hI hsem m hm hs ho hf

variable (hl : LocalEnabled M) {Y : Type u} [Nominal 𝔸 Y]
include hl

/-- The interpretation of a return is the pool of the return tree. -/
theorem resObservations_ret (a : X)
    (hs : Start E D T t p o q) (ha : supp a ⊆ D)
    (hf : Fits sem (Cfg.one T t (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R X) p o) (E.part q)) :
    resObservations sem ((M.res Fml hE hI hW).ret a) E D T t p o q =
      observations M sem E D (Cfg.one T t (Tree.ret a) p o) q := by
  rw [← (M.toRes Fml hE hI hW).app_ret]
  exact resObservations_toRes hW hM hE hI hsem hl _ (Tree.supports_ret_iff.2 (supports_iff_supp.2 ha)) hs hf

/-- Sequencing in the resumption monad is interpreted by sequencing the trees. -/
theorem resObservations_bind (b : FsTree 𝔸 (thrSigF 𝔸 Fml S) Y)
    (f : Y → FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (hadm : FsTree.Adm f)
    (hs : Start E D T t p o q) (hb : Supports (↑D : Set 𝔸) (FsTree.bind b f).1)
    (hf : Fits sem (Cfg.one T t (FsTree.bind b f).1 p o) (E.part q)) :
    resObservations sem ((M.res Fml hE hI hW).bind ((M.toRes Fml hE hI hW).app b)
      (fun y => (M.toRes Fml hE hI hW).app (f y))) E D T t p o q =
      observations M sem E D (Cfg.one T t (FsTree.bind b f).1 p o) q := by
  rw [← (M.toRes Fml hE hI hW).app_bind b hadm]
  exact resObservations_toRes hW hM hE hI hsem hl _ hb hs hf

/-- Iteration in the resumption monad is interpreted by the full tree loop. -/
theorem resObservations_dagger (f : Y → FsTree 𝔸 (thrSigF 𝔸 Fml S) (X ⊕ Y)) (y : Y)
    (hadm : FsTree.Adm f) (hs : Start E D T t p o q)
    (hb : Supports (↑D : Set 𝔸) (FsTree.dagger f y).1)
    (hf : Fits sem (Cfg.one T t (FsTree.dagger f y).1 p o) (E.part q)) :
    resObservations sem ((M.res Fml hE hI hW).dagger
      (fun z => (M.toRes Fml hE hI hW).app (f z)) y) E D T t p o q =
      observations M sem E D (Cfg.one T t (FsTree.dagger f y).1 p o) q := by
  rw [← (M.toRes Fml hE hI hW).app_dagger y hadm]
  exact resObservations_toRes hW hM hE hI hsem hl _ hb hs hf

end PoolBisim

/-! ## Krishnaswami's semantic programs with holes (G6, P4, P6) -/

namespace Pool

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}
  {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} {h g w : W}

omit hW hM hE hI hsem in
/-- The pointwise simulations already give both typing derivations. -/
theorem Fill.TRef.has (hr : Fill.TRef M sem ty sr r r') :
    Fill.Has M sem ty sr r ∧ Fill.Has M sem ty sr r' :=
  ⟨⟨hr.1, fun k γ D p a b c d => (hr.2.2 k γ D p a b c d).unfold.safe⟩,
    ⟨hr.2.1, fun k γ D p a b c d => (hr.2.2 k γ D p a b c d).unfold.safe'⟩⟩

omit hW hM hE hI hsem in
theorem Fill.TEq.tRef (hr : Fill.TEq M sem ty sr r r') : Fill.TRef M sem ty sr r r' :=
  ⟨hr.1, hr.2.1, fun k γ D p a b c d => (hr.2.2 k γ D p a b c d).tRef⟩

theorem Fill.TRef.le (hr : Fill.TRef M sem ty sr r r') : Fill.Le M sem ty sr r r' :=
  fun k γ D p a b c d => (hr.2.2 k γ D p a b c d).leS hW hM hE hI hsem

theorem Fill.TEq.equiv (hr : Fill.TEq M sem ty sr r r') : Fill.Equiv M sem ty sr r r' :=
  fun k γ D p a b c d => (hr.2.2 k γ D p a b c d).equivS hW hM hE hI hsem

/-- Substitution into a semantic program preserves all four open-pool
observations, including at a nonempty stop postcondition. -/
theorem Holed.le_of_tRef (hr : Fill.TRef M sem ty sr r r')
    (hΦ : Holed M sem ty Φ Q Sp D p) (hs : sr ⊆ D) : LeS M sem Sp D (Φ r) (Φ r') p :=
  hΦ.le hW hM hE hI hsem hr.has.1 hr.has.2 (hr.le hW hM hE hI hsem) hs

theorem Holed.equiv_of_tEq (hr : Fill.TEq M sem ty sr r r')
    (hΦ : Holed M sem ty Φ Q Sp D p) (hs : sr ⊆ D) : EquivS M sem Sp D (Φ r) (Φ r') p :=
  hΦ.equiv hW hM hE hI hsem hr.tRef.has.1 hr.tRef.has.2 (hr.equiv hW hM hE hI hsem) hs

/-- Ordered G6. In every closed semantic hole program both schedulers
avoid faults and every left outcome occurs on the right. -/
theorem Fill.TRef.ctxLe [Nonempty Fml] (hr : Fill.TRef M sem ty sr r r') :
    Fill.CtxLe M sem ty sr r r' :=
  Fill.ctxLe hW hM hE hI hsem hr.has.1 hr.has.2 (hr.le hW hM hE hI hsem)

/-- G6. Full scheduler outcomes agree in every closed semantic hole program. -/
theorem Fill.TEq.ctxEq [Nonempty Fml] (hr : Fill.TEq M sem ty sr r r') :
    Fill.CtxEq M sem ty sr r r' :=
  Fill.ctxEq hW hM hE hI hsem hr.tRef.has.1 hr.tRef.has.2 (hr.equiv hW hM hE hI hsem)

omit hW hM hE hI hsem in
/-- Once the outer option rules out faults, the inner `none` witnesses divergence. -/
theorem none_mem_out_iff {b : Tree S.R X} {O : Set (Option (Nom.Res 𝔸 (X × W)))}
    (ho : M.out b w = some O) : none ∈ O ↔ M.Diverges b w := by
  unfold Machine.out at ho
  split at ho <;> cases ho
  simp

omit hW hM hE hI hsem in
/-- An inclusion of nonfaulting outcomes transports actual may-divergence. -/
theorem OutLe.diverges {b b' : Tree S.R X} (ho : OutLe (M.out b w) (M.out b' w)) :
    M.Diverges b w → M.Diverges b' w := by
  obtain ⟨O, O', h₁, h₂, hi⟩ := ho
  exact fun hd => (none_mem_out_iff h₂).1 (hi ((none_mem_out_iff h₁).2 hd))

omit hW hM hE hI hsem in
/-- No bound on the number of thread actions or scheduler steps. -/
theorem Fill.CtxLe.diverges (hr : Fill.CtxLe M sem ty sr r r')
    (hΦ : Holed M sem ty Φ Q (fun _ => ∅) D (h, emp))
    (hs : sr ⊆ D) (hh : supp h ⊆ D) (hg : supp g ⊆ D) (hj : Join h g w) :
    M.withSched.Diverges (run (St.init (Tree.forget (Φ r)))) w →
      M.withSched.Diverges (run (St.init (Tree.forget (Φ r')))) w :=
  (hr.2.2 X Φ Q D h g w hΦ hs hh hg hj).diverges

omit hM hI hsem in
/-- Typing rules out faults on both sides, so contextual equality also
preserves and reflects may-divergence. -/
theorem Fill.CtxEq.diverges_iff [Nonempty Fml] (hr : Fill.CtxEq M sem ty sr r r')
    (hΦ : Holed M sem ty Φ Q (fun _ => ∅) D (h, emp))
    (hs : sr ⊆ D) (hh : supp h ⊆ D) (hg : supp g ⊆ D) (hj : Join h g w) :
    M.withSched.Diverges (run (St.init (Tree.forget (Φ r)))) w ↔
      M.withSched.Diverges (run (St.init (Tree.forget (Φ r')))) w := by
  obtain ⟨O, _, h₁, _⟩ := (hr.ctxLe hW hE).2.2 X Φ Q D h g w hΦ hs hh hg hj
  have h₂ := (hr.2.2 X Φ Q D h g w hΦ hs hh hg hj).symm.trans h₁
  exact (none_mem_out_iff h₁).symm.trans (none_mem_out_iff h₂)

end Pool

end SSA

namespace SSA.PoolBisim
open Machine.DetCounter SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Strict typed refinement under a fresh fork on Krishnaswami's token
machine. One child holds the token and diverges, the other first releases
it. Their parents return. The example separates the two directions of
`TRef` and gives forward inclusion of all pool observations. -/
theorem strict_fork (D : Finset 𝔸) :
    let p : Part 𝔸 Machine.DetCounter.Tok PUnit := (.held, emp)
    let sem := fun _ : PUnit => ({p} : Set (Part 𝔸 Machine.DetCounter.Tok PUnit))
    let fork := fun b : Tree sig.R PUnit =>
      Tree.node (⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩ : (thrSigF 𝔸 PUnit sig).Act)
        (Sum.elim (fun _ => Tree.ret PUnit.unit) (fun _ => Tree.thrF b))
    (mach 𝔸).TRef sem (fun _ => Set.univ) (fun _ => ∅) D (fork ⊥) (fork freeBot) p ∧
      Pool.Le (mach 𝔸) sem D (fork ⊥) (fork freeBot) p ∧
      ¬ (mach 𝔸).TRef sem (fun _ => Set.univ) (fun _ => ∅) D (fork freeBot) (fork ⊥) p :=
  Proofs.strict_fork D

end SSA.PoolBisim

namespace SSA.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The concurrent model satisfies the full bridge predicate of P7. -/
theorem poolBridgeT (T : ThrModel I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    PoolBridgeT T :=
  fun h => h.equivS hW (Model.mt_persAct hL hW) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW) T.sem_smul

end SSA.Ref
