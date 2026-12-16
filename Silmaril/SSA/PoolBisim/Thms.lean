module

public import Silmaril.SSA.PoolBisim.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridgeFin.Thms
import Silmaril.Proofs.SSA.PoolBisim.All

/-!
# The unbounded typed pool bridge and the interpretation of resumptions

New results for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
See `docs/projects/ssa-pool-bisim.md` for hypotheses, attribution and source correspondences.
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

include hW hM hE hI hsem

/-- P7. Typed equality implies pool equivalence on arbitrary thread trees,
including infinite runs. Neither postcondition has to be monotone. -/
theorem Machine.TEq.equivS (h : M.TEq sem Q Sp D c d p) : Pool.EquivS M sem Sp D c d p :=
  ⟨PoolBisim.Proofs.teq_le hW hM hE hI hsem h, PoolBisim.Proofs.teq_le hW hM hE hI hsem h.symm⟩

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
end SSA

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
