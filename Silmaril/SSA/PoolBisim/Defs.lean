module

public import Silmaril.SSA.Krishnaswami.Seg.Res.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms

/-!
# Typed refinement and open-pool observations of Neel Krishnaswami’s resumptions

New results for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8, G6 and G4.
See `docs/ssa/guides/ssa-pool-bisim.md` for hypotheses, attribution and source correspondences.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- If an outcome preserves a frame and its new names avoid the action, the
action does not fault on its own part. Empty outcome sets need no such test. -/
def LocalEnabled (M : Machine 𝔸 S W) : Prop :=
  ∀ (a : S.Act) (h g w : W) (B : Finset 𝔸) (b : S.Ret a.kind) (w' h' : W),
    Join h g w → M.ActStep a w B b w' → Disjoint B (supp a) → Join h' g w' → M.step a h ≠ none

/-- A query about an open pool. An infinite run has infinitely many marked
environment moves. Divergence uses no further such moves, marked or unmarked. -/
inductive Observation (S : ActSig.{u}) (E : Pool.Env 𝔸 W Fml X) : Type u where
  | ends (last : Cfg 𝔸 S W Fml X) (q : E.Q)
  | covers (q : E.Q)
  | divAt (q : E.Q)
  | infs

/-- Exactly the four predicates in Krishnaswami's order on open pools. -/
def observations (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q) :
    Set (Observation S E) :=
  {v | match v with
    | .ends τ r => Ends M sem E D σ q τ r
    | .covers r => Covers M sem E D σ q r
    | .divAt r => DivAt M sem E D σ q r
    | .infs => Infs M sem E D σ q}

/-- Equality of all open-pool tests once a finite set of names is known.
`ShowsLe` has no safety premise and accepts every optional stop token.
Taking unions lets two comparisons use different name sets. -/
def poolSetoid (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (X : Type u) [Nominal 𝔸 X] : Setoid (FsTree 𝔸 (thrSigF 𝔸 Fml S) X) where
  r c d := ∃ D, ∀ p, ShowsLe M sem D c.1 d.1 p ∧ ShowsLe M sem D d.1 c.1 p
  iseqv.refl c := ⟨∅, fun p => ⟨ShowsLeS.refl _ ∅ c.1 p, ShowsLeS.refl _ ∅ c.1 p⟩⟩
  iseqv.symm := fun ⟨D, h⟩ => ⟨D, fun p => (h p).symm⟩
  iseqv.trans := fun ⟨D, h⟩ ⟨G, k⟩ => ⟨D ∪ G, fun p =>
    ⟨((h p).1.mono Finset.subset_union_left).trans ((k p).1.mono Finset.subset_union_right),
     ((k p).2.mono Finset.subset_union_right).trans ((h p).2.mono Finset.subset_union_left)⟩⟩

/-- Open-pool behavior across all environments and parts, up to equality of
the four observations. `toPool_eq_iff` permits any common support. -/
def PoolClass (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (X : Type u) [Nominal 𝔸 X] : Type u :=
  Quotient (poolSetoid M sem X)

/-- The open-pool behavior of a finitely supported thread tree. -/
def toPool (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) : PoolClass M sem X :=
  Quotient.mk (poolSetoid M sem X) m

variable {hE : M.Equivariant} {hI : M.NoInvent} {hW : NomSepAlg.W1 𝔸 W}

/-- Interpret a resumption at a pool start by representatives supported by the
known names. Under local enabling, every such representative gives this same set. -/
def resObservations (sem : Fml → Set (Part 𝔸 W Fml)) (r : (M.res Fml hE hI hW).T X)
    (E : Pool.Env 𝔸 W Fml X) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (p : Part 𝔸 W Fml) (o : Option Fml) (q : E.Q) : Set (Observation S E) :=
  {v | ∃ c : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, (M.toRes Fml hE hI hW).app c = r ∧
    Supports (↑D : Set 𝔸) c.1 ∧ v ∈ observations M sem E D (Cfg.one T t c.1 p o) q}

/-- Restrict the interpretation to representatives safe at the given part
and stop postcondition. Safety already requires support by the known names. -/
def safeResObservations (sem : Fml → Set (Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (r : (M.res Fml hE hI hW).T X) (E : Pool.Env 𝔸 W Fml X) (D : Finset 𝔸)
    (T : Tbl 𝔸 W Fml) (t : 𝔸) (p : Part 𝔸 W Fml) (o : Option Fml) (q : E.Q) :
    Set (Observation S E) :=
  {v | ∃ c : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, (M.toRes Fml hE hI hW).app c = r ∧
    M.SafeD sem (fun _ => Set.univ) Sp D c.1 p ∧ v ∈ observations M sem E D (Cfg.one T t c.1 p o) q}

/-! ## Resumptions and open pools at a fixed type -/

variable (M sem) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
  (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml)

/-- Representatives safe with the given return and stop postconditions. -/
abbrev SafeTree := {m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X // M.SafeD sem Q Sp D m.1 p}

/-- Krishnaswami's pool equivalence on the trees of a type. -/
def safePoolSetoid : Setoid (SafeTree M sem Q Sp D p) where
  r c d := EquivS M sem Sp D c.1.1 d.1.1 p
  iseqv.refl c :=
    let h := LeS.refl (c.2.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))
    ⟨h, h⟩
  iseqv.symm := fun h => h.symm
  iseqv.trans := fun h k => h.trans k

/-- The image in the original resumption monad of the trees safe at this type. -/
def SafeRes (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :=
  {r : (M.res Fml hE hI hW).T X // ∃ m : SafeTree M sem Q Sp D p,
    (M.toRes Fml hE hI hW).app m.1 = r}

variable {M sem Q Sp D p}

/-- Retain the safety witness when mapping a tree to its resumption. -/
noncomputable def toSafeRes (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (m : SafeTree M sem Q Sp D p) : SafeRes M sem Q Sp D p hE hI hW :=
  ⟨(M.toRes Fml hE hI hW).app m.1, m, rfl⟩

/-- Take the open-pool class of a safe representative. `safeResToPool_toSafeRes`
proves independence of this choice under the machine and formula laws. -/
noncomputable def safeResToPool (r : SafeRes M sem Q Sp D p hE hI hW) :
    Quotient (safePoolSetoid M sem Q Sp D p) :=
  Quotient.mk _ r.2.choose

end SSA.PoolBisim

namespace SSA.Machine
open Nom SepAlg
open scoped ProdAlg

/-! ## Typed first-segment refinement (P8)

Adapted from Neel Krishnaswami's `lean/SSA/Thread/TEq.lean`. The safety,
part and end clauses are unchanged. Only forward matching is required.
-/

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- One unfolding of typed refinement, using Krishnaswami's `RelHalf`. -/
structure TRefF (R : TEqRel 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names of the part are known -/
  part : supp p ⊆ D
  /-- the first tree is safe -/
  safe : M.SafeD sem Q Sp D c p
  /-- the second tree is safe -/
  safe' : M.SafeD sem Q Sp D c' p
  /-- the second segment matches the first along frames, with related ends -/
  seg : M.RelHalf (fun G e e' h' => EndRel sem R Q Sp G e e' (h', p.2)) D (Tree.cut c)
    (Tree.cut c') p.1

/-- The greatest typed simulation. Every observation of the left tree is
to be matched on the right, recursively after each thread action. -/
def TRef : TEqRel 𝔸 S W Fml X := fun Q Sp D c c' p =>
  ∃ R : TEqRel 𝔸 S W Fml X, R Q Sp D c c' p ∧
    ∀ Q Sp D c c' p, R Q Sp D c c' p → M.TRefF sem R Q Sp D c c' p

variable {M sem}

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TRefF.mono {R R' : TEqRel 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c c' p, R Q Sp D c c' p → R' Q Sp D c c' p)
    (h : M.TRefF sem R Q Sp D c c' p) : M.TRefF sem R' Q Sp D c c' p :=
  ⟨h.part, h.safe, h.safe', h.seg.mono subset_rfl fun _ _ _ _ he => he.mono hR⟩

theorem TRef.unfold (h : M.TRef sem Q Sp D c c' p) :
    M.TRefF sem (M.TRef sem) Q Sp D c c' p := by
  obtain ⟨R, hR, hstep⟩ := h
  exact (hstep _ _ _ _ _ _ hR).mono fun Q Sp D c c' p h => ⟨R, h, hstep⟩

theorem TRef.fold (h : M.TRefF sem (M.TRef sem) Q Sp D c c' p) : M.TRef sem Q Sp D c c' p :=
  ⟨fun Q Sp D c c' p => M.TRefF sem (M.TRef sem) Q Sp D c c' p, h,
    fun _ _ _ _ _ _ h => h.mono fun _ _ _ _ _ _ h => h.unfold⟩

/-- Coinduction. -/
theorem TRef.coind (R : TEqRel 𝔸 S W Fml X)
    (hstep : ∀ Q Sp D c c' p, R Q Sp D c c' p →
      M.TRefF sem (fun Q Sp D c c' p => R Q Sp D c c' p ∨ M.TRef sem Q Sp D c c' p) Q Sp D c c' p)
    (h : R Q Sp D c c' p) : M.TRef sem Q Sp D c c' p :=
  ⟨fun Q Sp D c c' p => R Q Sp D c c' p ∨ M.TRef sem Q Sp D c c' p, Or.inl h,
    fun Q Sp D c c' p h => h.elim (hstep Q Sp D c c' p) fun h =>
      h.unfold.mono fun _ _ _ _ _ _ h => Or.inr h⟩

/-- Typed equality supplies a simulation in the forward direction. -/
theorem TEq.tRef (h : M.TEq sem Q Sp D c c' p) : M.TRef sem Q Sp D c c' p :=
  ⟨M.TEq sem, h, fun _ _ _ _ _ _ hh =>
    ⟨hh.unfold.part, hh.unfold.safe, hh.unfold.safe', hh.unfold.seg.left⟩⟩

end SSA.Machine

namespace SSA.Pool
open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- Pointwise first-segment refinement at the types of the holes.
The argument and part are known, and a filling cannot stop its thread. -/
def Fill.TRef (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.Supports s r ∧ Fill.Supports s r' ∧
    ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
      M.TRef sem (ty.post k γ) (fun _ => ∅) D (r k γ) (r' k γ) p

/-- Krishnaswami's first method (G6) at the types of a family of holes. -/
def Fill.TEq (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.Supports s r ∧ Fill.Supports s r' ∧
    ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
      M.TEq sem (ty.post k γ) (fun _ => ∅) D (r k γ) (r' k γ) p

end SSA.Pool
