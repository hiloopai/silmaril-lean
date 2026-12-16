module

public import Silmaril.SSA.Krishnaswami.Seg.Res.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/-!
# Open-pool observations of Neel Krishnaswami’s resumptions

New results for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
See `docs/projects/ssa-pool-bisim.md` for hypotheses, attribution and source correspondences.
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
