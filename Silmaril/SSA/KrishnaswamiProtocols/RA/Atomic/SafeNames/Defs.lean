module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.SafeNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/SafeNames.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# RA-safety with clauses, and names (notes/concurrent/ra/cas.md 5.2)

The laws of names of `RA/SafeNames.lean`, for RA-safety with a family of clauses
(`RA/Atomic/Safe.lean`).  A clause has three properties more, stated here as predicates of a clause
and not as fields:

* `XCl.Equiv`: the clause is equivariant.
* `XCl.Names`: at its exits the names of the part are known, if the names of the argument, of the
  view and of the part are known at the entry.
* `XCl.Forget`: names that are not names of the argument, the view or the part can be forgotten.
  At the exits the names known then include the names known now, and have the names of the result,
  of the view and of the part; and what follows holds with some names more.  What follows is asked
  to be equivariant for the permutations that fix the names known.
* `XFam.Equiv`, `XFam.Names`, `XFam.Forget`: of each clause of a family.

The step-1 clauses of a node go along the three lemmas on one unfolding of `RA/SafeNames.lean`,
for any two relations: `RSafeDF.smul_map`, `RSafeDF.names_map`, `RSafeDF.forget_map`.  They are the
steps of the three coinductions of step 1, so each proof is there once.

* `RSafeX.cast`, `RSafeX.smul`: RA-safety with clauses is equivariant, for an equivariant family.
* `RSafeX.names`: at the end the names of the part are known, if they are at the start.
* `RSafeX.forget_names`: forgetting names.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-! ## Three properties of a clause -/

/-- The clause is equivariant. -/
def XCl.Equiv {k : S.Kind} (C : XCl 𝔸 S Mem Fml k) : Prop :=
  ∀ (π : FinPerm 𝔸) {v : S.Arg k} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}
    {K : XCont 𝔸 Mem Fml (S.Ret k)}, C.holds v D V p K →
    C.holds (π • v) (D.map π.toEmbedding) (π • V) (π • p) fun D' V' b p' =>
      K (D'.map π⁻¹.toEmbedding) (π⁻¹ • V') (π⁻¹ • b) (π⁻¹ • p')

/-- At the exits of the clause the names of the part are known, if the names of the argument, of
the view and of the part are known at the entry. -/
def XCl.Names {k : S.Kind} (C : XCl 𝔸 S Mem Fml k) : Prop :=
  ∀ {v : S.Arg k} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}
    {K : XCont 𝔸 Mem Fml (S.Ret k)}, supp (𝔸 := 𝔸) v ⊆ D → supp (𝔸 := 𝔸) V ⊆ D → supp p ⊆ D →
    C.holds v D V p K → C.holds v D V p fun D' V' b p' => supp p' ⊆ D' ∧ K D' V' b p'

/-- Names that are not names of the argument, of the view or of the part can be forgotten.  At the
exits the names known include those known at the entry, and have the names of the result, of the
view and of the part; what follows holds with some names more.  What follows is equivariant for the
permutations that fix the names known. -/
def XCl.Forget {k : S.Kind} (C : XCl 𝔸 S Mem Fml k) : Prop :=
  ∀ {v : S.Arg k} {D s : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}
    {K : XCont 𝔸 Mem Fml (S.Ret k)}, supp (𝔸 := 𝔸) v ⊆ D → supp (𝔸 := 𝔸) V ⊆ D → supp p ⊆ D →
    (∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ D₁ V₁ b p₁, K D₁ V₁ b p₁ →
      K (D₁.map π.toEmbedding) (π • V₁) (π • b) (π • p₁)) →
    C.holds v (D ∪ s) V p K →
    C.holds v D V p fun D' V' b p' => D ⊆ D' ∧ supp (𝔸 := 𝔸) b ⊆ D' ∧ supp (𝔸 := 𝔸) V' ⊆ D' ∧
      supp p' ⊆ D' ∧ ∃ s' : Finset 𝔸, K (D' ∪ s') V' b p'

/-- Each clause of the family is equivariant. -/
def XFam.Equiv (E : XFam 𝔸 S Mem Fml) : Prop := ∀ k C, E k = some C → C.Equiv

/-- Each clause of the family has the names of the part at its exits. -/
def XFam.Names (E : XFam 𝔸 S Mem Fml) : Prop := ∀ k C, E k = some C → C.Names

/-- Each clause of the family can forget names. -/
def XFam.Forget (E : XFam 𝔸 S Mem Fml) : Prop := ∀ k C, E k = some C → C.Forget

end RAV

end SSA
