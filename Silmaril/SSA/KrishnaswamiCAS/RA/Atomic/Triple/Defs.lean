module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.Clauses.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Triple.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# Triples of the model of the stage (notes/concurrent/ra/cas.md 3.1, 3.5, 5.3)

The reading of 3.1 at the level of the model: an assertion is a set of parts at each view, and a
triple says that a tree is RA-safe (`ASafe`, `RA/Atomic/Clauses.lean`) from each part of its
precondition, for its postcondition.  No term and no typing rule: the rules of 3.2 are stated on
these (`RA/Atomic/Rules.lean`), and a program is verified in pieces with the laws here (5.3).

* `VAssn`: an assertion of the model.  `VAssn.Mono`: it grows with the view.  `vstar`: the product.
  `vpure`: a fact, with the empty part.
* `atTok q l Q`: the token `at_q(l, Q)`: the one cell `(q, Q, t₀)` at `l`, for a `t₀` that the view
  has seen.  It has no condition on the family.  `atTok_add`: the fractions add.
* `ptsTo l v`: `l ↦ v` read in RA: the one history at `l`, with `v` the value of its last entry,
  at a view that is current for it.
* `opA Fml k v`: the tree of one action.  `supports_opA`.
* `ATriple semR app s A c B`: from each part of `A` at a view, with the names of `s` and of the view
  known, the tree `c` is RA-safe for `B` at `ret`, and does not stop.
* `ATriple.safe`: it is RA-safe for any postcondition at `stop`.
* `ATriple.ret`, `conseq`, `bind`, `frame`, `dagger`, `of_forall`: the laws, from those of RA-safety
  with clauses.  The frame is an assertion that grows with the view.  The invariant of a loop is an
  assertion for each value of the loop.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## Assertions of the model -/

/-- An assertion of the model: a set of parts at each view. -/
abbrev VAssn (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Fam Fml : Type) [Nominal 𝔸 Fam]
    [Nominal 𝔸 Fml] : Type :=
  RA.View 𝔸 → Set (APart 𝔸 Fam Fml)

/-- The assertion grows with the view. -/
def VAssn.Mono (A : VAssn 𝔸 Fam Fml) : Prop := ∀ V V' : RA.View 𝔸, V ≤ V' → A V ⊆ A V'

/-- The product of two assertions. -/
def vstar (A B : VAssn 𝔸 Fam Fml) : VAssn 𝔸 Fam Fml :=
  fun V => {p | ∃ a b, Join a b p ∧ a ∈ A V ∧ b ∈ B V}

variable (𝔸 Fam Fml) in
/-- A fact, with the empty part. -/
def vpure (φ : Prop) : VAssn 𝔸 Fam Fml := fun _ => {p | φ ∧ p = emp}

theorem vstar_mono {A B : VAssn 𝔸 Fam Fml} (hA : A.Mono) (hB : B.Mono) : (vstar A B).Mono :=
  fun V V' h _ ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, hA V V' h ha, hB V V' h hb⟩

theorem vpure_mono (φ : Prop) : (vpure 𝔸 Fam Fml φ).Mono := fun _ _ _ _ h => h

theorem vstar_comm {A B : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} : vstar A B V ⊆ vstar B A V :=
  fun _ ⟨a, b, hj, ha, hb⟩ => ⟨b, a, join_comm hj, hb, ha⟩

theorem vstar_assoc {A B C : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} :
    vstar (vstar A B) C V ⊆ vstar A (vstar B C) V := by
  rintro p ⟨ab, c, hj, ⟨a, b, hj', ha, hb⟩, hc⟩
  obtain ⟨bc, h1, h2⟩ := join_assoc hj' hj
  exact ⟨a, bc, h2, ha, b, c, h1, hb, hc⟩

theorem vstar_assoc' {A B C : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} :
    vstar A (vstar B C) V ⊆ vstar (vstar A B) C V := by
  rintro p ⟨a, bc, hj, ha, b, c, hj', hb, hc⟩
  obtain ⟨ab, h1, h2⟩ := join_assoc' hj hj'
  exact ⟨ab, c, h2, ⟨a, b, h1, ha, hb⟩, hc⟩

theorem vstar_emp {A : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} (h : p ∈ A V) :
    p ∈ vstar A (vpure 𝔸 Fam Fml True) V :=
  ⟨p, emp, join_emp p, h, trivial, rfl⟩

variable (Fml) in
/-- The token `at_q(l, Q)`: the one cell `(q, Q, t₀)` at `l`, for a `t₀` that the view has seen. -/
def atTok (q : ℚ) (l : 𝔸) (Q : Fam) : VAssn 𝔸 Fam Fml :=
  fun V => {p | ∃ c : ACell Fam, c.q = q ∧ c.fam = Q ∧ c.t0 ≤ V.ts l ∧ p = acell Fml l c}

theorem atTok_mono (q : ℚ) (l : 𝔸) (Q : Fam) : (atTok Fml q l Q).Mono :=
  fun _ _ h _ ⟨c, h1, h2, h3, h4⟩ => ⟨c, h1, h2, h3.trans (h l), h4⟩

variable (Fam Fml) in
/-- `l ↦ v`, read in RA: the one history at `l`, whose last entry has the value `v`, at a view that
is current for it. -/
def ptsTo (l : 𝔸) (v : Val 𝔸) : VAssn 𝔸 Fam Fml :=
  fun V => {p | ∃ h : Hist 𝔸, h.lastVal = v ∧ h.lastVw ≤ V ∧ h.lastTs ≤ V.ts l ∧
    p = hpt Fam Fml l h}

theorem ptsTo_mono (l : 𝔸) (v : Val 𝔸) : (ptsTo Fam Fml l v).Mono :=
  fun _ _ h _ ⟨c, h1, h2, h3, h4⟩ => ⟨c, h1, h2.trans h, h3.trans (h l), h4⟩

/-! ## Triples -/

variable (Fml) in
/-- The tree of one action of the machine of the stage. -/
noncomputable abbrev opA (k : (asig 𝔸).Kind) (v : (asig 𝔸).Arg k) :
    Tree (thrSigF 𝔸 Fml (asig 𝔸)).R ((thrSigF 𝔸 Fml (asig 𝔸)).R ⟨.inl k, v⟩) :=
  Tree.op (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨.inl k, v⟩

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) {X : Type} [Nominal 𝔸 X]

/-- The postcondition at `ret` of a triple. -/
def retPost (B : X → VAssn 𝔸 Fam Fml) : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X :=
  fun _ => {y | y.2.2 ∈ B y.1 y.2.1}

/-- **A triple of the model.**  From each part of `A` at a view, with the names of `s` and of the
view known, the tree is RA-safe for `B` at `ret`.  It does not stop. -/
def ATriple (s : Finset 𝔸) (A : VAssn 𝔸 Fam Fml) (c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X)
    (B : X → VAssn 𝔸 Fam Fml) : Prop :=
  ∀ (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), s ⊆ D → supp (𝔸 := 𝔸) V ⊆ D →
    p ∈ A V → ASafe599 semR app (retPost B) (fun _ => ∅) D V c p

end Atomic

end RAV

end SSA
