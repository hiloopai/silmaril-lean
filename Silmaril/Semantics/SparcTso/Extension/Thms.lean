module

public import Silmaril.Semantics.SparcTso.Extension.Defs
public import Silmaril.Semantics.StrictOrderExtension.Thms
import Silmaril.Proofs.Semantics.SparcTso.Extension.Basic
import Silmaril.Proofs.Semantics.SparcTso.Extension.Examples

/-!
# SPARC TSO: Prop. 2.4 and Cor. 2.5

Kavanagh–Brookes, arXiv:1711.00931v4, §2.2. Every result keeps the initial state `σ`
fixed, so it holds verbatim for the paper's finite states.

* `TsoConsistent.extend`: if `b ⋠_T a` and every global write weakly below `a` is
  strictly below `b`, then `<_ab` is TSO-consistent from the same `σ`. This is the
  check the paper calls straightforward; only axiom V needs the hypothesis.
* `prop_2_4`: Prop. 2.4 with the corrected hypothesis `Prop24HypLe` (`μ_a ≤_T μ_b`, or
  no write under `a`).
* `prop_2_4_literal`: Prop. 2.4 with the paper's literal hypothesis, when the writes
  under `a` are finitely many (in particular for finite `P`, `prop_2_4_literal_of_finite`).
* `writesBelowBefore_or`: every `<_T`-incomparable pair can be oriented one way or the
  other, in any program order, finite or not.
* `cor_2_5`: Cor. 2.5. A TSO-consistent order on a finite pomset extends to a total
  TSO-consistent order from the same initial state. The program-order hypothesis
  of the paper is not needed (`exists_total_tsoConsistent`).

Corrections, with checked witnesses:

* `Prop24Infinite.literal_fails`: for an infinite program order, "`μ_a` does not exist"
  can hold because the writes under `a` have no maximum, and then `<_ab` need not be
  TSO-consistent. The finiteness hypothesis of `prop_2_4_literal` is therefore needed.
* `Prop24Strict`: "under `a`" includes `a` itself, as the paper's "relative to `≤_T`"
  says. Under the strict reading a two-event finite program order is a counterexample.
* `Prop24Gap.not_hyp`: the strict hypothesis `μ_a <_T μ_b` excludes `μ_a = μ_b`. In
  the finite program order `x:=1 → (δ ∥ δ)`, the only `<_T`-incomparable pair has
  `μ_a = μ_b` and satisfies the literal hypothesis in neither orientation, so the
  literal Prop. 2.4 cannot produce the total order that Cor. 2.5 promises. The
  non-strict `μ_a ≤_T μ_b` (`Prop24Gap.hypLe`) closes the gap.
-/

public section

namespace Silmaril.Semantics.SparcTso

open StrictOrderExtension

universe u v w

variable {Loc : Type v} {Val : Type w} {P : Pomset.{u} (Act Loc Val)}
  {T : P.E → P.E → Prop} {σ : Loc → Option Val} {a b : P.E}

/-- `<_ab` is the transitive closure of `<_T ∪ {(a, b)}`. -/
theorem extend_iff_transGen (h : TsoConsistent P T σ) {x y : P.E} :
    extend P T a b x y ↔ Relation.TransGen (fun x y => T x y ∨ (x = a ∧ y = b)) x y :=
  Proofs.Semantics.SparcTso.Extension.extend_iff_transGen h

/-- The one-step extension, under the condition the proof uses. -/
theorem TsoConsistent.extend (h : TsoConsistent P T σ) (hba : ¬ TLe P T b a)
    (hw : WritesBelowBefore P T a b) : TsoConsistent P (extend P T a b) σ :=
  Proofs.Semantics.SparcTso.Extension.tsoConsistent_extend h hba hw

theorem writesBelowBefore_of_prop24HypLe (h : TsoConsistent P T σ) (hba : ¬ TLe P T b a)
    (hyp : Prop24HypLe P T a b) : WritesBelowBefore P T a b :=
  Proofs.Semantics.SparcTso.Extension.writesBelowBefore_of_prop24HypLe h hba hyp

/-- With finitely many writes under `a`, the literal hypothesis implies the corrected one. -/
theorem prop24HypLe_of_prop24Hyp (h : TsoConsistent P T σ)
    (hfin : {w | (P.label w).IsWrite ∧ TLe P T w a}.Finite) (hyp : Prop24Hyp P T a b) :
    Prop24HypLe P T a b :=
  Proofs.Semantics.SparcTso.Extension.prop24HypLe_of_prop24Hyp h hfin hyp

/-- Every `<_T`-incomparable pair can be added in at least one orientation. -/
theorem writesBelowBefore_or (h : TsoConsistent P T σ) (hab : TIncomparable P T a b) :
    WritesBelowBefore P T a b ∨ WritesBelowBefore P T b a :=
  Proofs.Semantics.SparcTso.Extension.writesBelowBefore_or h hab

/-- Prop. 2.4, corrected: `μ_a ≤_T μ_b`, or no global write lies under `a`. -/
theorem prop_2_4 (h : TsoConsistent P T σ) (hab : TIncomparable P T a b)
    (hyp : Prop24HypLe P T a b) : TsoConsistent P (extend P T a b) σ :=
  Proofs.Semantics.SparcTso.Extension.prop_2_4 h hab hyp

/-- Prop. 2.4 as stated, when finitely many global writes lie under `a`. -/
theorem prop_2_4_literal (h : TsoConsistent P T σ) (hab : TIncomparable P T a b)
    (hfin : {w | (P.label w).IsWrite ∧ TLe P T w a}.Finite) (hyp : Prop24Hyp P T a b) :
    TsoConsistent P (extend P T a b) σ :=
  Proofs.Semantics.SparcTso.Extension.prop_2_4_literal h hab hfin hyp

/-- Prop. 2.4 as stated, for finite `P`. -/
theorem prop_2_4_literal_of_finite [Finite P.E] (h : TsoConsistent P T σ)
    (hab : TIncomparable P T a b) (hyp : Prop24Hyp P T a b) :
    TsoConsistent P (extend P T a b) σ :=
  prop_2_4_literal h hab (Set.toFinite _) hyp

/-- A TSO-consistent order on a finite pomset extends to a total TSO-consistent order
from the same initial state. -/
theorem exists_total_tsoConsistent [Finite P.E] (h : TsoConsistent P T σ) :
    ∃ T', TsoConsistent P T' σ ∧ (∀ x y, T x y → T' x y) ∧ Total T' :=
  Proofs.Semantics.SparcTso.Extension.exists_total_tsoConsistent h

/-- Cor. 2.5: for a finite program order `P` and `<_T` TSO-consistent with `P`, some
total order `⊏_T ⊇ <_T` is TSO-consistent with `P`. -/
theorem cor_2_5 (_hP : ProgramOrder P) [Finite P.E] (h : TsoConsistentSome P T) :
    ∃ T', TsoConsistentSome P T' ∧ (∀ x y, T x y → T' x y) ∧ Total T' :=
  let ⟨σ, hσ⟩ := h
  let ⟨T', hT', hsub, htot⟩ := exists_total_tsoConsistent hσ
  ⟨T', ⟨σ, hT'⟩, hsub, htot⟩

namespace Prop24Infinite

theorem programOrder : ProgramOrder pomset :=
  Proofs.Semantics.SparcTso.Extension.Prop24Infinite.programOrder

theorem tso : TsoConsistent pomset tlt Prop24Infinite.σ :=
  Proofs.Semantics.SparcTso.Extension.Prop24Infinite.tso

theorem incomparable : TIncomparable pomset tlt .a .b :=
  Proofs.Semantics.SparcTso.Extension.Prop24Infinite.incomparable

/-- The writes under `a` form the chain `w 0 < w 1 < ⋯`, so `μ_a` does not exist. -/
theorem hyp : Prop24Hyp pomset tlt .a .b :=
  Proofs.Semantics.SparcTso.Extension.Prop24Infinite.hyp

/-- Adding `a < b` puts every `w n` under the read `r`, which then has no value. -/
theorem not_tso_extend (σ' : Unit → Option ℕ) :
    ¬ TsoConsistent pomset (extend pomset tlt .a .b) σ' :=
  Proofs.Semantics.SparcTso.Extension.Prop24Infinite.not_tso_extend σ'

/-- Prop. 2.4, read literally, fails for infinite program orders. -/
theorem literal_fails :
    ¬ ∀ (P : Pomset.{0} (Act Unit ℕ)) (T : P.E → P.E → Prop) (σ : Unit → Option ℕ)
        (a b : P.E), ProgramOrder P → TsoConsistent P T σ → TIncomparable P T a b →
        Prop24Hyp P T a b → TsoConsistentSome P (SparcTso.extend P T a b) :=
  fun hall =>
    let ⟨σ', h⟩ := hall pomset tlt Prop24Infinite.σ .a .b programOrder tso incomparable hyp
    not_tso_extend σ' h

end Prop24Infinite

namespace Prop24Strict

theorem programOrder : ProgramOrder pomset :=
  Proofs.Semantics.SparcTso.Extension.Prop24Strict.programOrder

theorem tso : TsoConsistent pomset pomset.lt (fun _ => some 0) :=
  Proofs.Semantics.SparcTso.Extension.Prop24Strict.tso

theorem incomparable : TIncomparable pomset pomset.lt 0 1 :=
  Proofs.Semantics.SparcTso.Extension.Prop24Strict.incomparable

/-- No write lies strictly below the write `0` (`<_T` is empty), so the hypothesis
would hold if "under `a`" meant "strictly below `a`". -/
theorem no_write_strictly_below : ∀ w, ¬ pomset.lt w 0 := fun _ h => h

/-- With the paper's `≤_T` reading, the hypothesis fails: `μ_0 = 0` and `μ_1` is absent. -/
theorem not_hyp : ¬ Prop24Hyp pomset pomset.lt 0 1 :=
  Proofs.Semantics.SparcTso.Extension.Prop24Strict.not_hyp

/-- Adding `0 < 1` puts the write `x := 1` under the read `x = 0`. -/
theorem not_tso_extend (σ' : Unit → Option ℕ) :
    ¬ TsoConsistent pomset (SparcTso.extend pomset pomset.lt 0 1) σ' :=
  Proofs.Semantics.SparcTso.Extension.Prop24Strict.not_tso_extend σ'

end Prop24Strict

namespace Prop24Gap

theorem programOrder : ProgramOrder pomset :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.programOrder

theorem tso (σ : Unit → Option ℕ) : TsoConsistent pomset pomset.lt σ :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.tso σ

theorem incomparable : TIncomparable pomset pomset.lt 1 2 :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.incomparable

/-- `μ_1 = μ_2 = 0`: the maximum write under either skip is the forking write. -/
theorem isMaxWriteBelow_iff (x : Fin 3) (hx : x ≠ 0) (m : Fin 3) :
    IsMaxWriteBelow pomset pomset.lt x m ↔ m = 0 :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.isMaxWriteBelow_iff x hx m

/-- `{1, 2}` is the only incomparable pair, so a total extension must orient it. -/
theorem only_pair : ∀ x y : Fin 3, x ≠ y → ¬ pomset.lt x y → ¬ pomset.lt y x →
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.only_pair

/-- The literal hypothesis holds in neither orientation: `μ_1 = μ_2 = 0`. -/
theorem not_hyp : ¬ Prop24Hyp pomset pomset.lt 1 2 ∧ ¬ Prop24Hyp pomset pomset.lt 2 1 :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.not_hyp

/-- The corrected hypothesis holds. -/
theorem hypLe : Prop24HypLe pomset pomset.lt 1 2 :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.hypLe

theorem tso_extend (σ : Unit → Option ℕ) :
    TsoConsistent pomset (SparcTso.extend pomset pomset.lt 1 2) σ :=
  Proofs.Semantics.SparcTso.Extension.Prop24Gap.tso_extend σ

end Prop24Gap

end Silmaril.Semantics.SparcTso
