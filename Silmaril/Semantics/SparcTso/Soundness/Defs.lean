module

public import Silmaril.Semantics.SparcTso.Execution.Defs
public import Silmaril.Semantics.SparcTso.Unbuffer.Defs

/-!
# SPARC TSO: the candidate order of the soundness theorem

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1, "Soundness": the set `T(P)`, Lemmas 4.2
and 4.3 and Theorem 4.4.

The paper defines, for `P ∈ P_PO(p)`,
`T(P) = ⋃_{P' ∈ U⁻¹(P)} {Λ↾A_PO | Λ ∈ Lin(P'), ⟦P'⟧^ζ_Λ ≠ ∅}`, and identifies the
events of `U(P')` with entries of `Λ↾A_PO`: a read or `δ` with itself, and a
buffer write `b` with the global write `ω(b)` of Lemma 4.1. This module makes that
identification explicit.

* `Lin P Λ` (from `Silmaril.Semantics.SparcTso.Execution`) is `Λ ∈ Lin(P)`.
* `Gamma.pos h e` is the position of the event `e` in `Λ`.
* `Balancing.img ω` is `ω` on buffer writes and the identity elsewhere, and
  `Balancing.rep ω e` sends an event `e` of `U(P)` to the event of `P` that stands
  for it in `Λ↾A_PO`.
* `Balancing.candOrder ω rk` is the order `<_T` on `U(P)` that ranks each event by the
  rank `rk` of its representative. With `rk = Gamma.pos h` it is the order of the
  list `Λ↾A_PO` under the paper's identification.

The soundness proof uses three properties of `P_TSO` pomsets beyond Lemma 4.1. The
paper uses them in its proofs of axioms F, J and Vb, and attributes them to the fork
and join clauses ("by the definition of TSO pomsets for parallel compositions").
`Balancing.Flushed` states them for a given `ω`:

* `ForkFlushed`: a buffer write below two incomparable events is flushed below both.
* `JoinFlushed`: a buffer write incomparable to `a` but below some `c > a` is
  flushed below `c`.
* `ReadComparable`: a buffer write below a read is flushed before or after that
  read in `<_P`, never concurrently with it.

The footprint facts behind axiom V are stated as `Task.lemma42`, `Task.lemma43` and
`Task.readInitial`, and the existence of a flushed `ω` for finite `P_TSO` pomsets as
`Task.ptsoFlushed`. All four are proved (`Task.readInitial_holds`,
`Task.ptsoFlushed_holds`, `Task.lemma42_holds`, `Task.lemma43_holds`), and Theorem 4.4
(`soundness`, `soundness_ppo`) holds without hypotheses. See `Silmaril.Semantics.SparcTso.Soundness.Thms` and the tracker
`docs/projects/systems/sparc-tso-soundness.md`.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe u u' v w

open Pomset BState Footstep

variable {Loc : Type v} {Val : Type w}

/-- The position of the event `e` in an environment `Λ ∈ Γ(P)`. -/
noncomputable def Gamma.pos {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    (h : Gamma P Λ) (e : P.E) : ℕ :=
  (h.1 e).exists.choose.val

/-- An order on the events of `P` transported along an isomorphism `e : P ≅ Q`. -/
def isoOrder {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)} (e : Iso P Q)
    (T : P.E → P.E → Prop) (a b : Q.E) : Prop :=
  T (e.toEquiv.symm a) (e.toEquiv.symm b)

namespace Balancing

variable {P : TPomset Loc Val} (ω : Balancing P)

open Classical in
/-- `ω(b)` for a buffer write `b`; the identity on every other event. -/
noncomputable def img (e : P.E) : P.E :=
  if h : (P.label e).IsBufWrite then (ω.toIso.toEquiv ⟨e, h⟩).1 else e

/-- The event of `P` that stands for an event of `U(P)` in `Λ↾A_PO`: a read or `δ`
stands for itself, a buffer write `b` for its global write `ω(b)`. -/
noncomputable def rep (e : (unbuffer P).E) : P.E := ω.img e.1

/-- The candidate order `<_T` on `U(P)`: compare the ranks of representatives. -/
def candOrder (rk : P.E → ℕ) (a b : (unbuffer P).E) : Prop := rk (ω.rep a) < rk (ω.rep b)

/-- A buffer write below two incomparable events (neither a global write) is flushed
below both. -/
def ForkFlushed : Prop :=
  ∀ b a₂ a₃ : P.E, (P.label b).IsBufWrite → ¬ (P.label a₂).IsWrite → ¬ (P.label a₃).IsWrite →
    P.lt b a₂ → P.lt b a₃ → P.Incomparable a₂ a₃ → P.lt (ω.img b) a₂ ∧ P.lt (ω.img b) a₃

/-- A buffer write `b` with `b ∥ a` and `b, a < c` (neither `a` nor `c` a global
write) is flushed below `c`. -/
def JoinFlushed : Prop :=
  ∀ b a c : P.E, (P.label b).IsBufWrite → ¬ (P.label a).IsWrite → ¬ (P.label c).IsWrite →
    P.lt b c → P.lt a c → P.Incomparable b a → P.lt (ω.img b) c

/-- The flush of a buffer write below a read is comparable with that read. -/
def ReadComparable : Prop :=
  ∀ b r : P.E, (P.label b).IsBufWrite → (P.label r).IsRead → P.lt b r →
    P.lt (ω.img b) r ∨ P.lt r (ω.img b)

/-- The three flushing properties of `P_TSO` pomsets used by the soundness proof. -/
structure Flushed : Prop where
  fork : ω.ForkFlushed
  join : ω.JoinFlushed
  readComparable : ω.ReadComparable

end Balancing

/-! ## Open obligations

Each is a `Prop`; theorems that need one take it as a hypothesis. -/

namespace Task

variable (Loc Val) [DecidableEq Loc]

/-- Lemma 4.2, restricted to buffer writes to `x`. Let `(σ,τ) ∈ ⟦P⟧^ζ_Λ` and let
`r = (x=v)` be a read such that every buffer write `b <_P r` to `x` has
`ω(b) <_P r`. If the entry at position `i` of `Λ` is a global write `x := v'`
before `r`, and it is the last write to `x` before `r`, then `v' = v`.

The paper's hypothesis asks `ω(b) <_P r` for buffer writes to *every* location;
its proof uses only the characteristic of `x`, and its application to axiom Va
only establishes the hypothesis for writes to `x`. Its remaining hypothesis, that
the global writes to `x` in `⌊r⌋_P` lie in `⌊w⌋_Λ`, follows from maximality because
`Λ` extends `<_P`, and is omitted. -/
def lemma42 : Prop :=
  ∀ (P : TPomset Loc Val) (ω : Balancing P) (Λ : List (Slot P)) (hΛ : Gamma P Λ)
    (s : Footstep Loc Val), FP P Λ s → Zeta s.1 → Zeta s.2 →
    ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
    (∀ b v₁, P.label b = .bufWrite x v₁ → P.lt b r → P.lt (ω.img b) r) →
    ∀ (i : Fin Λ.length) (v' : Val), i.val < hΛ.pos r → (Λ.get i).label = .write x v' →
    (∀ j : Fin Λ.length, j.val < hΛ.pos r → (Λ.get j).label.IsWriteTo x → j ≤ i) →
    v' = v

/-- Lemma 4.3, for a `ω` that flushes before joins. Let `(σ,τ) ∈ ⟦P⟧^ζ_Λ`, let
`r = (x=v)` be a read, and let `b = (x̄ := v')` be a `<_P`-maximal buffer write to `x`
below `r`. If `r <_P ω(b)`, then `v = v'`.

The hypothesis `ω.JoinFlushed` is added to the printed statement. It makes `b` the
greatest buffer write to `x` below `r`, which the paper's proof takes for granted
("the maximal such `b'`"). Every `ω` of a finite `P_TSO` pomset satisfies it
(`Lemma41.flush_lt_join`), so Theorem 4.4 is unaffected. Whether the printed
statement holds without it for arbitrary pomsets is not settled here. -/
def lemma43 : Prop :=
  ∀ (P : TPomset Loc Val) (ω : Balancing P) (Λ : List (Slot P)) (_ : Gamma P Λ)
    (s : Footstep Loc Val), FP P Λ s → Zeta s.1 → Zeta s.2 → ω.JoinFlushed →
    ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
    ∀ (b : P.E) (v' : Val), P.label b = .bufWrite x v' → P.lt b r →
    (∀ b' v₁, P.label b' = .bufWrite x v₁ → P.lt b' r → ¬ P.lt b b') →
    P.lt r (ω.img b) → v' = v

/-- The step of Theorem 4.4 for axiom Vc. Let `(σ,τ) ∈ ⟦P⟧^ζ_Λ` and let `r = (x=v)` be
a read with no write to `x` before it in `Λ` and no buffer write to `x` below it in
`P`. Then `σ(x) = v`. The paper cites Prop. 3.15 here; its item (1) is stated for
minimal reads and for `Λ` without buffer writes to `x̄` before `r`, which other
threads may violate, so the step is stated on its own. -/
def readInitial : Prop :=
  ∀ (P : TPomset Loc Val) (Λ : List (Slot P)) (hΛ : Gamma P Λ)
    (s : Footstep Loc Val), FP P Λ s → Zeta s.1 → Zeta s.2 →
    ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
    (∀ j : Fin Λ.length, j.val < hΛ.pos r → ¬ (Λ.get j).label.IsWriteTo x) →
    (∀ b v₁, P.label b = .bufWrite x v₁ → ¬ P.lt b r) →
    s.1 (.glob x) = some v

/-- Every finite `P ∈ P_TSO(p)` has a flushed `ω` (proved: `Task.ptsoFlushed_holds`). -/
def ptsoFlushed : Prop :=
  ∀ (p : Cmd Loc Val) (P : TPomset Loc Val), P ∈ p.ptso → Finite P.E →
    ∃ ω : Balancing P, ω.Flushed

end Task

end Silmaril.Semantics.SparcTso
