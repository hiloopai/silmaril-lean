module

public import Silmaril.Semantics.SparcTso.Soundness.Defs
public import Silmaril.Semantics.SparcTso.Axioms.Defs
public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
import Silmaril.Proofs.Semantics.SparcTso.Soundness.Main
import Silmaril.Proofs.Semantics.SparcTso.Soundness.Examples

/-!
# SPARC TSO: soundness of `T` (Theorem 4.4)

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Soundness`.

Let `Λ ∈ Lin(P)` (`Lin`) and `ω` a balancing of `P` (Lemma 4.1). The candidate
order `ω.candOrder (pos)` orders the events of `U(P)` by the position in `Λ` of their
representatives: a read or `δ` itself, a buffer write `b` its flush `ω(b)`. It is
the order of the paper's list `Λ↾A_PO` under the paper's identification
(`Balancing.rep_injective`, `Balancing.exists_rep`, `Balancing.label_rep`).

Checked unconditionally, for every injective rank `rk` that is strictly monotone for
`<_P` (in particular for positions in `Λ`):

* `<_T` is a strict total order on `U(P)` (`candOrder_irrefl`, `candOrder_trans`,
  `candOrder_total`), so axiom O holds (`candOrder_axO`).
* Axioms L and S (`candOrder_axL`, `candOrder_axS`).
* Axioms F and J, given the fork and join flushing properties
  (`candOrder_axF`, `candOrder_axJ`).

Checked from the footprint facts: axiom V (`candOrder_axV`). The case analysis that
picks the Va, Vb or Vc witness is proved; the three value equations are the
hypotheses `Lemma 4.2`, `Lemma 4.3` and the Vc step for the given footstep.

The Vc step is proved for the actual footprints (`Task.readInitial_holds`, by
induction on `FP`), and the flushing properties for finite `P_TSO` pomsets
(`Task.ptsoFlushed_holds`), Lemma 4.2 (`Task.lemma42_holds`) and Lemma 4.3
(`Task.lemma43_holds`, for a `ω` that flushes before joins, which every `ω` of a finite
`P_TSO` pomset does). **Theorem 4.4** is `soundness` and `soundness_ppo`, for every
finite `P' ∈ P_TSO(p)` (the paper ranges over `U⁻¹(P)` under its standing
well-balancedness assumption; see `docs/projects/systems/sparc-tso-soundness.md`).
`TsoConsistent.iso` transports the result along `U(P) ≅ Q` for `Q ∈ P_PO(p)`.

Regression: `SoundnessExamples.flush_tsoConsistent` checks the whole chain, with no
open obligation, on `x̄:=1 → x:=1`, which has no reads.
-/

public section

namespace Silmaril.Semantics.SparcTso

open Pomset BState Footstep

universe u u' v w

variable {Loc : Type v} {Val : Type w}

/-- The position of `e` in `Λ` holds `e`. -/
theorem Gamma.get_pos {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Gamma P Λ)
    (e : P.E) : ∃ hi : h.pos e < Λ.length, Λ.get ⟨h.pos e, hi⟩ = .inl e :=
  Proofs.Semantics.SparcTso.Soundness.pos_spec h e

/-- Positions are injective. -/
theorem Gamma.pos_injective {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    (h : Gamma P Λ) : Function.Injective h.pos :=
  Proofs.Semantics.SparcTso.Soundness.pos_injective h

/-- Positions extend `<_P`. -/
theorem Gamma.pos_lt_of_lt {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    (h : Gamma P Λ) {a b : P.E} (hab : P.lt a b) : h.pos a < h.pos b :=
  Proofs.Semantics.SparcTso.Soundness.pos_lt_of_lt h hab

/-- A pomset with an environment is finite. -/
theorem Gamma.finite {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    (h : Gamma P Λ) : Finite P.E :=
  Proofs.Semantics.SparcTso.Soundness.finite_of_gamma h

/-- Def. 2.3 transports along isomorphisms. -/
theorem TsoConsistent.iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) {T : P.E → P.E → Prop} {σ : Loc → Option Val}
    (h : TsoConsistent P T σ) : TsoConsistent Q (isoOrder e T) σ :=
  Proofs.Semantics.SparcTso.Soundness.TsoConsistent.iso e h

namespace Balancing

variable {P : TPomset Loc Val} (ω : Balancing P)

/-- Distinct events of `U(P)` have distinct representatives. -/
theorem rep_injective : Function.Injective ω.rep :=
  Proofs.Semantics.SparcTso.Soundness.Img.rep_injective ω

/-- Every event of `P` with a label in `A_PO` represents an event of `U(P)`. -/
theorem exists_rep {e : P.E} (he : (P.label e).IsPo) : ∃ a, ω.rep a = e :=
  Proofs.Semantics.SparcTso.Soundness.Img.exists_rep ω he

/-- A representative carries the label of the event of `U(P)` it stands for. -/
theorem label_rep (a : (unbuffer P).E) : P.label (ω.rep a) = (unbuffer P).label a :=
  Proofs.Semantics.SparcTso.Soundness.Img.label_rep ω a

variable {rk : P.E → ℕ}

theorem candOrder_irrefl (a : (unbuffer P).E) : ¬ ω.candOrder rk a a := Nat.lt_irrefl _

theorem candOrder_trans {a b c : (unbuffer P).E} :
    ω.candOrder rk a b → ω.candOrder rk b c → ω.candOrder rk a c := Nat.lt_trans

theorem candOrder_total (hinj : Function.Injective rk) {a b : (unbuffer P).E} (hab : a ≠ b) :
    ω.candOrder rk a b ∨ ω.candOrder rk b a :=
  Proofs.Semantics.SparcTso.Soundness.candOrder_total ω hinj hab

/-- Axiom O. -/
theorem candOrder_axO (hinj : Function.Injective rk) : AxO (unbuffer P) (ω.candOrder rk) :=
  Proofs.Semantics.SparcTso.Soundness.axO ω hinj

/-- Axiom L. -/
theorem candOrder_axL (hmono : ∀ a b, P.lt a b → rk a < rk b) :
    AxL (unbuffer P) (ω.candOrder rk) :=
  Proofs.Semantics.SparcTso.Soundness.axL ω hmono

/-- Axiom S. -/
theorem candOrder_axS (hmono : ∀ a b, P.lt a b → rk a < rk b) :
    AxS (unbuffer P) (ω.candOrder rk) :=
  Proofs.Semantics.SparcTso.Soundness.axS ω hmono

/-- Axiom F, for a `ω` that flushes before forks. -/
theorem candOrder_axF (hmono : ∀ a b, P.lt a b → rk a < rk b) (hF : ω.ForkFlushed) :
    AxF (unbuffer P) (ω.candOrder rk) :=
  Proofs.Semantics.SparcTso.Soundness.axF ω hmono hF

/-- Axiom J, for a `ω` that flushes before joins. -/
theorem candOrder_axJ (hmono : ∀ a b, P.lt a b → rk a < rk b) (hJ : ω.JoinFlushed) :
    AxJ (unbuffer P) (ω.candOrder rk) :=
  Proofs.Semantics.SparcTso.Soundness.axJ ω hmono hJ

/-- Axiom V for the order of `Λ ∈ Lin(P)`, from the value equations of Lemma 4.2,
Lemma 4.3 and the Vc step for this `P`, `Λ` and initial state `σ`. -/
theorem candOrder_axV {Λ : List (Slot P)} (hΛ : Lin P Λ) (σ : Loc → Option Val)
    (hC : ω.ReadComparable)
    (h42 : ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
      (∀ b v₁, P.label b = .bufWrite x v₁ → P.lt b r → P.lt (ω.img b) r) →
      ∀ (i : Fin Λ.length) (v' : Val), i.val < hΛ.1.pos r → (Λ.get i).label = .write x v' →
      (∀ j : Fin Λ.length, j.val < hΛ.1.pos r → (Λ.get j).label.IsWriteTo x → j ≤ i) →
      v' = v)
    (h43 : ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
      ∀ (b : P.E) (v' : Val), P.label b = .bufWrite x v' → P.lt b r →
      (∀ b' v₁, P.label b' = .bufWrite x v₁ → P.lt b' r → ¬ P.lt b b') →
      P.lt r (ω.img b) → v' = v)
    (hc : ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
      (∀ j : Fin Λ.length, j.val < hΛ.1.pos r → ¬ (Λ.get j).label.IsWriteTo x) →
      (∀ b v₁, P.label b = .bufWrite x v₁ → ¬ P.lt b r) →
      σ x = some v) :
    AxV (unbuffer P) (ω.candOrder hΛ.1.pos) σ :=
  Proofs.Semantics.SparcTso.Soundness.axV ω hΛ σ hC h42 h43 hc

end Balancing

variable [DecidableEq Loc]

/-- The Vc step of Theorem 4.4 holds for the footprints `⟦P⟧_Λ` of §3.4: a read
`x=v` with no global write to `x` before it in `Λ` and no buffer write to `x` below
it reads `σ(x) = v`. -/
theorem Task.readInitial_holds : Task.readInitial Loc Val :=
  Proofs.Semantics.SparcTso.Soundness.readInitial_holds

/-- Every finite `P ∈ P_TSO(p)` has an `ω` satisfying `ForkFlushed`, `JoinFlushed` and
`ReadComparable` (in fact every `ω` does, by uniqueness), from `Lemma41.flush_lt_fork`,
`Lemma41.flush_lt_join` and `Lemma41.flush_comparable`. -/
theorem Task.ptsoFlushed_holds : Task.ptsoFlushed Loc Val :=
  Proofs.Semantics.SparcTso.Soundness.ptsoFlushed_holds

/-- Lemma 4.2 (hypothesis restricted to buffer writes to `x`) holds for the footprints
`⟦P⟧^ζ_Λ` of §3.4. By induction on `FP`, a read whose buffer count at `x` is zero
reads the last global write to `x` before it in `Λ` (`read_memory`, using Prop. 3.11
`FP.buf_count`, Prop. 3.15(3) `FP.buf_dom`/`FP.buf_sub` and Cor. 3.16); `ω` makes the
count zero. -/
theorem Task.lemma42_holds : Task.lemma42 Loc Val :=
  Proofs.Semantics.SparcTso.Soundness.lemma42_holds

/-- Lemma 4.3 (for a `ω` that flushes before joins) holds for the footprints `⟦P⟧^ζ_Λ`
of §3.4. By induction on `FP`, a read whose buffer count at `x` is positive reads the
greatest buffer write to `x` below it (`read_buffer`, using Prop. 3.11 and the value
form of Prop. 3.15(3)/(4), `FP.buf_last`). With `r <_P ω(b)` the count is positive, and
`JoinFlushed` makes a maximal `b` the greatest. -/
theorem Task.lemma43_holds : Task.lemma43 Loc Val :=
  Proofs.Semantics.SparcTso.Soundness.lemma43_holds

/-- For `Λ ∈ Lin(P)` with a `ζ`-footstep `(σ,τ) ∈ ⟦P⟧^ζ_Λ` and a flushed `ω`, the
candidate order is TSO-consistent with `U(P)` from `σ↾Loc`. -/
theorem Balancing.tsoConsistent_candOrder {P : TPomset Loc Val}
    (ω : Balancing P) (hfl : ω.Flushed) {Λ : List (Slot P)} (hΛ : Lin P Λ)
    {s : Footstep Loc Val} (hs : FP P Λ s) (z₁ : Zeta s.1) (z₂ : Zeta s.2) :
    TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => s.1 (.glob x)) :=
  Proofs.Semantics.SparcTso.Soundness.tsoConsistent_candOrder ω hfl hΛ hs z₁ z₂

/-- **Theorem 4.4** on `U(P)`: for a finite `P ∈ P_TSO(p)`, `Λ ∈ Lin(P)` and
`(σ,τ) ∈ ⟦P⟧^ζ_Λ`, the order of `Λ↾A_PO` (under the identification given by any `ω`) is
TSO-consistent with `U(P)` from `σ↾Loc`. -/
theorem soundness {p : Cmd Loc Val} {P : TPomset Loc Val} (hP : P ∈ p.ptso)
    {Λ : List (Slot P)} (hΛ : Lin P Λ) {s : Footstep Loc Val} (hs : FP P Λ s)
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) (ω : Balancing P) :
    TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => s.1 (.glob x)) :=
  Proofs.Semantics.SparcTso.Soundness.soundness hP hΛ hs z₁ z₂ ω

/-- **Theorem 4.4**: `T` is sound. The order of `Λ↾A_PO`, transported along
`U(P) ≅ Q`, is TSO-consistent with the program order `Q ∈ P_PO(p)` from `σ↾Loc`. -/
theorem soundness_ppo {p : Cmd Loc Val} {P : TPomset Loc Val} (hP : P ∈ p.ptso)
    {Λ : List (Slot P)} (hΛ : Lin P Λ) {s : Footstep Loc Val} (hs : FP P Λ s)
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) :
    ∃ Q ∈ p.ppo, ∃ e : Iso (unbuffer P) Q, ∀ ω : Balancing P,
      TsoConsistent Q (isoOrder e (ω.candOrder hΛ.1.pos)) (fun x => s.1 (.glob x)) :=
  Proofs.Semantics.SparcTso.Soundness.soundness_ppo hP hΛ hs z₁ z₂

/-- Theorem 4.4 over the TSO executions `Exec(P)` of §3.4: every execution
`(σ, [σ|τ])` of a finite `P ∈ P_TSO(p)` comes from a linearisation `Λ` whose candidate
order is TSO-consistent with `U(P)` from `σ↾Loc`, for every `ω`. -/
theorem soundness_exec {p : Cmd Loc Val} {P : TPomset Loc Val} (hP : P ∈ p.ptso)
    {r : BState Loc Val × BState Loc Val} (hr : r ∈ Exec P) :
    ∃ Λ, ∃ hΛ : Lin P Λ, ∀ ω : Balancing P,
      TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => r.1 (.glob x)) :=
  Proofs.Semantics.SparcTso.Soundness.soundness_exec hP hr

namespace SoundnessExamples

open PomsetFootprintExamples

/-- `x̄:=1 → x:=1` has a flushed `ω`, and the candidate order of `[x̄:=1, x:=1]` is
TSO-consistent with `U(P)` from the global part of the footstep of `flush_mem`. -/
theorem flush_tsoConsistent :
    ∃ ω : Balancing flushPomset, ω.Flushed ∧
      ∃ hΛ : Lin flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)],
        TsoConsistent (unbuffer flushPomset) (ω.candOrder hΛ.1.pos)
          fun x => (union (gl () 0) (bf () .zero) : BState Unit ℕ) (.glob x) :=
  ⟨_, Proofs.Semantics.SparcTso.Soundness.flushBalancing_flushed,
    Proofs.Semantics.SparcTso.Soundness.flush_lin,
    Proofs.Semantics.SparcTso.Soundness.flush_tsoConsistent⟩

end SoundnessExamples

end Silmaril.Semantics.SparcTso
