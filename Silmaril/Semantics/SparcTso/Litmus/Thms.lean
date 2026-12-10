module

public import Silmaril.Semantics.SparcTso.Litmus.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Defs
import Silmaril.Proofs.Semantics.SparcTso.Litmus.Tests
import Silmaril.Proofs.Semantics.SparcTso.Litmus.Order
import Silmaril.Proofs.Semantics.SparcTso.Litmus.Examples
import Silmaril.Proofs.Semantics.SparcTso.Litmus.Peterson
import Silmaril.Proofs.Semantics.SparcTso.Litmus.Iriw
import Silmaril.Proofs.Semantics.SparcTso.Litmus.DekkerProgram

/-!
# SPARC TSO: litmus groundwork for §3.4

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, the IRIW, Dekker and Peterson
discussions. Results that do not depend on decomposing `⟦P⟧_Λ`:

* `BExp.rel_pt_flush`: a relational test `e₁ ⊙ e₂` follows the fork/join clause,
  so its TSO pomsets from a buffer `L` flush all of `L` before evaluating
  `e₁ ∥ e₂`, and end with an empty buffer. Every test of a variable in the
  language is relational, so a conditional `if y = 0 then …` acts as a fence for
  its thread. The second and fourth Dekker families displayed in §3.3, in which
  `y = 0` is read before `x := 1` is flushed, are therefore not produced by the
  printed clauses for the Dekker program (see `docs/projects/systems/sparc-tso-executions.md`).
* `peterson_chain`: the Peterson order contradiction, for one thread and any
  environment whose foreign writes precede its global write.
* `read_env`, `iriw_reader`: what a first read sees after environment writes, and
  the IRIW reader contradiction once `x := 1` precedes it.
* `peterson_not_executable`, `iriw_not_executable`: the §3.4 claims. The Peterson
  pomset `x̄:=1 → x:=1 → x=2 ∥ x̄:=2 → x:=2 → x=1` and the IRIW pomset
  `x̄:=1 → x:=1 ∥ ȳ:=1 → y:=1 ∥ x=1 → y=0 ∥ y=1 → x=0` have no TSO execution, from any
  initial state. The proofs follow the paper: Prop. 3.8 splits off the relevant
  threads, Cor. 3.7 turns each into a chain, and the per-thread contradictions
  above finish.
* `FP.read_sees_env`: a read of a location that `P` never writes or buffer-writes
  sees the environment (the last global write before it in `Λ`, or the initial
  value), and `storeBuffering_not_executable`, the cycle `P₁ ∥ P₂` in which each
  component writes before reading the other's location.
* `dekker_program_no_violation`: under the printed clauses (relational tests flush
  the buffer), no execution of the paper's Dekker program from a state with
  `z = w = 0` ends with `z = 1` and `w = 1`. The paper's claim that Dekker fails
  under TSO is therefore false for its program under its own printed clauses.
* `petersonOk_exec`: a Peterson-shaped pomset executes from the intended initial
  state `[x:0, x̄:v₀]`, so the intended state is not vacuous.

Proofs are in `Silmaril.Proofs.Semantics.SparcTso.Litmus`.
-/

public section

namespace Silmaril.Semantics.SparcTso

open Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- Relational tests flush the whole buffer first (the fork/join clause). -/
theorem BExp.rel_pt_flush {r : Val → Val → Bool} {e₁ e₂ : VExp Loc Val} {L L' : Buf Loc Val}
    {P : TPomset Loc Val} {t : Bool} (h : (P, t, L') ∈ (BExp.rel r e₁ e₂).pt L) :
    L' = [] ∧ ∃ L₁ L₂ P₁ P₂ v₁ v₂, L = L₁ ++ L₂ ∧ (P₁, v₁, []) ∈ e₁.pt [] ∧
      (P₂, v₂, []) ∈ e₂.pt [] ∧ t = r v₁ v₂ ∧
      P = seq (seq (Buf.pomset L₁) (seq (Buf.pomset L₂) (par P₁ P₂))) (Buf.pomset []) :=
  Proofs.Semantics.SparcTso.Litmus.rel_pt_flush h

/-- Peterson's contradiction for one thread: `x̄:=a → x:=a → x=b` (`a ≠ b`), with all
foreign writes before `x:=a`, has no footstep whose requirement has empty buffers. -/
theorem peterson_chain (x : Loc) {a b : Val} (hab : a ≠ b) (E₀ E₁ E₃ : List (Loc × Val))
    {s : Footstep Loc Val}
    (hs : s ∈ seqFp (envFp E₀)
      (chainFp [(.bufWrite x a, E₁), (.write x a, []), (.read x b, E₃)]))
    (hz : Zeta s.1) : False :=
  Proofs.Semantics.SparcTso.Litmus.peterson_chain x hab E₀ E₁ E₃ hs hz

/-- A first read `x=c` after environment writes `E`, from an empty-buffer requirement,
sees the last write to `x` in `E`, or requires `x : c` initially if `E` does not
write `x`. -/
theorem read_env {x : Loc} {c : Val} {E : List (Loc × Val)} {S : Set (Footstep Loc Val)}
    {s : Footstep Loc Val} (hs : s ∈ seqFp (envFp E) (seqFp (Act.read x c).footprint S))
    (hz : Zeta s.1) :
    lastWrite E x = some c ∨ (lastWrite E x = none ∧ s.1 (.glob x) = some c) :=
  Proofs.Semantics.SparcTso.Litmus.read_env hs hz

/-- The IRIW reader `y=b → x=c` has no empty-buffer footstep once `x := a` (`a ≠ c`)
is the last write to `x` before it and nothing between the reads writes `x`. -/
theorem iriw_reader {x y : Loc} (hxy : x ≠ y) {a b c : Val} (hac : a ≠ c)
    (E₀ E₁ E₂ : List (Loc × Val)) (hx : lastWrite E₀ x = some a)
    (hx₁ : x ∉ E₁.map Prod.fst) {s : Footstep Loc Val}
    (hs : s ∈ seqFp (envFp E₀) (chainFp [(.read y b, E₁), (.read x c, E₂)]))
    (hz : Zeta s.1) : False :=
  Proofs.Semantics.SparcTso.Litmus.iriw_reader hxy hac E₀ E₁ E₂ hx hx₁ hs hz

/-- The second read `x=c` of a reader `y=b → x=c` (`x ≠ y`) sees the last write to `x`
before it, or requires `x : c` initially. -/
theorem second_read {x y : Loc} (hxy : x ≠ y) {b c : Val} (E₀ E₁ E₂ : List (Loc × Val))
    {s : Footstep Loc Val}
    (hs : s ∈ seqFp (envFp E₀) (chainFp [(.read y b, E₁), (.read x c, E₂)]))
    (hz : Zeta s.1) :
    lastWrite (E₀ ++ E₁) x = some c ∨
      (lastWrite (E₀ ++ E₁) x = none ∧ s.1 (.glob x) = some c) :=
  Proofs.Semantics.SparcTso.Litmus.second_read hxy E₀ E₁ E₂ hs hz

/-- Reads of a location that `P` never writes or buffer-writes see the environment:
the last global write to `y` before the read in `Λ`, or none and then the
requirement holds `y : v`. -/
theorem FP.read_sees_env {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FP P Λ s) {y : Loc}
    (hP : ∀ e v, P.label e ≠ .write y v ∧ P.label e ≠ .bufWrite y v)
    (hz : ∀ c, s.1 (.buf y) = some c → c = .zero) {r : P.E} {v : Val}
    (hr : P.label r = .read y v) {A B : List (Slot P)} (hΛ : Λ = A ++ .inl r :: B) :
    lastWrite (globalWrites A) y = some v ∨
      (lastWrite (globalWrites A) y = none ∧ s.1 (.glob y) = some v) :=
  Proofs.Semantics.SparcTso.Litmus.read_sees_env h hP hz hr hΛ

/-- The store-buffering cycle: if `P₁` globally writes `x` before reading `y`, `P₂`
globally writes `y` before reading `x`, neither touches the other's written
location, and no write supplies the value read, then `P₁ ∥ P₂` has no execution. -/
theorem storeBuffering_not_executable {P₁ P₂ : Pomset.{u} (Act Loc Val)} [Nonempty P₁.E]
    [Nonempty P₂.E] {x y : Loc} {rvy rvx : Val} {wx ry : P₁.E} {wy rx : P₂.E}
    (hwx : ∃ v, P₁.label wx = .write x v) (hry : P₁.label ry = .read y rvy)
    (hwy : ∃ v, P₂.label wy = .write y v) (hrx : P₂.label rx = .read x rvx)
    (o₁ : P₁.lt wx ry) (o₂ : P₂.lt wy rx)
    (n₁ : ∀ e v, P₁.label e ≠ .write y v ∧ P₁.label e ≠ .bufWrite y v)
    (n₂ : ∀ e v, P₂.label e ≠ .write x v ∧ P₂.label e ≠ .bufWrite x v)
    (v₁ : ∀ e v, P₁.label e = .write x v → v ≠ rvx)
    (v₂ : ∀ e v, P₂.label e = .write y v → v ≠ rvy) :
    Exec (Pomset.par P₁ P₂) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h =>
    Proofs.Semantics.SparcTso.Litmus.par_cycle hwx hry hwy hrx o₁ o₂ n₁ n₂ v₁ v₂ h

namespace ExecutionExamples

/-- §1/§3.4, Dekker, under the printed clauses: from any state with `z = w = 0`, no
execution of `(x := 1; if y = 0 then z := 1 else skip) ∥ (y := 1; if x = 0 then w := 1
else skip)` ends with `z = 1` and `w = 1`. The paper claims the opposite; its failing
pomsets read before flushing, which the printed test clause does not allow. -/
theorem dekker_program_no_violation {σ σ' : BState L4 ℕ} (hz : σ (.glob .z) = some 0)
    (hw : σ (.glob .w) = some 0) (h : (σ, σ') ∈ dekker.exec) :
    ¬ (σ' (.glob .z) = some 1 ∧ σ' (.glob .w) = some 1) :=
  Proofs.Semantics.SparcTso.Litmus.DekkerProgram.no_violation hz hw h

/-- §3.4, Peterson: the pomset `x̄:=1 → x:=1 → x=2 ∥ x̄:=2 → x:=2 → x=1` is not TSO
executable (from any initial state). -/
theorem peterson_not_executable : ¬ Executable peterson₂ :=
  Proofs.Semantics.SparcTso.Litmus.Peterson.not_executable

/-- §3.4, IRIW: the pomset `x̄:=1 → x:=1 ∥ ȳ:=1 → y:=1 ∥ x=1 → y=0 ∥ y=1 → x=0` is not
TSO executable (from any initial state): all threads see the writes in one order. -/
theorem iriw_not_executable : ¬ Executable iriw :=
  Proofs.Semantics.SparcTso.Litmus.Iriw.not_executable

/-- The Peterson-shaped `petersonOk` executes from `[x:0, x̄:v₀]` to `[x:2, x̄:v₀]`. -/
theorem petersonOk_exec : (xAt 0, xAt 2) ∈ Exec petersonOk :=
  Proofs.Semantics.SparcTso.Litmus.petersonOk_exec

end ExecutionExamples

end Silmaril.Semantics.SparcTso
