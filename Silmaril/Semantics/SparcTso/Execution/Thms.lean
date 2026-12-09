module

public import Silmaril.Semantics.SparcTso.Execution.Defs
import Silmaril.Proofs.Semantics.SparcTso.Execution.Basic
import Silmaril.Proofs.Semantics.SparcTso.Execution.Examples
import Silmaril.Proofs.Semantics.SparcTso.Execution.Chain
import Silmaril.Proofs.Semantics.SparcTso.Execution.Compose

/-!
# SPARC TSO: laws and examples of executions

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, "Executions".

* Only finite pomsets have linearisations, hence executions
  (`Lin.finite`, `Exec.finite_events`).
* `Exec(P)` is invariant under isomorphism (`Exec.iso`), by `FP.iso_iff` and
  `Gamma.iso_iff`.
* Executions run between finite states (`Exec.finite`), and an initial state with
  empty buffers gives a final state with empty buffers (`Exec.zeta`).
* Disambiguation of the paper's initial states: every footstep of `⟦P⟧_Λ`
  requires the buffer location `x̄` of every location `x` an event of `P` touches
  (`FP.buf_isSome`), so an execution of `P` starts from a state with `σ(x̄) = v₀`
  there (`Exec.buf_eq_zero`). An initial state such as the paper's
  `⟨x:0, l:0, r:0⟩`, which lists no buffer locations, must therefore be read as
  `⟨x:0, x̄:v₀, l:0, l̄:v₀, r:0, r̄:v₀⟩`; taken literally it has no executions of any
  pomset touching `x`.
* `lin_of_pairwise`: a duplicate-free list of the events of `P` that never lists
  an event before one of its `<_P`-predecessors is in `Lin(P)`.
* The Dekker example of §3.4: the second Dekker TSO pomset of §3.3 executes from
  the all-zero state with empty buffers to the state where `z` and `w` (indeed
  every location) are `1`, violating mutual exclusion (`dekker_exec`).

Proofs are in `Silmaril.Proofs.Semantics.SparcTso.Execution`.
-/

public section

namespace Silmaril.Semantics.SparcTso

open Pomset BState Footstep

universe u u' v w

variable {Loc : Type v} {Val : Type w}

theorem Lin.gamma {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Lin P Λ) :
    Gamma P Λ := h.1

theorem Lin.finite {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Lin P Λ) :
    Finite P.E :=
  Proofs.Semantics.SparcTso.Execution.lin_finite h

/-- A list of all events of `P`, without duplicates, that never lists an event
before one of its `<_P`-predecessors, is a linearisation. -/
theorem lin_of_pairwise {P : Pomset.{u} (Act Loc Val)} (es : List P.E) (hnd : es.Nodup)
    (hall : ∀ e, e ∈ es) (hpw : es.Pairwise fun a b => ¬ P.lt b a) :
    Lin P (es.map .inl) :=
  Proofs.Semantics.SparcTso.Execution.lin_of_pairwise es hnd hall hpw

/-- `Λ ∈ Lin(P)` for a list of events: duplicate-free, covering, and never listing
an event before one of its `<_P`-predecessors. -/
theorem Lin.iff_pairwise {P : Pomset.{u} (Act Loc Val)} (es : List P.E) :
    Lin P (es.map .inl) ↔ es.Nodup ∧ (∀ e, e ∈ es) ∧ es.Pairwise fun a b => ¬ P.lt b a :=
  Proofs.Semantics.SparcTso.Execution.lin_iff_pairwise es

/-- Concatenating linearisations of `P` and `Q` linearises `P · Q`. -/
theorem Lin.concat {P Q : Pomset.{u} (Act Loc Val)} {es₁ : List P.E} {es₂ : List Q.E}
    (h₁ : Lin P (es₁.map .inl)) (h₂ : Lin Q (es₂.map .inl)) :
    Lin (Pomset.concat P Q)
      ((show List (Pomset.concat P Q).E from es₁.map Sum.inl ++ es₂.map Sum.inr).map .inl) :=
  Proofs.Semantics.SparcTso.Execution.lin_concat h₁ h₂

variable [DecidableEq Loc]

/-- The `Seq` rule at the concrete concatenation `P · Q`. -/
theorem FP.concat {P Q : Pomset.{u} (Act Loc Val)} {Λ₁ : List (Slot P)} {Λ₂ : List (Slot Q)}
    {s₁ s₂ : Footstep Loc Val} (h₁ : FP P Λ₁ s₁) (h₂ : FP Q Λ₂ s₂) (ok : SeqOk s₁ s₂) :
    FP (Pomset.concat P Q) (Λ₁.map (Sum.map Sum.inl id) ++ Λ₂.map (Sum.map Sum.inr id))
      (s₁.seq s₂) :=
  Proofs.Semantics.SparcTso.Execution.fp_concat h₁ h₂ ok

/-- Executions compose along concatenation: `Exec(P) ; Exec(Q) ⊆ Exec(P · Q)`. -/
theorem Exec.concat {P Q : Pomset.{u} (Act Loc Val)} {σ σ₁ σ₂ : BState Loc Val}
    (h₁ : (σ, σ₁) ∈ Exec P) (h₂ : (σ₁, σ₂) ∈ Exec Q) : (σ, σ₂) ∈ Exec (Pomset.concat P Q) :=
  Proofs.Semantics.SparcTso.Execution.exec_concat h₁ h₂

/-- Executions compose along `;`: `Exec(P) ; Exec(Q) ⊆ Exec(P;Q)` (the left operand of an
execution is finite, so `P;Q` is the concatenation). This is the composition step of
§3.6's proposition, item 4. -/
theorem Exec.seq {P Q : Pomset.{u} (Act Loc Val)} {σ σ₁ σ₂ : BState Loc Val}
    (h₁ : (σ, σ₁) ∈ Exec P) (h₂ : (σ₁, σ₂) ∈ Exec Q) : (σ, σ₂) ∈ Exec (Pomset.seq P Q) :=
  Proofs.Semantics.SparcTso.Execution.exec_seq h₁ h₂

/-- A narrow constructor of executions of chains: if `P` is the chain listed by `segs`
(no foreign writes) and `s ∈ ⟦λ₁⟧ ◁ ⋯ ◁ ⟦λₙ⟧` has empty buffers, then every finite
`σ ⊇ s.1` gives `(σ, [σ|s.2]) ∈ Exec(P)`. -/
theorem Exec.of_chain {P : Pomset.{u} (Act Loc Val)} (segs : List (P.E × List (Loc × Val)))
    (hne : segs ≠ []) (hpw : (segs.map Prod.fst).Pairwise P.lt)
    (hall : ∀ e, e ∈ segs.map Prod.fst) (hE : ∀ p ∈ segs, p.2 = [])
    {s : Footstep Loc Val} (hs : s ∈ chainFp (segs.map fun p => (P.label p.1, p.2)))
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) {σ : BState Loc Val} (hσ : σ.Finite)
    (hsub : BState.Sub s.1 σ) : (σ, upd σ s.2) ∈ Exec P :=
  Proofs.Semantics.SparcTso.Execution.exec_of_chain segs hne hpw hall hE hs z₁ z₂ hσ hsub

/-- The `⊇` half of Cor. 3.7 for chains: if `P` is the chain `e₁ < ⋯ < eₙ` (listed by
`segs`, every event once) and `Λ = E₀;{e₁};E₁;⋯;{eₙ};Eₙ`, then
`⟦E₀⟧* ◁ ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧* ⊆ ⟦P⟧_Λ`. Built from `FP.seq` and `FP.act`.
To be superseded by the footprint development's Cor. 3.7 (both inclusions). -/
theorem FP.of_chain {P : Pomset.{u} (Act Loc Val)} (segs : List (P.E × List (Loc × Val)))
    (hne : segs ≠ []) (hpw : (segs.map Prod.fst).Pairwise P.lt)
    (hall : ∀ e, e ∈ segs.map Prod.fst) (E₀ : List (Loc × Val)) (s : Footstep Loc Val)
    (hs : s ∈ seqFp (envFp E₀) (chainFp (segs.map fun p => (P.label p.1, p.2)))) :
    FP P (chainEnv E₀ segs) s :=
  Proofs.Semantics.SparcTso.Execution.chain_mem segs hne hpw hall E₀ s hs

/-- Every location touched by an event of `P` has its buffer location in the
requirement `σ` of every footstep `(σ, τ) ∈ ⟦P⟧_Λ`. -/
theorem FP.buf_isSome {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FP P Λ s) (e : P.E) {x : Loc}
    (hx : (P.label e).loc = some x) : (s.1 (.buf x)).isSome :=
  Proofs.Semantics.SparcTso.Execution.fp_buf h e x hx

theorem Exec.mem_iff {P : Pomset.{u} (Act Loc Val)} {σ σ' : BState Loc Val} :
    (σ, σ') ∈ Exec P ↔ σ.Finite ∧ ∃ Λ, Lin P Λ ∧ ∃ s ∈ zeroFp P Λ,
      BState.Sub s.1 σ ∧ σ' = upd σ s.2 := Iff.rfl

theorem Exec.finite_events {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : Finite P.E :=
  Proofs.Semantics.SparcTso.Execution.exec_finite_events h

theorem Exec.finite {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : r.1.Finite ∧ r.2.Finite :=
  Proofs.Semantics.SparcTso.Execution.exec_finite h

theorem Exec.zeta {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) (hz : Zeta r.1) : Zeta r.2 :=
  Proofs.Semantics.SparcTso.Execution.exec_zeta h hz

omit [DecidableEq Loc] in
/-- `Lin` is invariant under isomorphism (transported by `Slot.map`). -/
theorem Lin.iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)} (e : Iso P Q)
    {Λ : List (Slot P)} (h : Lin P Λ) : Lin Q (Λ.map (Slot.map e)) :=
  Proofs.Semantics.SparcTso.Execution.lin_iso e h

/-- `Exec(P)` is well defined on pomsets up to isomorphism. -/
theorem Exec.iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) : Exec P = Exec Q :=
  Proofs.Semantics.SparcTso.Execution.exec_iso e

/-- The final state of an execution already contains the update: `[σ|σ'] = σ'`.
So the paper's `[σ|τ]` for the start of the next phase of a phased execution
(§3.6), with `(σ, τ) ∈ Exec(P)`, is just `τ`. -/
theorem Exec.upd_snd {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : upd r.1 r.2 = r.2 :=
  Proofs.Semantics.SparcTso.Execution.exec_upd h

/-- An execution starts with `v₀` in the buffer of every location `P` touches. -/
theorem Exec.buf_eq_zero {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) (e : P.E) {x : Loc} (hx : (P.label e).loc = some x) :
    r.1 (.buf x) = some .zero :=
  Proofs.Semantics.SparcTso.Execution.exec_buf h e hx

theorem Cmd.mem_exec_iff {p : Cmd Loc Val} {r : BState Loc Val × BState Loc Val} :
    r ∈ p.exec ↔ ∃ P ∈ p.ptso, r ∈ Exec P := Iff.rfl

/-- For the TSO executions the finiteness part of a valid §3.6 phase is
automatic. -/
theorem Phased.validPhase_exec_iff (t : Phased.Triple Loc Val (BState Loc Val)) :
    Phased.ValidPhase Exec t ↔ (t.1, t.2.2) ∈ Exec t.2.1 :=
  Proofs.Semantics.SparcTso.Execution.validPhase_iff t

/-- In a chain of TSO execution phases, the next phase starts exactly at the
previous final state: the paper's `[σ|τ]` is `τ` (`Exec.upd_snd`). -/
theorem Phased.chain_exec_next {σ : BState Loc Val}
    {t : ℕ → Phased.Triple Loc Val (BState Loc Val)}
    (h : Phased.Chain Exec BState.upd σ t) (i : ℕ) : (t (i + 1)).1 = (t i).2.2 :=
  Proofs.Semantics.SparcTso.Execution.chain_next h i

namespace ExecutionExamples

/-- `dekkerΛ ∈ Lin(dekker₂)`. -/
theorem dekker_lin : Lin dekker₂ dekkerΛ :=
  Proofs.Semantics.SparcTso.Execution.Dekker.dekker_lin

/-- The footstep `(σ₀, σ₁) ∈ ⟦dekker₂⟧_Λ`, by `Par` and then `Seq` along each
thread, where `σ₀` maps every location to `0` and `σ₁` every location to `1`
(all buffers `v₀`). -/
theorem dekker_fp : FP dekker₂ dekkerΛ (allAt 0, allAt 1) :=
  Proofs.Semantics.SparcTso.Execution.Dekker.dekker_fp

/-- §3.4: Dekker fails under TSO. The second Dekker TSO pomset executes from the
all-zero state (empty buffers) to a state with `z = 1` and `w = 1`. -/
theorem dekker_exec : (allAt 0, allAt 1) ∈ Exec dekker₂ :=
  Proofs.Semantics.SparcTso.Execution.Dekker.dekker_exec

theorem dekker_executable : Executable dekker₂ := ⟨_, dekker_exec⟩

theorem dekker_final : allAt 1 (.glob .z) = some 1 ∧ allAt 1 (.glob .w) = some 1 :=
  ⟨rfl, rfl⟩

end ExecutionExamples

end Silmaril.Semantics.SparcTso
