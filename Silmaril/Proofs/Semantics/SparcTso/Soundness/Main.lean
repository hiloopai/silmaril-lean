module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Value
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Iso
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.ReadInitial
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Flushed
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.ReadMemory
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.ReadBuffer
public import Silmaril.Semantics.SparcTso.Unbuffer.Thms

/-!
# Theorem 4.4 from its open obligations

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. The candidate order of a linearisation
with a `ζ`-footstep is TSO-consistent with `U(P)`, given a flushed `ω` and the
footprint facts of Lemmas 4.2, 4.3 and the Vc step.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState

universe v w

variable {Loc : Type v} {Val : Type w}

theorem tsoConsistent_of_at {P : TPomset Loc Val} (ω : Balancing P) {Λ : List (Slot P)}
    (hΛ : Lin P Λ) (σ : Loc → Option Val) (hfl : ω.Flushed) (h42 : Lemma42At ω hΛ)
    (h43 : Lemma43At ω) (hc : ReadInitialAt hΛ σ) :
    TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) σ where
  irrefl := candOrder_irrefl ω
  trans := candOrder_trans ω
  ordering := axO ω (pos_injective hΛ.1)
  value := axV ω hΛ σ hfl.readComparable h42 h43 hc
  loadOp := axL ω fun _ _ => pos_lt_of_lt hΛ.1
  storeStore := axS ω fun _ _ => pos_lt_of_lt hΛ.1
  fork := axF ω (fun _ _ => pos_lt_of_lt hΛ.1) hfl.fork
  join := axJ ω (fun _ _ => pos_lt_of_lt hΛ.1) hfl.join

variable [DecidableEq Loc]

/-- The candidate order of `Λ ∈ Lin(P)` with a `ζ`-footstep and a flushed `ω` is
TSO-consistent with `U(P)` from `σ↾Loc`. -/
theorem tsoConsistent_candOrder {P : TPomset Loc Val} (ω : Balancing P) (hfl : ω.Flushed)
    {Λ : List (Slot P)} (hΛ : Lin P Λ) {s : Footstep Loc Val} (hs : FP P Λ s)
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) :
    TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => s.1 (.glob x)) :=
  tsoConsistent_of_at ω hΛ _ hfl (lemma42_holds P ω Λ hΛ.1 s hs z₁ z₂)
    (lemma43_holds P ω Λ hΛ.1 s hs z₁ z₂ hfl.join)
    (readInitial_holds P Λ hΛ.1 s hs z₁ z₂)

/-- Theorem 4.4 on `U(P)`: for every `ω` of a finite `P ∈ P_TSO(p)`. -/
theorem soundness {p : Cmd Loc Val} {P : TPomset Loc Val} (hP : P ∈ p.ptso)
    {Λ : List (Slot P)} (hΛ : Lin P Λ) {s : Footstep Loc Val} (hs : FP P Λ s)
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) (ω : Balancing P) :
    TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => s.1 (.glob x)) :=
  have hf := finite_of_gamma hΛ.1
  tsoConsistent_candOrder ω ⟨forkFlushed_of_ptso hP hf ω, joinFlushed_of_ptso hP hf ω,
    readComparable_of_ptso hP hf ω⟩ hΛ hs z₁ z₂

/-- Theorem 4.4 for the program order: transported along `U(P) ≅ Q ∈ P_PO(p)`. -/
theorem soundness_ppo {p : Cmd Loc Val} {P : TPomset Loc Val} (hP : P ∈ p.ptso)
    {Λ : List (Slot P)} (hΛ : Lin P Λ) {s : Footstep Loc Val} (hs : FP P Λ s)
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) :
    ∃ Q ∈ p.ppo, ∃ e : Iso (unbuffer P) Q, ∀ ω : Balancing P,
      TsoConsistent Q (isoOrder e (ω.candOrder hΛ.1.pos)) (fun x => s.1 (.glob x)) := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := Cmd.unbuffer_ptso hP
  exact ⟨Q, hQ, e, fun ω => TsoConsistent.iso e (soundness hP hΛ hs z₁ z₂ ω)⟩

end Silmaril.Proofs.Semantics.SparcTso.Soundness

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState

universe u v w

variable {Loc : Type v} {Val : Type w}

/-- TSO-consistency persists when the initial state is extended. -/
theorem tsoConsistent_mono {P : Pomset.{u} (Act Loc Val)} {T : P.E → P.E → Prop}
    {σ σ' : Loc → Option Val} (h : TsoConsistent P T σ)
    (hσ : ∀ x v, σ x = some v → σ' x = some v) : TsoConsistent P T σ' where
  irrefl := h.irrefl
  trans := h.trans
  ordering := h.ordering
  value r x v hr := by
    rcases h.value r x v hr with h₁ | h₁ | ⟨h₁, h₂, h₃⟩
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr ⟨h₁, h₂, hσ x v h₃⟩)
  loadOp := h.loadOp
  storeStore := h.storeStore
  fork := h.fork
  join := h.join

variable [DecidableEq Loc]

/-- Theorem 4.4 over `Exec(P)`: every TSO execution `(σ, [σ|τ])` of a finite
`P ∈ P_TSO(p)` comes from a linearisation `Λ` whose candidate order is TSO-consistent
with `U(P)` from `σ↾Loc`, for every `ω`. -/
theorem soundness_exec {p : Cmd Loc Val} {P : TPomset Loc Val} (hP : P ∈ p.ptso)
    {r : BState Loc Val × BState Loc Val} (hr : r ∈ Exec P) :
    ∃ Λ, ∃ hΛ : Lin P Λ, ∀ ω : Balancing P,
      TsoConsistent (unbuffer P) (ω.candOrder hΛ.1.pos) (fun x => r.1 (.glob x)) := by
  obtain ⟨-, Λ, hΛ, s, ⟨hs, z₁, z₂⟩, hsub, -⟩ := hr
  exact ⟨Λ, hΛ, fun ω => tsoConsistent_mono (soundness hP hΛ hs z₁ z₂ ω)
    fun x v hx => hsub (.glob x) v hx⟩

end Silmaril.Proofs.Semantics.SparcTso.Soundness
