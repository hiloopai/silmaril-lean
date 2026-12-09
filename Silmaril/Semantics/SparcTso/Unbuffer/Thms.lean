module

public import Silmaril.Semantics.SparcTso.Unbuffer.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Thms
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Recovery
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Counterexample
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Lemma41
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Omega
import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Flushed

/-!
# SPARC TSO: recovering `P_PO` from `P_TSO` by `U`

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Unbuffer`.

* `U(P_TSO(p)) = P_PO(p)` up to isomorphism (`Cmd.unbuffer_ptso_iff`), for finite
  and infinite pomsets. The inclusion `⊆` holds for every buffer and every
  phrase (`VExp.unbuffer_pt`, `BExp.unbuffer_pt`, `Cmd.unbuffer_pt`). For `⊇`, each
  phrase flushes its whole buffer right after it runs (`Cmd.exists_ptso_unbuffer`).
* `U` deletes no infinite part: a `P_T` pomset whose `U`-image is finite is finite
  (`Cmd.finite_of_finite_unbuffer`). `U` therefore commutes with `;`, whose
  right operand is dropped exactly when the left one is infinite.
* Lemma 4.1 holds for finite pomsets (`Lemma41.wellBalanced_of_finite`). Every
  finite `P ∈ P_TSO(p)` has an `ω`: an order isomorphism from its buffer writes
  to its global writes that preserves `(location, value)` and puts each buffer write
  below its global write. The proof carries a pairing of the initial buffer and the
  buffer writes with the global writes and the final buffer through every clause.
  This includes flushes, fork/join, `;` with a finite left operand and finite loop
  unrollings. A finite pomset never comes from `I^ω`. The pairing itself is public
  (`Cmd.bufPairing_of_finite`), and `Lemma41.finite_ptso` packages what §4.2–4.3
  use. As the paper remarks, the `ω` of a finite `P` is unique
  (`Lemma41.balancing_unique`).
* As printed, Lemma 4.1 fails for infinite pomsets. `I^ω_L(b,c)` pairs every
  infinite unrolling with the empty buffer, so writes still buffered when the loop
  starts are dropped. `x := v; while true do skip` has an infinite `P_TSO` pomset
  with a buffer write `x̄ := v` and no global write, so it has no `ω`
  (`Lemma41.exists_ptso_not_wellBalanced`).
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

open Pomset

/-- `U(P_T_L(e)) ⊆ P_PO(e)` up to isomorphism, for every buffer `L`. -/
theorem VExp.unbuffer_pt (e : VExp Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    {v : Val} (h : (P, v, L') ∈ e.pt L) : ∃ Q, (Q, v) ∈ e.ppo ∧ Nonempty (Iso (unbuffer P) Q) :=
  (Proofs.Semantics.SparcTso.Unbuffer.vexp_pt_sound e h).2

/-- `U(P_T_L(b)) ⊆ P_PO(b)` up to isomorphism, for every buffer `L`. -/
theorem BExp.unbuffer_pt (b : BExp Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    {t : Bool} (h : (P, t, L') ∈ b.pt L) :
    ∃ Q, (Q, t) ∈ b.ppo ∧ Nonempty (Iso (unbuffer P) Q) :=
  (Proofs.Semantics.SparcTso.Unbuffer.bexp_pt_sound b h).2

/-- `U(P_T_L(c)) ⊆ P_PO(c)` up to isomorphism, for every buffer `L`. -/
theorem Cmd.unbuffer_pt (c : Cmd Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, L') ∈ c.pt L) : ∃ Q ∈ c.ppo, Nonempty (Iso (unbuffer P) Q) :=
  (Proofs.Semantics.SparcTso.Unbuffer.cmd_pt_sound c h).2

/-- A `P_T` pomset is finite when its underlying program order is. -/
theorem Cmd.finite_of_finite_unbuffer (c : Cmd Loc Val) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (h : (P, L') ∈ c.pt L) (hU : Finite (unbuffer P).E) : Finite P.E :=
  (Proofs.Semantics.SparcTso.Unbuffer.cmd_pt_sound c h).1 hU

/-- `U(P_TSO(p)) ⊆ P_PO(p)` up to isomorphism. -/
theorem Cmd.unbuffer_ptso {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso) :
    ∃ Q ∈ p.ppo, Nonempty (Iso (unbuffer P) Q) :=
  p.unbuffer_pt h

/-- `P_PO(p) ⊆ U(P_TSO(p))` up to isomorphism: flush every buffer write at once. -/
theorem Cmd.exists_ptso_unbuffer {p : Cmd Loc Val} {Q : TPomset Loc Val} (h : Q ∈ p.ppo) :
    ∃ P ∈ p.ptso, Nonempty (Iso (unbuffer P) Q) :=
  let ⟨P, hP, _, e⟩ := Proofs.Semantics.SparcTso.Unbuffer.cmd_complete p h
  ⟨P, hP, e⟩

/-- `P_PO(p) ⊆ U(P_TSO(p))` for finite pomsets: a finite program order comes from a
finite TSO pomset. -/
theorem Cmd.exists_finite_ptso_unbuffer {p : Cmd Loc Val} {Q : TPomset Loc Val}
    (h : Q ∈ p.ppo) (hf : Finite Q.E) :
    ∃ P ∈ p.ptso, Finite P.E ∧ Nonempty (Iso (unbuffer P) Q) :=
  Proofs.Semantics.SparcTso.Unbuffer.exists_finite_complete p h hf

/-- A `P_T` pomset is finite exactly when its underlying program order is. -/
theorem Cmd.finite_unbuffer_iff (c : Cmd Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, L') ∈ c.pt L) : Finite (unbuffer P).E ↔ Finite P.E :=
  ⟨c.finite_of_finite_unbuffer h, Proofs.Semantics.SparcTso.Unbuffer.finite_unbuffer⟩

/-- `U(P_TSO(p)) = P_PO(p)`, both sides taken up to isomorphism. -/
theorem Cmd.unbuffer_ptso_iff (p : Cmd Loc Val) (Q : TPomset Loc Val) :
    (∃ P ∈ p.ptso, Nonempty (Iso (unbuffer P) Q)) ↔ ∃ Q' ∈ p.ppo, Nonempty (Iso Q Q') :=
  Proofs.Semantics.SparcTso.Unbuffer.unbuffer_ptso_iff p Q

omit [DecidableEq Loc] in
/-- `U` respects isomorphism. -/
def unbufferIso {P Q : TPomset Loc Val} (e : Iso P Q) : Iso (unbuffer P) (unbuffer Q) :=
  Proofs.Semantics.SparcTso.Unbuffer.unbufferCongr e

/-! ### Pairings and `ω` -/

/-- Lemma 4.1 with buffers: a finite `P_T_L(e)` pomset ending with `L'` carries a pairing. -/
theorem VExp.bufPairing_of_finite (e : VExp Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    {v : Val} (h : (P, v, L') ∈ e.pt L) (hf : Finite P.E) : Nonempty (BufPairing P L L') :=
  let ⟨g, _⟩ := Proofs.Semantics.SparcTso.Unbuffer.vexp_pt_pairing e h hf
  ⟨g⟩

/-- Lemma 4.1 with buffers: a finite `P_T_L(b)` pomset ending with `L'` carries a pairing. -/
theorem BExp.bufPairing_of_finite (b : BExp Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    {t : Bool} (h : (P, t, L') ∈ b.pt L) (hf : Finite P.E) : Nonempty (BufPairing P L L') :=
  let ⟨g, _⟩ := Proofs.Semantics.SparcTso.Unbuffer.bexp_pt_pairing b h hf
  ⟨g⟩

/-- Lemma 4.1 with buffers: a finite `P_T_L(c)` pomset ending with `L'` carries a pairing. -/
theorem Cmd.bufPairing_of_finite (c : Cmd Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (h : (P, L') ∈ c.pt L) (hf : Finite P.E) : Nonempty (BufPairing P L L') :=
  let ⟨g, _⟩ := Proofs.Semantics.SparcTso.Unbuffer.cmd_pt_pairing c h hf
  ⟨g⟩

omit [DecidableEq Loc] in
/-- A pairing from and to the empty buffer is an `ω`. -/
def BufPairing.balancing {P : TPomset Loc Val} (h : BufPairing P [] []) : Balancing P :=
  Proofs.Semantics.SparcTso.Unbuffer.Pairing.balancing h

omit [DecidableEq Loc] in
/-- An `ω` is a pairing from and to the empty buffer. -/
def Balancing.toBufPairing {P : TPomset Loc Val} (ω : Balancing P) : BufPairing P [] [] :=
  Proofs.Semantics.SparcTso.Unbuffer.Balancing.toPairing ω

namespace Balancing

variable {P : TPomset Loc Val} (ω : Balancing P)

/-- `ω` as a map from buffer writes to global writes. -/
def equiv : BufPairing.Ev P Act.IsBufWrite ≃ BufPairing.Ev P Act.IsWrite := ω.toIso.toEquiv

omit [DecidableEq Loc] in
/-- `ω(x̄ := v)` is `x := v`. -/
theorem label_equiv (b : BufPairing.Ev P Act.IsBufWrite) :
    P.label (ω.equiv b).1 = (P.label b.1).unbuffer := ω.toIso.label_eq b

omit [DecidableEq Loc] in
/-- A buffer write precedes its global write. -/
theorem lt_equiv (b : BufPairing.Ev P Act.IsBufWrite) : P.lt b.1 (ω.equiv b).1 := ω.lt_apply b

omit [DecidableEq Loc] in
/-- Global writes are ordered as their buffer writes. -/
theorem lt_equiv_iff (a b : BufPairing.Ev P Act.IsBufWrite) :
    P.lt (ω.equiv a).1 (ω.equiv b).1 ↔ P.lt a.1 b.1 := ω.toIso.lt_iff a b

end Balancing

omit [DecidableEq Loc] in
/-- Well-balancedness is invariant under isomorphism. -/
theorem WellBalanced.of_iso {P Q : TPomset Loc Val} (e : Iso P Q) (h : WellBalanced P) :
    WellBalanced Q :=
  Proofs.Semantics.SparcTso.Unbuffer.wellBalanced_of_iso e h

/-- Lemma 4.1 for finite pomsets: every finite `P ∈ P_TSO(p)` is well-balanced. -/
theorem Lemma41.wellBalanced_of_finite {p : Cmd Loc Val} {P : TPomset Loc Val}
    (h : P ∈ p.ptso) (hf : Finite P.E) : WellBalanced P :=
  Proofs.Semantics.SparcTso.Unbuffer.wellBalanced_of_finite p h hf

/-- The `ω` of a finite `P ∈ P_TSO(p)` is unique (the remark after Lemma 4.1). -/
theorem Lemma41.balancing_unique {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) (ω ω' : Balancing P) : ω.equiv = ω'.equiv :=
  Proofs.Semantics.SparcTso.Unbuffer.balancing_unique p h hf ω ω'

/-! ### Flushing properties of `ω`

Used by the soundness proof (Theorem 4.4, axioms F, J and Vb). Each holds for the
pairing built by the induction on phrases (`Proofs.…Unbuffer.Flushed`, one invariant
per property), hence for every `ω` by uniqueness. -/

/-- Fork: a buffer write below two incomparable events is flushed below both. -/
theorem Lemma41.flush_lt_fork {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) (ω : Balancing P) (b : BufPairing.Ev P Act.IsBufWrite) (a₂ a₃ : P.E)
    (h₂ : P.lt b.1 a₂) (h₃ : P.lt b.1 a₃) (hinc : P.Incomparable a₂ a₃) :
    P.lt (ω.toIso.toEquiv b).1 a₂ ∧ P.lt (ω.toIso.toEquiv b).1 a₃ :=
  Proofs.Semantics.SparcTso.Unbuffer.omega_forkFlushed h hf ω b a₂ a₃ h₂ h₃ hinc

/-- Join: a buffer write incomparable with `a` is flushed below every event above both. -/
theorem Lemma41.flush_lt_join {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) (ω : Balancing P) (b : BufPairing.Ev P Act.IsBufWrite) (a c : P.E)
    (hinc : P.Incomparable b.1 a) (hbc : P.lt b.1 c) (hac : P.lt a c) :
    P.lt (ω.toIso.toEquiv b).1 c :=
  Proofs.Semantics.SparcTso.Unbuffer.omega_joinFlushed h hf ω b a c hinc hbc hac

/-- The flush of a buffer write is comparable with every event above the write. -/
theorem Lemma41.flush_comparable {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) (ω : Balancing P) (b : BufPairing.Ev P Act.IsBufWrite) (e : P.E)
    (hbe : P.lt b.1 e) :
    (ω.toIso.toEquiv b).1 = e ∨ P.lt (ω.toIso.toEquiv b).1 e ∨ P.lt e (ω.toIso.toEquiv b).1 :=
  Proofs.Semantics.SparcTso.Unbuffer.omega_comparable h hf ω b e hbe

/-- What §4's soundness and completeness proofs use about a finite `P ∈ P_TSO(p)`:
it has an `ω`, and its underlying program order is a finite `P_PO(p)` pomset. -/
theorem Lemma41.finite_ptso {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) :
    WellBalanced P ∧ ∃ Q ∈ p.ppo, Finite Q.E ∧ Nonempty (Iso (unbuffer P) Q) :=
  let ⟨Q, hQ, ⟨e⟩⟩ := p.unbuffer_ptso h
  ⟨wellBalanced_of_finite h hf, Q, hQ,
    (finite_iff_of_iso e).1 (Proofs.Semantics.SparcTso.Unbuffer.finite_unbuffer hf), ⟨e⟩⟩

/-- Lemma 4.1 as printed fails for infinite pomsets: `x := v; while true do skip`
has an infinite `P_TSO` pomset that buffers `x̄ := v`, never flushes it, and has
no `ω`. -/
theorem Lemma41.exists_ptso_not_wellBalanced (x : Loc) (v : Val) :
    ∃ P ∈ (Cmd.seq (.assign x (.val v)) (.whileDo (.lit true) .skip) : Cmd Loc Val).ptso,
      ¬ Finite P.E ∧ ¬ WellBalanced P :=
  ⟨_, Proofs.Semantics.SparcTso.Unbuffer.witness_mem x v,
    fun hf => Proofs.Semantics.SparcTso.Unbuffer.witness_not_wellBalanced x v
      (wellBalanced_of_finite (Proofs.Semantics.SparcTso.Unbuffer.witness_mem x v) hf),
    Proofs.Semantics.SparcTso.Unbuffer.witness_not_wellBalanced x v⟩

/-! ### Lemma 4.1 in the words of v4 -/

omit [DecidableEq Loc] in
/-- The bijections with the v4 properties are exactly the maps of `Balancing`s. -/
theorem isOmegaV4_iff {P : TPomset Loc Val}
    (ω : BufPairing.Ev P Act.IsBufWrite ≃ BufPairing.Ev P Act.IsWrite) :
    IsOmegaV4 P ω ↔ ∃ β : Balancing P, β.equiv = ω := by
  constructor
  · rintro ⟨hlab, hlt, hc⟩
    exact ⟨Proofs.Semantics.SparcTso.Unbuffer.balancingOfV4 ω hlab hlt hc, rfl⟩
  · rintro ⟨β, rfl⟩
    exact ⟨Proofs.Semantics.SparcTso.Unbuffer.balancing_v4_label β, β.lt_equiv_iff,
      β.lt_equiv⟩

/-- Corrected Lemma 4.1, as worded in v4: a finite `P ∈ P_TSO(p)` has an `ω`. -/
theorem Lemma41.exists_isOmegaV4 {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) : ∃ ω, IsOmegaV4 P ω :=
  let ⟨β⟩ := wellBalanced_of_finite h hf
  ⟨β.equiv, (isOmegaV4_iff _).2 ⟨β, rfl⟩⟩

/-- The remark after Lemma 4.1, as worded in v4: that `ω` is unique. -/
theorem Lemma41.isOmegaV4_unique {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) {ω ω' : BufPairing.Ev P Act.IsBufWrite ≃ BufPairing.Ev P Act.IsWrite}
    (hω : IsOmegaV4 P ω) (hω' : IsOmegaV4 P ω') : ω = ω' := by
  obtain ⟨β, rfl⟩ := (isOmegaV4_iff ω).1 hω
  obtain ⟨β', rfl⟩ := (isOmegaV4_iff ω').1 hω'
  exact balancing_unique h hf β β'

end Silmaril.Semantics.SparcTso
