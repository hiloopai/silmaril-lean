module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Tight
public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Recovery

/-!
# Lemma 4.1 for finite pomsets

Every finite `P_B`/`P_T` pomset from buffer `L` to buffer `L'` carries a `Pairing`.
The proof is by induction on phrases. The infinite unrolling `I^ω` never yields a
finite pomset, because each unrolling contains the non-empty pomset of its test.
A finite `P ∈ P_TSO(p)` runs from `[]` to `[]`, so its pairing is an `ω`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

theorem finite_of_seq_left {P Q : TPomset Loc Val} (h : Finite (seq P Q).E) : Finite P.E :=
  @Finite.of_injective _ _ h (fun a : P.E => (⟨.inl a, Or.inl rfl⟩ : (seq P Q).E))
    fun _ _ h => Sum.inl_injective (congrArg Subtype.val h)

theorem finite_of_seq_right {P Q : TPomset Loc Val} (h : Finite (seq P Q).E) (hP : Finite P.E) :
    Finite Q.E :=
  @Finite.of_injective _ _ h (fun a : Q.E => (⟨.inr a, Or.inr hP⟩ : (seq P Q).E))
    fun _ _ h => Sum.inr_injective (congrArg Subtype.val h)

theorem finite_of_par_left {P Q : TPomset Loc Val} (h : Finite (par P Q).E) : Finite P.E :=
  @Finite.of_injective _ _ h (Sum.inl : P.E → (par P Q).E) Sum.inl_injective

theorem finite_of_par_right {P Q : TPomset Loc Val} (h : Finite (par P Q).E) : Finite Q.E :=
  @Finite.of_injective _ _ h (Sum.inr : Q.E → (par P Q).E) Sum.inr_injective

theorem finite_buf (L : Buf Loc Val) : Finite (Buf.pomset L).E := inferInstanceAs (Finite (Fin _))

/-- `seq` of pairings, from the finiteness of the composite. -/
theorem pairing_seq {P Q : TPomset Loc Val} {L M C : Buf Loc Val} (hf : Finite (seq P Q).E)
    (hP : Finite P.E → TPairing P L M) (hQ : Finite Q.E → TPairing Q M C) :
    TPairing (seq P Q) L C :=
  have hP' := finite_of_seq_left hf
  TPairing.seq hP' (hP hP') (hQ (finite_of_seq_right hf hP'))

/-- The fork/join shape `L;(P₁ ∥ P₂)`, ending with the empty buffer. -/
theorem pairing_forkJoin {P₁ P₂ : TPomset Loc Val} {L : Buf Loc Val}
    (hf : Finite (seq (Buf.pomset L) (par P₁ P₂)).E)
    (h₁ : Finite P₁.E → TPairing P₁ [] [])
    (h₂ : Finite P₂.E → TPairing P₂ [] []) :
    TPairing (seq (Buf.pomset L) (par P₁ P₂)) L [] :=
  pairing_seq hf (fun _ => TPairing.flushAll L) fun h =>
    TPairing.par (h₁ (finite_of_par_left h)) (h₂ (finite_of_par_right h))

theorem flushAround_pairing {A : Type*}
    {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    (h : ∀ {L P a L'}, (P, a, L') ∈ pb L → Finite P.E → TPairing P L L')
    {L : Buf Loc Val} {P : TPomset Loc Val} {a : A} {L' : Buf Loc Val}
    (hm : (P, a, L') ∈ flushAround pb L) (hf : Finite P.E) : TPairing P L L' := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAround.1 hm
  exact pairing_seq hf (fun hf' => pairing_seq hf' (fun _ => TPairing.flush L₁ L₂) (h hQ))
    fun _ => TPairing.flush L₄ L'

theorem flushAroundCmd_pairing {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (h : ∀ {L P L'}, (P, L') ∈ pb L → Finite P.E → TPairing P L L')
    {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val}
    (hm : (P, L') ∈ flushAroundCmd pb L) (hf : Finite P.E) : TPairing P L L' := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.1 hm
  exact pairing_seq hf (fun hf' => pairing_seq hf' (fun _ => TPairing.flush L₁ L₂) (h hQ))
    fun _ => TPairing.flush L₄ L'

theorem forkJoin_pairing {A B C : Type*} (op : A → B → C)
    {S₁ : Set (TPomset Loc Val × A × Buf Loc Val)} {S₂ : Set (TPomset Loc Val × B × Buf Loc Val)}
    (h₁ : ∀ {P a}, (P, a, []) ∈ S₁ → Finite P.E → TPairing P [] [])
    (h₂ : ∀ {P b}, (P, b, []) ∈ S₂ → Finite P.E → TPairing P [] [])
    {L : Buf Loc Val} {P : TPomset Loc Val} {c : C} {L' : Buf Loc Val}
    (hm : (P, c, L') ∈ forkJoin op S₁ S₂ L) (hf : Finite P.E) : TPairing P L L' := by
  obtain ⟨P₁, a, P₂, b, hP₁, hP₂, h⟩ := hm
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact pairing_forkJoin hf (h₁ hP₁) (h₂ hP₂)

variable [DecidableEq Loc]

theorem vexp_pairing : ∀ (e : VExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {v : Val}
    {L' : Buf Loc Val}, (P, v, L') ∈ e.pb L → Finite P.E → TPairing P L L'
  | .val _, L, _, _, _, h, _ => by
      cases h
      exact TPairing.single (a := Act.skip) (fun h => h) (fun h => h) L
  | .var _, L, _, _, _, h, _ => by
      obtain ⟨_, -, h⟩ := h
      cases h
      exact TPairing.single (a := Act.read _ _) (fun h => h) (fun h => h) L
  | .bin op e₁ e₂, _, _, _, _, h, hf =>
      forkJoin_pairing op (flushAround_pairing (vexp_pairing e₁))
        (flushAround_pairing (vexp_pairing e₂)) h hf

theorem bexp_pairing : ∀ (b : BExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {t : Bool}
    {L' : Buf Loc Val}, (P, t, L') ∈ b.pb L → Finite P.E → TPairing P L L'
  | .lit _, L, _, _, _, h, _ => by
      cases h
      exact TPairing.single (a := Act.skip) (fun h => h) (fun h => h) L
  | .not b, _, _, _, _, h, hf => by
      obtain ⟨P, t, L', hP, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact bexp_pairing b hP hf
  | .rel r e₁ e₂, _, _, _, _, h, hf =>
      forkJoin_pairing r (flushAround_pairing (vexp_pairing e₁))
        (flushAround_pairing (vexp_pairing e₂)) h hf
  | .conn op b₁ b₂, _, _, _, _, h, hf =>
      forkJoin_pairing op (flushAround_pairing (bexp_pairing b₁))
        (flushAround_pairing (bexp_pairing b₂)) h hf

theorem vexp_pt_pairing (e : VExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {v : Val}
    {L' : Buf Loc Val} (h : (P, v, L') ∈ e.pt L) (hf : Finite P.E) : TPairing P L L' :=
  flushAround_pairing (vexp_pairing e) h hf

theorem bexp_pt_pairing (b : BExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {t : Bool}
    {L' : Buf Loc Val} (h : (P, t, L') ∈ b.pt L) (hf : Finite P.E) : TPairing P L L' :=
  flushAround_pairing (bexp_pairing b) h hf

/-- A pomset of `P_true(b)` is non-empty. -/
theorem nonempty_of_bexp_pt (b : BExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {t : Bool}
    {L' : Buf Loc Val} (h : (P, t, L') ∈ b.pt L) : Nonempty P.E := by
  obtain ⟨-, Q, hQ, ⟨e⟩⟩ := bexp_pt_sound b h
  obtain ⟨u⟩ := nonempty_of_iso e (bexp_ppo_nonempty b hQ)
  exact ⟨u.1⟩

theorem unroll_pairing (b : BExp Loc Val) {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hC : ∀ {L P L'}, (P, L') ∈ C L → Finite P.E → TPairing P L L') :
    ∀ (n : ℕ) {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val},
      (P, L') ∈ unrollTso b C n L → Finite P.E → TPairing P L L'
  | 0, _, _, _, h, hf => bexp_pt_pairing b h hf
  | n + 1, _, _, _, h, hf => by
      obtain ⟨P₀, L₀, PN, LN, hP₀, hPN, h⟩ := h
      obtain ⟨PB, LB, PK, LK, hPB, hPK, h₀⟩ := hP₀
      simp only [Prod.mk.injEq] at h h₀
      obtain ⟨rfl, rfl⟩ := h₀
      obtain ⟨rfl, rfl⟩ := h
      exact pairing_seq hf (fun hf' => pairing_seq hf' (bexp_pt_pairing b hPB) (hC hPK))
        (unroll_pairing b hC n hPN)

theorem not_finite_unrollOmega (b : BExp Loc Val)
    {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)} {L : Buf Loc Val}
    {P : TPomset Loc Val} {L' : Buf Loc Val} (h : (P, L') ∈ unrollOmegaTso b C L) :
    ¬ Finite P.E := by
  obtain ⟨Ls, Ls', B, K, -, hB, -, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact not_finite_omegaSeq fun n => nonempty_seq_left (nonempty_of_bexp_pt b (hB n))

theorem cmd_pairing : ∀ (c : Cmd Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val}, (P, L') ∈ c.pb L → Finite P.E → TPairing P L L'
  | .skip, L, _, _, h, _ => by
      cases h
      exact TPairing.single (a := Act.skip) (fun h => h) (fun h => h) L
  | .assign x e, _, _, _, h, hf => by
      obtain ⟨P, v, L', hP, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact pairing_seq hf (flushAround_pairing (vexp_pairing e) hP)
        fun _ => TPairing.bufWrite x v L'
  | .seq c₁ c₂, _, _, _, h, hf => by
      obtain ⟨P₁, L₁, P₂, L₂, hP₁, hP₂, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact pairing_seq hf (flushAroundCmd_pairing (cmd_pairing c₁) hP₁)
        (flushAroundCmd_pairing (cmd_pairing c₂) hP₂)
  | .par c₁ c₂, _, _, _, h, hf => by
      obtain ⟨P₁, P₂, hP₁, hP₂, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact pairing_forkJoin hf (flushAroundCmd_pairing (cmd_pairing c₁) hP₁)
        (flushAroundCmd_pairing (cmd_pairing c₂) hP₂)
  | .ite b c₁ c₂, _, _, _, h, hf => by
      rcases h with ⟨PB, LB, PC, LC, hPB, hPC, h⟩ | ⟨PB, LB, PC, LC, hPB, hPC, h⟩ <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact pairing_seq hf (bexp_pt_pairing b hPB) (flushAroundCmd_pairing (cmd_pairing c₁) hPC)
      · exact pairing_seq hf (bexp_pt_pairing b hPB) (flushAroundCmd_pairing (cmd_pairing c₂) hPC)
  | .whileDo b c, _, _, _, h, hf => by
      rcases h with h | h
      · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
        exact unroll_pairing b (flushAroundCmd_pairing (cmd_pairing c)) n h hf
      · exact absurd hf (not_finite_unrollOmega b h)

theorem cmd_pt_pairing (c : Cmd Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val} (h : (P, L') ∈ c.pt L) (hf : Finite P.E) : TPairing P L L' :=
  flushAroundCmd_pairing (cmd_pairing c) h hf

/-- Lemma 4.1 for finite pomsets. -/
theorem wellBalanced_of_finite (p : Cmd Loc Val) {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) : WellBalanced P :=
  let ⟨h, _⟩ := cmd_pt_pairing p h hf; ⟨h.balancing⟩

omit [DecidableEq Loc] in
theorem entry_unbuffer (a : Act Loc Val) : a.unbuffer.entry = a.entry := by
  cases a <;> rfl

omit [DecidableEq Loc] in
/-- A `Balancing` is a closed pairing. -/
def Balancing.toPairing {P : TPomset Loc Val} (ω : Balancing P) : Pairing P [] [] :=
  Pairing.ofClosed ⟨ω.toIso.toEquiv, fun {a b} => ω.toIso.lt_iff a b⟩
    (fun b => by
      change Act.entry (P.label (ω.toIso.toEquiv b).1) = _
      have := ω.toIso.label_eq b
      change P.label (ω.toIso.toEquiv b).1 = (P.label b.1).unbuffer at this
      rw [this, entry_unbuffer])
    ω.lt_apply

omit [DecidableEq Loc] in
/-- Well-balancedness is invariant under isomorphism. -/
theorem wellBalanced_of_iso {P Q : TPomset Loc Val} (e : Iso P Q) (h : WellBalanced P) :
    WellBalanced Q :=
  let ⟨ω⟩ := h; ⟨((Balancing.toPairing ω).ofIso e).balancing⟩

/-- Finite `P_PO` pomsets come from finite `P_TSO` pomsets. -/
theorem exists_finite_complete (p : Cmd Loc Val) {Q : TPomset Loc Val} (h : Q ∈ p.ppo)
    (hf : Finite Q.E) : ∃ P ∈ p.ptso, Finite P.E ∧ Nonempty (Iso (unbuffer P) Q) := by
  obtain ⟨P, hP, r, ⟨e⟩⟩ := cmd_complete p h
  exact ⟨P, hP, r ((finite_iff_of_iso e).2 hf), ⟨e⟩⟩

/-- The `ω` of a finite `P ∈ P_TSO(p)` is unique. -/
theorem balancing_unique (p : Cmd Loc Val) {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) (ω ω' : Balancing P) : ω.toIso.toEquiv = ω'.toIso.toEquiv := by
  obtain ⟨g, hg⟩ := cmd_pt_pairing p h hf
  ext b
  have h1 := balancing_eq_of_tight hg ω b
  have h2 := balancing_eq_of_tight hg ω' b
  exact h1.trans h2.symm

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
