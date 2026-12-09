module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Pomset
public import Silmaril.Semantics.SparcTso.Buffered.Thms

/-!
# `U(P_TSO(p)) = P_PO(p)` up to isomorphism

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1. Both inclusions are proved by
induction on phrases, for every buffer and every finite or infinite pomset.

* Soundness (`⊆`): every `P_B`/`P_T` pomset `P` satisfies `Reflects P`, and `U(P)` is
  isomorphic to a `P_PO` pomset with the same result. Buffer reads are among the
  reads `P_PO` allows, flushes vanish, and fork/join flushes become `∅;(−∥−)`.
* Completeness (`⊇`): every `P_PO` pomset is `U(P)` for a `P_T_[]` pomset `P` that
  ends with an empty buffer; each phrase flushes its whole buffer right after it
  runs, as in the paper's construction (`x := v` becomes `x̄ := v → x := v`).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-- `U(P)` is isomorphic to a member of `S` with result `a`, and `U` reflects
infiniteness of `P`. -/
def Sound {A : Type*} (S : Set (TPomset Loc Val × A)) (P : TPomset Loc Val) (a : A) : Prop :=
  Reflects P ∧ ∃ Q, (Q, a) ∈ S ∧ Nonempty (Iso (unbuffer P) Q)

/-- `U(P)` is isomorphic to a member of `S`, and `U` reflects infiniteness of `P`. -/
def SoundCmd (S : Set (TPomset Loc Val)) (P : TPomset Loc Val) : Prop :=
  Reflects P ∧ ∃ Q ∈ S, Nonempty (Iso (unbuffer P) Q)

/-- `U(P;P') ≅ Q;Q'` from `U(P) ≅ Q` and `U(P') ≅ Q'`. -/
noncomputable def unbufferSeqIso {P P' Q Q' : TPomset Loc Val} (hP : Reflects P)
    (e : Iso (unbuffer P) Q) (e' : Iso (unbuffer P') Q') : Iso (unbuffer (seq P P')) (seq Q Q') :=
  (unbufferSeq hP P').trans (seqCongr e e')

theorem nonempty_of_iso {P Q : TPomset Loc Val} (e : Iso P Q) (h : Nonempty Q.E) :
    Nonempty P.E :=
  ⟨e.toEquiv.symm h.some⟩

/-! ## `P_PO` pomsets of expressions are non-empty -/

theorem vexp_ppo_nonempty : ∀ (e : VExp Loc Val) {Q : TPomset Loc Val} {v : Val},
    (Q, v) ∈ e.ppo → Nonempty Q.E
  | .val _, _, _, h => by cases h; exact ⟨PUnit.unit⟩
  | .var _, _, _, h => by obtain ⟨_, h⟩ := h; cases h; exact ⟨PUnit.unit⟩
  | .bin _ e₁ _, _, _, h => by
      obtain ⟨_, _, _, _, h₁, _, h⟩ := h
      cases h
      exact nonempty_par_left (vexp_ppo_nonempty e₁ h₁)

theorem bexp_ppo_nonempty : ∀ (b : BExp Loc Val) {Q : TPomset Loc Val} {t : Bool},
    (Q, t) ∈ b.ppo → Nonempty Q.E
  | .lit _, _, _, h => by cases h; exact ⟨PUnit.unit⟩
  | .not b, _, _, h => by
      obtain ⟨_, _, h₁, h⟩ := h
      cases h
      exact bexp_ppo_nonempty b h₁
  | .rel _ e₁ _, _, _, h => by
      obtain ⟨_, _, _, _, h₁, _, h⟩ := h
      cases h
      exact nonempty_par_left (vexp_ppo_nonempty e₁ h₁)
  | .conn _ b₁ _, _, _, h => by
      obtain ⟨_, _, _, _, h₁, _, h⟩ := h
      cases h
      exact nonempty_par_left (bexp_ppo_nonempty b₁ h₁)

/-! ## Soundness: `U(P_TSO(p)) ⊆ P_PO(p)` -/

theorem flushAround_sound {A : Type*} {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    {S : Set (TPomset Loc Val × A)}
    (h : ∀ {L P a L'}, (P, a, L') ∈ pb L → Sound S P a) {L : Buf Loc Val} {P : TPomset Loc Val}
    {a : A} {L' : Buf Loc Val} (hm : (P, a, L') ∈ flushAround pb L) : Sound S P a := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAround.1 hm
  obtain ⟨hr, Q', hQ', ⟨e⟩⟩ := h hQ
  exact ⟨reflects_flushed L₁ L₄ hr, Q', hQ', ⟨(unbufferFlushed L₁ L₄ hr).trans e⟩⟩

theorem flushAroundCmd_sound {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    {S : Set (TPomset Loc Val)} (h : ∀ {L P L'}, (P, L') ∈ pb L → SoundCmd S P)
    {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val}
    (hm : (P, L') ∈ flushAroundCmd pb L) : SoundCmd S P := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.1 hm
  obtain ⟨hr, Q', hQ', ⟨e⟩⟩ := h hQ
  exact ⟨reflects_flushed L₁ L₄ hr, Q', hQ', ⟨(unbufferFlushed L₁ L₄ hr).trans e⟩⟩

theorem forkJoin_sound {A B C : Type*} (op : A → B → C)
    {S₁ : Set (TPomset Loc Val × A × Buf Loc Val)} {S₂ : Set (TPomset Loc Val × B × Buf Loc Val)}
    {T₁ : Set (TPomset Loc Val × A)} {T₂ : Set (TPomset Loc Val × B)}
    (h₁ : ∀ {P a L'}, (P, a, L') ∈ S₁ → Sound T₁ P a)
    (h₂ : ∀ {P b L'}, (P, b, L') ∈ S₂ → Sound T₂ P b)
    {L : Buf Loc Val} {P : TPomset Loc Val} {c : C} {L' : Buf Loc Val}
    (hm : (P, c, L') ∈ forkJoin op S₁ S₂ L) :
    Sound {p | ∃ Q₁ a Q₂ b, (Q₁, a) ∈ T₁ ∧ (Q₂, b) ∈ T₂ ∧ p = (par Q₁ Q₂, op a b)} P c := by
  obtain ⟨P₁, a, P₂, b, hP₁, hP₂, h⟩ := hm
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨r₁, Q₁, hQ₁, ⟨e₁⟩⟩ := h₁ hP₁
  obtain ⟨r₂, Q₂, hQ₂, ⟨e₂⟩⟩ := h₂ hP₂
  exact ⟨reflects_seq (reflects_buf L) (reflects_par r₁ r₂), par Q₁ Q₂,
    ⟨Q₁, a, Q₂, b, hQ₁, hQ₂, rfl⟩, ⟨(unbufferForkJoin L P₁ P₂).trans (parCongr e₁ e₂)⟩⟩

theorem not_isWrite_skip : ¬ (Act.skip : Act Loc Val).IsWrite := fun h => h

theorem not_isWrite_read (x : Loc) (v : Val) : ¬ (Act.read x v).IsWrite := fun h => h

theorem not_isWrite_bufWrite (x : Loc) (v : Val) : ¬ (Act.bufWrite x v).IsWrite := fun h => h

variable [DecidableEq Loc]

theorem vexp_sound : ∀ (e : VExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {v : Val}
    {L' : Buf Loc Val}, (P, v, L') ∈ e.pb L → Sound e.ppo P v
  | .val _, _, _, _, _, h => by
      cases h
      exact ⟨reflects_single _, _, rfl, ⟨unbufferSingle not_isWrite_skip⟩⟩
  | .var x, _, _, _, _, h => by
      obtain ⟨_, -, h⟩ := h
      cases h
      exact ⟨reflects_single _, _, ⟨_, rfl⟩, ⟨unbufferSingle (not_isWrite_read x _)⟩⟩
  | .bin op e₁ e₂, _, _, _, _, h =>
      forkJoin_sound op (flushAround_sound (vexp_sound e₁)) (flushAround_sound (vexp_sound e₂)) h

theorem vexp_pt_sound (e : VExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {v : Val}
    {L' : Buf Loc Val} (h : (P, v, L') ∈ e.pt L) : Sound e.ppo P v :=
  flushAround_sound (vexp_sound e) h

theorem bexp_sound : ∀ (b : BExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {t : Bool}
    {L' : Buf Loc Val}, (P, t, L') ∈ b.pb L → Sound b.ppo P t
  | .lit _, _, _, _, _, h => by
      cases h
      exact ⟨reflects_single _, _, rfl, ⟨unbufferSingle not_isWrite_skip⟩⟩
  | .not b, _, _, _, _, h => by
      obtain ⟨P, t, L', hP, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨r, Q, hQ, e⟩ := bexp_sound b hP
      exact ⟨r, Q, ⟨Q, t, hQ, rfl⟩, e⟩
  | .rel r e₁ e₂, _, _, _, _, h =>
      forkJoin_sound r (vexp_pt_sound e₁) (vexp_pt_sound e₂) h
  | .conn op b₁ b₂, _, _, _, _, h =>
      forkJoin_sound op (flushAround_sound (bexp_sound b₁)) (flushAround_sound (bexp_sound b₂)) h

theorem bexp_pt_sound (b : BExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {t : Bool}
    {L' : Buf Loc Val} (h : (P, t, L') ∈ b.pt L) : Sound b.ppo P t :=
  flushAround_sound (bexp_sound b) h

omit [DecidableEq Loc] in
/-- `U(P_true(b);P)` is non-empty. -/
theorem nonempty_unbuffer_seq {B K QB QK : TPomset Loc Val} {b : BExp Loc Val}
    (hB : Reflects B) (hQB : (QB, true) ∈ b.ppo) (eB : Iso (unbuffer B) QB)
    (eK : Iso (unbuffer K) QK) : Nonempty (unbuffer (seq B K)).E :=
  nonempty_of_iso (unbufferSeqIso hB eB eK) (nonempty_seq_left (bexp_ppo_nonempty b hQB))

theorem unroll_sound (b : BExp Loc Val) {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    {S : Set (TPomset Loc Val)} (hC : ∀ {L P L'}, (P, L') ∈ C L → SoundCmd S P) :
    ∀ (n : ℕ) {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val},
      (P, L') ∈ unrollTso b C n L → SoundCmd (unrollPo b S n) P
  | 0, _, _, _, h => by
      obtain ⟨r, Q, hQ, e⟩ := bexp_pt_sound b h
      exact ⟨r, Q, hQ, e⟩
  | n + 1, _, _, _, h => by
      obtain ⟨P₀, L₀, PN, LN, hP₀, hPN, h⟩ := h
      obtain ⟨PB, LB, PK, LK, hPB, hPK, h₀⟩ := hP₀
      simp only [Prod.mk.injEq] at h h₀
      obtain ⟨rfl, rfl⟩ := h₀
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rB, QB, hQB, ⟨eB⟩⟩ := bexp_pt_sound b hPB
      obtain ⟨rK, QK, hQK, ⟨eK⟩⟩ := hC hPK
      obtain ⟨rN, QN, hQN, ⟨eN⟩⟩ := unroll_sound b hC n hPN
      refine ⟨reflects_seq (reflects_seq rB rK) rN, seq QB (seq QK QN),
        ⟨QB, hQB, _, ⟨QK, hQK, QN, hQN, rfl⟩, rfl⟩, ⟨?_⟩⟩
      exact (unbufferSeqIso (reflects_seq rB rK) (unbufferSeqIso rB eB eK) eN).trans
        (seqAssoc _ _ _)

theorem unrollOmega_sound (b : BExp Loc Val)
    {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)} {S : Set (TPomset Loc Val)}
    (hC : ∀ {L P L'}, (P, L') ∈ C L → SoundCmd S P) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val} (h : (P, L') ∈ unrollOmegaTso b C L) : SoundCmd (unrollOmegaPo b S) P := by
  obtain ⟨Ls, Ls', B, K, -, hB, hK, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hB' := fun n => bexp_pt_sound b (hB n)
  have hK' := fun n => hC (hK n)
  choose rB QB hQB eB using hB'
  choose rK QK hQK eK using hK'
  have e : ∀ n, Iso (unbuffer (seq (B n) (K n))) (seq (QB n) (QK n)) := fun n =>
    unbufferSeqIso (rB n) (eB n).some (eK n).some
  refine ⟨reflects_omegaSeq (fun n => reflects_seq (rB n) (rK n))
      (fun n => nonempty_unbuffer_seq (rB n) (hQB n) (eB n).some (eK n).some),
    _, ⟨QB, QK, hQB, hQK, rfl⟩, ⟨?_⟩⟩
  exact (unbufferOmegaSeq fun n => reflects_seq (rB n) (rK n)).trans (omegaSeqCongr e)

theorem cmd_sound : ∀ (c : Cmd Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val}, (P, L') ∈ c.pb L → SoundCmd c.ppo P
  | .skip, _, _, _, h => by
      cases h
      exact ⟨reflects_single _, _, rfl, ⟨unbufferSingle not_isWrite_skip⟩⟩
  | .assign x e, _, _, _, h => by
      obtain ⟨P, v, L', hP, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨r, Q, hQ, ⟨eQ⟩⟩ := vexp_pt_sound e hP
      exact ⟨reflects_seq r (reflects_single _), _, ⟨Q, v, hQ, rfl⟩,
        ⟨unbufferSeqIso r eQ (unbufferSingle (not_isWrite_bufWrite x v))⟩⟩
  | .seq c₁ c₂, _, _, _, h => by
      obtain ⟨P₁, L₁, P₂, L₂, hP₁, hP₂, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨r₁, Q₁, hQ₁, ⟨e₁⟩⟩ := flushAroundCmd_sound (cmd_sound c₁) hP₁
      obtain ⟨r₂, Q₂, hQ₂, ⟨e₂⟩⟩ := flushAroundCmd_sound (cmd_sound c₂) hP₂
      exact ⟨reflects_seq r₁ r₂, _, ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩, ⟨unbufferSeqIso r₁ e₁ e₂⟩⟩
  | .par c₁ c₂, L, _, _, h => by
      obtain ⟨P₁, P₂, hP₁, hP₂, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨r₁, Q₁, hQ₁, ⟨e₁⟩⟩ := flushAroundCmd_sound (cmd_sound c₁) hP₁
      obtain ⟨r₂, Q₂, hQ₂, ⟨e₂⟩⟩ := flushAroundCmd_sound (cmd_sound c₂) hP₂
      exact ⟨reflects_seq (reflects_buf L) (reflects_par r₁ r₂), _, ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩,
        ⟨(unbufferForkJoin L P₁ P₂).trans (parCongr e₁ e₂)⟩⟩
  | .ite b c₁ c₂, _, _, _, h => by
      rcases h with ⟨PB, LB, PC, LC, hPB, hPC, h⟩ | ⟨PB, LB, PC, LC, hPB, hPC, h⟩ <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · obtain ⟨rB, QB, hQB, ⟨eB⟩⟩ := bexp_pt_sound b hPB
        obtain ⟨rC, QC, hQC, ⟨eC⟩⟩ := flushAroundCmd_sound (cmd_sound c₁) hPC
        exact ⟨reflects_seq rB rC, _, Or.inl ⟨QB, hQB, QC, hQC, rfl⟩, ⟨unbufferSeqIso rB eB eC⟩⟩
      · obtain ⟨rB, QB, hQB, ⟨eB⟩⟩ := bexp_pt_sound b hPB
        obtain ⟨rC, QC, hQC, ⟨eC⟩⟩ := flushAroundCmd_sound (cmd_sound c₂) hPC
        exact ⟨reflects_seq rB rC, _, Or.inr ⟨QB, hQB, QC, hQC, rfl⟩, ⟨unbufferSeqIso rB eB eC⟩⟩
  | .whileDo b c, _, _, _, h => by
      rcases h with h | h
      · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
        obtain ⟨r, Q, hQ, e⟩ := unroll_sound b (flushAroundCmd_sound (cmd_sound c)) n h
        exact ⟨r, Q, Or.inl (Set.mem_iUnion.2 ⟨n, hQ⟩), e⟩
      · obtain ⟨r, Q, hQ, e⟩ := unrollOmega_sound b (flushAroundCmd_sound (cmd_sound c)) h
        exact ⟨r, Q, Or.inr hQ, e⟩

theorem cmd_pt_sound (c : Cmd Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val} (h : (P, L') ∈ c.pt L) : SoundCmd c.ppo P :=
  flushAroundCmd_sound (cmd_sound c) h

/-! ## Completeness: `P_PO(p) ⊆ U(P_TSO(p))` -/

omit [DecidableEq Loc] in
theorem flushAround_complete {A : Type*}
    {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)} {P : TPomset Loc Val} {a : A}
    {L' : Buf Loc Val} (h : (P, a, L') ∈ pb []) (hP : Reflects P) :
    ∃ P', (P', a, []) ∈ flushAround pb [] ∧ Reflects P' ∧
      Nonempty (Iso (unbuffer P') (unbuffer P)) :=
  ⟨_, mem_flushAround.2 ⟨[], [], P, L', L', rfl, h, by simp, rfl⟩, reflects_flushed [] L' hP,
    ⟨unbufferFlushed [] L' hP⟩⟩

omit [DecidableEq Loc] in
theorem flushAroundCmd_complete {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    {P : TPomset Loc Val} {L' : Buf Loc Val} (h : (P, L') ∈ pb []) (hP : Reflects P) :
    ∃ P', (P', []) ∈ flushAroundCmd pb [] ∧ Reflects P' ∧
      Nonempty (Iso (unbuffer P') (unbuffer P)) :=
  ⟨_, mem_flushAroundCmd.2 ⟨[], [], P, L', L', rfl, h, by simp, rfl⟩, reflects_flushed [] L' hP,
    ⟨unbufferFlushed [] L' hP⟩⟩

theorem vexp_complete : ∀ (e : VExp Loc Val) {Q : TPomset Loc Val} {v : Val},
    (Q, v) ∈ e.ppo → ∃ P, (P, v, []) ∈ e.pt [] ∧ Nonempty (Iso (unbuffer P) Q)
  | .val v, _, _, h => by
      cases h
      obtain ⟨P', h', -, ⟨e'⟩⟩ := flushAround_complete (pb := (VExp.val v : VExp Loc Val).pb)
        (P := single .skip) (L' := []) rfl (reflects_single _)
      exact ⟨P', h', ⟨e'.trans (unbufferSingle not_isWrite_skip)⟩⟩
  | .var x, _, _, h => by
      obtain ⟨_, h⟩ := h
      cases h
      obtain ⟨P', h', -, ⟨e'⟩⟩ := flushAround_complete (pb := (VExp.var x : VExp Loc Val).pb)
        (P := single (.read x _)) (L' := []) ⟨_, Or.inr rfl, rfl⟩ (reflects_single _)
      exact ⟨P', h', ⟨e'.trans (unbufferSingle (not_isWrite_read x _))⟩⟩
  | .bin op e₁ e₂, _, _, h => by
      obtain ⟨Q₁, v₁, Q₂, v₂, hQ₁, hQ₂, h⟩ := h
      cases h
      obtain ⟨P₁, hP₁, ⟨e₁'⟩⟩ := vexp_complete e₁ hQ₁
      obtain ⟨P₂, hP₂, ⟨e₂'⟩⟩ := vexp_complete e₂ hQ₂
      have hm : (seq (Buf.pomset []) (par P₁ P₂), op v₁ v₂, ([] : Buf Loc Val)) ∈
          (VExp.bin op e₁ e₂).pb [] := ⟨P₁, v₁, P₂, v₂, hP₁, hP₂, rfl⟩
      obtain ⟨r, -⟩ := vexp_sound _ hm
      obtain ⟨P', h', -, ⟨e'⟩⟩ := flushAround_complete hm r
      exact ⟨P', h', ⟨e'.trans ((unbufferForkJoin [] P₁ P₂).trans (parCongr e₁' e₂'))⟩⟩

/-- Boolean expressions, at the level of `P_B` (used by `¬`). -/
theorem bexp_pb_complete : ∀ (b : BExp Loc Val) {Q : TPomset Loc Val} {t : Bool},
    (Q, t) ∈ b.ppo → ∃ P L', (P, t, L') ∈ b.pb [] ∧ Nonempty (Iso (unbuffer P) Q)
  | .lit _, _, _, h => by
      cases h
      exact ⟨_, [], rfl, ⟨unbufferSingle not_isWrite_skip⟩⟩
  | .not b, _, _, h => by
      obtain ⟨Q, t, hQ, h⟩ := h
      cases h
      obtain ⟨P, L', hP, e⟩ := bexp_pb_complete b hQ
      exact ⟨P, L', ⟨P, t, L', hP, rfl⟩, e⟩
  | .rel r e₁ e₂, _, _, h => by
      obtain ⟨Q₁, v₁, Q₂, v₂, hQ₁, hQ₂, h⟩ := h
      cases h
      obtain ⟨P₁, hP₁, ⟨e₁'⟩⟩ := vexp_complete e₁ hQ₁
      obtain ⟨P₂, hP₂, ⟨e₂'⟩⟩ := vexp_complete e₂ hQ₂
      exact ⟨_, [], ⟨P₁, v₁, P₂, v₂, hP₁, hP₂, rfl⟩,
        ⟨(unbufferForkJoin [] P₁ P₂).trans (parCongr e₁' e₂')⟩⟩
  | .conn op b₁ b₂, _, _, h => by
      obtain ⟨Q₁, v₁, Q₂, v₂, hQ₁, hQ₂, h⟩ := h
      cases h
      obtain ⟨P₁, L₁, hP₁, ⟨e₁'⟩⟩ := bexp_pb_complete b₁ hQ₁
      obtain ⟨P₂, L₂, hP₂, ⟨e₂'⟩⟩ := bexp_pb_complete b₂ hQ₂
      obtain ⟨P₁', hP₁', -, ⟨f₁⟩⟩ := flushAround_complete hP₁ (bexp_sound b₁ hP₁).1
      obtain ⟨P₂', hP₂', -, ⟨f₂⟩⟩ := flushAround_complete hP₂ (bexp_sound b₂ hP₂).1
      exact ⟨_, [], ⟨P₁', v₁, P₂', v₂, hP₁', hP₂', rfl⟩,
        ⟨(unbufferForkJoin [] P₁' P₂').trans (parCongr (f₁.trans e₁') (f₂.trans e₂'))⟩⟩

theorem bexp_complete (b : BExp Loc Val) {Q : TPomset Loc Val} {t : Bool}
    (h : (Q, t) ∈ b.ppo) : ∃ P, (P, t, []) ∈ b.pt [] ∧ Nonempty (Iso (unbuffer P) Q) := by
  obtain ⟨P, L', hP, ⟨e⟩⟩ := bexp_pb_complete b h
  obtain ⟨P', hP', -, ⟨f⟩⟩ := flushAround_complete hP (bexp_sound b hP).1
  exact ⟨P', hP', ⟨f.trans e⟩⟩

theorem unroll_complete (b : BExp Loc Val)
    {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)} {S : Set (TPomset Loc Val)}
    (hC : ∀ {Q}, Q ∈ S → ∃ P, (P, []) ∈ C [] ∧ Reflects P ∧ Nonempty (Iso (unbuffer P) Q)) :
    ∀ (n : ℕ) {Q : TPomset Loc Val}, Q ∈ unrollPo b S n →
      ∃ P, (P, []) ∈ unrollTso b C n [] ∧ Reflects P ∧ Nonempty (Iso (unbuffer P) Q)
  | 0, _, h => by
      obtain ⟨P, hP, e⟩ := bexp_complete b h
      exact ⟨P, hP, (bexp_pt_sound b hP).1, e⟩
  | n + 1, _, h => by
      obtain ⟨QB, hQB, _, ⟨QK, hQK, QN, hQN, rfl⟩, rfl⟩ := h
      obtain ⟨PB, hPB, ⟨eB⟩⟩ := bexp_complete b hQB
      have rB := (bexp_pt_sound b hPB).1
      obtain ⟨PK, hPK, rK, ⟨eK⟩⟩ := hC hQK
      obtain ⟨PN, hPN, rN, ⟨eN⟩⟩ := unroll_complete b hC n hQN
      exact ⟨seq (seq PB PK) PN, ⟨_, [], PN, [], ⟨PB, [], PK, [], hPB, hPK, rfl⟩, hPN, rfl⟩,
        reflects_seq (reflects_seq rB rK) rN,
        ⟨(unbufferSeqIso (reflects_seq rB rK) (unbufferSeqIso rB eB eK) eN).trans
          (seqAssoc _ _ _)⟩⟩

theorem unrollOmega_complete (b : BExp Loc Val)
    {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)} {S : Set (TPomset Loc Val)}
    (hC : ∀ {Q}, Q ∈ S → ∃ P, (P, []) ∈ C [] ∧ Reflects P ∧ Nonempty (Iso (unbuffer P) Q))
    {Q : TPomset Loc Val} (h : Q ∈ unrollOmegaPo b S) :
    ∃ P, (P, []) ∈ unrollOmegaTso b C [] ∧ Reflects P ∧ Nonempty (Iso (unbuffer P) Q) := by
  obtain ⟨QB, QK, hQB, hQK, rfl⟩ := h
  have hB := fun n => bexp_complete b (hQB n)
  have hK := fun n => hC (hQK n)
  choose PB hPB eB using hB
  choose PK hPK rK eK using hK
  have rB : ∀ n, Reflects (PB n) := fun n => (bexp_pt_sound b (hPB n)).1
  refine ⟨_, ⟨fun _ => [], fun _ => [], PB, PK, rfl, hPB, hPK, rfl⟩,
    reflects_omegaSeq (fun n => reflects_seq (rB n) (rK n))
      (fun n => nonempty_unbuffer_seq (rB n) (hQB n) (eB n).some (eK n).some), ⟨?_⟩⟩
  exact (unbufferOmegaSeq fun n => reflects_seq (rB n) (rK n)).trans
    (omegaSeqCongr fun n => unbufferSeqIso (rB n) (eB n).some (eK n).some)

/-- From a `P_B_[]` pomset to a `P_T_[]` pomset ending empty, flushing everything. -/
theorem cmd_pt_of_pb (c : Cmd Loc Val) {Q : TPomset Loc Val}
    (h : ∃ P L', (P, L') ∈ c.pb [] ∧ Nonempty (Iso (unbuffer P) Q)) :
    ∃ P, (P, []) ∈ c.pt [] ∧ Reflects P ∧ Nonempty (Iso (unbuffer P) Q) := by
  obtain ⟨P, L', hP, ⟨e⟩⟩ := h
  have r := (cmd_sound c hP).1
  obtain ⟨P', hP', r', ⟨f⟩⟩ := flushAroundCmd_complete hP r
  exact ⟨P', hP', r', ⟨f.trans e⟩⟩

/-- Commands, at the level of `P_B` from the empty buffer. -/
theorem cmd_pb_complete : ∀ (c : Cmd Loc Val) {Q : TPomset Loc Val}, Q ∈ c.ppo →
    ∃ P L', (P, L') ∈ c.pb [] ∧ Nonempty (Iso (unbuffer P) Q)
  | .skip, _, h => by
      cases h
      exact ⟨_, [], rfl, ⟨unbufferSingle not_isWrite_skip⟩⟩
  | .assign x e, _, h => by
      obtain ⟨Q, v, hQ, rfl⟩ := h
      obtain ⟨P, hP, ⟨eP⟩⟩ := vexp_complete e hQ
      exact ⟨_, _, ⟨P, v, [], hP, rfl⟩,
        ⟨unbufferSeqIso (vexp_pt_sound e hP).1 eP (unbufferSingle (not_isWrite_bufWrite x v))⟩⟩
  | .seq c₁ c₂, _, h => by
      obtain ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := h
      obtain ⟨P₁, hP₁, r₁, ⟨e₁⟩⟩ := cmd_pt_of_pb c₁ (cmd_pb_complete c₁ hQ₁)
      obtain ⟨P₂, hP₂, -, ⟨e₂⟩⟩ := cmd_pt_of_pb c₂ (cmd_pb_complete c₂ hQ₂)
      exact ⟨_, [], ⟨P₁, [], P₂, [], hP₁, hP₂, rfl⟩, ⟨unbufferSeqIso r₁ e₁ e₂⟩⟩
  | .par c₁ c₂, _, h => by
      obtain ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := h
      obtain ⟨P₁, hP₁, -, ⟨e₁⟩⟩ := cmd_pt_of_pb c₁ (cmd_pb_complete c₁ hQ₁)
      obtain ⟨P₂, hP₂, -, ⟨e₂⟩⟩ := cmd_pt_of_pb c₂ (cmd_pb_complete c₂ hQ₂)
      exact ⟨_, [], ⟨P₁, P₂, hP₁, hP₂, rfl⟩,
        ⟨(unbufferForkJoin [] P₁ P₂).trans (parCongr e₁ e₂)⟩⟩
  | .ite b c₁ c₂, _, h => by
      rcases h with ⟨QB, hQB, QC, hQC, rfl⟩ | ⟨QB, hQB, QC, hQC, rfl⟩
      · obtain ⟨PB, hPB, ⟨eB⟩⟩ := bexp_complete b hQB
        obtain ⟨PC, hPC, -, ⟨eC⟩⟩ := cmd_pt_of_pb c₁ (cmd_pb_complete c₁ hQC)
        exact ⟨_, [], Or.inl ⟨PB, [], PC, [], hPB, hPC, rfl⟩,
          ⟨unbufferSeqIso (bexp_pt_sound b hPB).1 eB eC⟩⟩
      · obtain ⟨PB, hPB, ⟨eB⟩⟩ := bexp_complete b hQB
        obtain ⟨PC, hPC, -, ⟨eC⟩⟩ := cmd_pt_of_pb c₂ (cmd_pb_complete c₂ hQC)
        exact ⟨_, [], Or.inr ⟨PB, [], PC, [], hPB, hPC, rfl⟩,
          ⟨unbufferSeqIso (bexp_pt_sound b hPB).1 eB eC⟩⟩
  | .whileDo b c, _, h => by
      rcases h with h | h
      · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
        obtain ⟨P, hP, -, e⟩ := unroll_complete b
          (fun hQ => cmd_pt_of_pb c (cmd_pb_complete c hQ)) n h
        exact ⟨P, [], Or.inl (Set.mem_iUnion.2 ⟨n, hP⟩), e⟩
      · obtain ⟨P, hP, -, e⟩ := unrollOmega_complete b
          (fun hQ => cmd_pt_of_pb c (cmd_pb_complete c hQ)) h
        exact ⟨P, [], Or.inr hP, e⟩

/-- Commands, from and to the empty buffer. -/
theorem cmd_complete (c : Cmd Loc Val) {Q : TPomset Loc Val} (h : Q ∈ c.ppo) :
    ∃ P, (P, []) ∈ c.pt [] ∧ Reflects P ∧ Nonempty (Iso (unbuffer P) Q) :=
  cmd_pt_of_pb c (cmd_pb_complete c h)

/-- `U(P_TSO(p)) = P_PO(p)`, both sides taken up to isomorphism. -/
theorem unbuffer_ptso_iff (p : Cmd Loc Val) (Q : TPomset Loc Val) :
    (∃ P ∈ p.ptso, Nonempty (Iso (unbuffer P) Q)) ↔ ∃ Q' ∈ p.ppo, Nonempty (Iso Q Q') := by
  constructor
  · rintro ⟨P, hP, ⟨e⟩⟩
    obtain ⟨-, Q', hQ', ⟨f⟩⟩ := cmd_pt_sound p hP
    exact ⟨Q', hQ', ⟨e.symm.trans f⟩⟩
  · rintro ⟨Q', hQ', ⟨f⟩⟩
    obtain ⟨P, hP, -, ⟨e⟩⟩ := cmd_complete p hQ'
    exact ⟨P, hP, ⟨e.trans f.symm⟩⟩

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
