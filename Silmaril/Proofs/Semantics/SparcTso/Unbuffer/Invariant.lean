module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Lemma41

/-!
# Invariants of the Lemma 4.1 pairing

The pairing built for a finite `P_T` pomset (`cmd_pt_pairing`) comes from a fixed set
of constructors: `Pairing.single`, `Pairing.bufWrite`, `Pairing.flush`,
`Pairing.ofIso`, `Pairing.concat` and `Pairing.par`. A `PairingInv I` says that a
property `I` of pairings is preserved by each of them. Every finite `P_T` pomset
then carries a pairing satisfying `I` (`inv_cmd_pt_pairing`), by the same induction
on phrases as Lemma 4.1. `PairingInv.and` combines invariants, so each one can be
proved and checked separately.

The `Pairing` structure and the Lemma 4.1 construction are unchanged.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-- A property of pairings, for every pomset and pair of buffers. -/
abbrev PInv (Loc : Type v) (Val : Type w) :=
  ∀ {P : TPomset Loc Val} {L L' : Buf Loc Val}, Pairing P L L' → Prop

/-- `I` is preserved by every constructor of the Lemma 4.1 pairing. -/
structure PairingInv (I : PInv Loc Val) : Prop where
  single : ∀ {a : Act Loc Val} (hw : ¬ a.IsWrite) (hb : ¬ a.IsBufWrite) (L : Buf Loc Val),
    I (Pairing.single hw hb L)
  bufWrite : ∀ (x : Loc) (v : Val) (L : Buf Loc Val), I (Pairing.bufWrite x v L)
  flush : ∀ L₁ L₂ : Buf Loc Val, I (Pairing.flush L₁ L₂)
  ofIso : ∀ {P Q : TPomset Loc Val} {L L' : Buf Loc Val} (e : Iso P Q) {h : Pairing P L L'},
    I h → I (h.ofIso e)
  concat : ∀ {P Q : TPomset Loc Val} {L M C : Buf Loc Val} {hP : Pairing P L M}
    {hQ : Pairing Q M C}, I hP → I hQ → I (hP.concat hQ)
  par : ∀ {P Q : TPomset Loc Val} {hP : Pairing P [] []} {hQ : Pairing Q [] []},
    I hP → I hQ → I (hP.par hQ)

/-- Two invariants together. -/
theorem PairingInv.and {I J : PInv Loc Val} (hI : PairingInv I) (hJ : PairingInv J) :
    PairingInv (fun h => I h ∧ J h) where
  single hw hb L := ⟨hI.single hw hb L, hJ.single hw hb L⟩
  bufWrite x v L := ⟨hI.bufWrite x v L, hJ.bufWrite x v L⟩
  flush L₁ L₂ := ⟨hI.flush L₁ L₂, hJ.flush L₁ L₂⟩
  ofIso e _ h := ⟨hI.ofIso e h.1, hJ.ofIso e h.2⟩
  concat h₁ h₂ := ⟨hI.concat h₁.1 h₂.1, hJ.concat h₁.2 h₂.2⟩
  par h₁ h₂ := ⟨hI.par h₁.1 h₂.1, hJ.par h₁.2 h₂.2⟩

/-- Some pairing satisfying `I` exists. -/
def IPairing (I : PInv Loc Val) (P : TPomset Loc Val) (L L' : Buf Loc Val) : Prop :=
  ∃ h : Pairing P L L', I h

variable {I : PInv Loc Val}

theorem IPairing.single (hI : PairingInv I) {a : Act Loc Val} (hw : ¬ a.IsWrite)
    (hb : ¬ a.IsBufWrite) (L : Buf Loc Val) : IPairing I (Pomset.single a) L L :=
  ⟨_, hI.single hw hb L⟩

theorem IPairing.bufWrite (hI : PairingInv I) (x : Loc) (v : Val) (L : Buf Loc Val) :
    IPairing I (Pomset.single (.bufWrite x v)) L (L ++ [(x, v)]) :=
  ⟨_, hI.bufWrite x v L⟩

theorem IPairing.flush (hI : PairingInv I) (L₁ L₂ : Buf Loc Val) :
    IPairing I (Buf.pomset L₁) (L₁ ++ L₂) L₂ :=
  ⟨_, hI.flush L₁ L₂⟩

theorem IPairing.flushAll (hI : PairingInv I) (L : Buf Loc Val) :
    IPairing I (Buf.pomset L) L [] := by
  have h := IPairing.flush hI L []
  rwa [List.append_nil] at h

theorem IPairing.seq (hI : PairingInv I) {P Q : TPomset Loc Val} {L M C : Buf Loc Val}
    (hf : Finite P.E) (hP : IPairing I P L M) (hQ : IPairing I Q M C) :
    IPairing I (Pomset.seq P Q) L C :=
  let ⟨hP, tP⟩ := hP
  let ⟨hQ, tQ⟩ := hQ
  ⟨Pairing.seq hf hP hQ, hI.ofIso _ (hI.concat tP tQ)⟩

theorem IPairing.par (hI : PairingInv I) {P Q : TPomset Loc Val} (hP : IPairing I P [] [])
    (hQ : IPairing I Q [] []) : IPairing I (Pomset.par P Q) [] [] :=
  let ⟨_, tP⟩ := hP
  let ⟨_, tQ⟩ := hQ
  ⟨_, hI.par tP tQ⟩

/-- `seq` of pairings, from the finiteness of the composite. -/
theorem inv_pairing_seq (hI : PairingInv I) {P Q : TPomset Loc Val} {L M C : Buf Loc Val} (hf : Finite (seq P Q).E)
    (hP : Finite P.E → IPairing I P L M) (hQ : Finite Q.E → IPairing I Q M C) :
    IPairing I (seq P Q) L C :=
  have hP' := finite_of_seq_left hf
  IPairing.seq hI hP' (hP hP') (hQ (finite_of_seq_right hf hP'))

/-- The fork/join shape `L;(P₁ ∥ P₂)`, ending with the empty buffer. -/
theorem inv_pairing_forkJoin (hI : PairingInv I) {P₁ P₂ : TPomset Loc Val} {L : Buf Loc Val}
    (hf : Finite (seq (Buf.pomset L) (par P₁ P₂)).E)
    (h₁ : Finite P₁.E → IPairing I P₁ [] [])
    (h₂ : Finite P₂.E → IPairing I P₂ [] []) :
    IPairing I (seq (Buf.pomset L) (par P₁ P₂)) L [] :=
  inv_pairing_seq hI hf (fun _ => IPairing.flushAll hI L) fun h =>
    IPairing.par hI (h₁ (finite_of_par_left h)) (h₂ (finite_of_par_right h))

theorem inv_flushAround_pairing (hI : PairingInv I) {A : Type*}
    {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    (h : ∀ {L P a L'}, (P, a, L') ∈ pb L → Finite P.E → IPairing I P L L')
    {L : Buf Loc Val} {P : TPomset Loc Val} {a : A} {L' : Buf Loc Val}
    (hm : (P, a, L') ∈ flushAround pb L) (hf : Finite P.E) : IPairing I P L L' := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAround.1 hm
  exact inv_pairing_seq hI hf (fun hf' => inv_pairing_seq hI hf' (fun _ => IPairing.flush hI L₁ L₂) (h hQ))
    fun _ => IPairing.flush hI L₄ L'

theorem inv_flushAroundCmd_pairing (hI : PairingInv I) {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (h : ∀ {L P L'}, (P, L') ∈ pb L → Finite P.E → IPairing I P L L')
    {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val}
    (hm : (P, L') ∈ flushAroundCmd pb L) (hf : Finite P.E) : IPairing I P L L' := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.1 hm
  exact inv_pairing_seq hI hf (fun hf' => inv_pairing_seq hI hf' (fun _ => IPairing.flush hI L₁ L₂) (h hQ))
    fun _ => IPairing.flush hI L₄ L'

theorem inv_forkJoin_pairing (hI : PairingInv I) {A B C : Type*} (op : A → B → C)
    {S₁ : Set (TPomset Loc Val × A × Buf Loc Val)} {S₂ : Set (TPomset Loc Val × B × Buf Loc Val)}
    (h₁ : ∀ {P a}, (P, a, []) ∈ S₁ → Finite P.E → IPairing I P [] [])
    (h₂ : ∀ {P b}, (P, b, []) ∈ S₂ → Finite P.E → IPairing I P [] [])
    {L : Buf Loc Val} {P : TPomset Loc Val} {c : C} {L' : Buf Loc Val}
    (hm : (P, c, L') ∈ forkJoin op S₁ S₂ L) (hf : Finite P.E) : IPairing I P L L' := by
  obtain ⟨P₁, a, P₂, b, hP₁, hP₂, h⟩ := hm
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact inv_pairing_forkJoin hI hf (h₁ hP₁) (h₂ hP₂)

variable [DecidableEq Loc]

theorem inv_vexp_pairing (hI : PairingInv I) : ∀ (e : VExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {v : Val}
    {L' : Buf Loc Val}, (P, v, L') ∈ e.pb L → Finite P.E → IPairing I P L L'
  | .val _, L, _, _, _, h, _ => by
      cases h
      exact IPairing.single hI (a := Act.skip) (fun h => h) (fun h => h) L
  | .var _, L, _, _, _, h, _ => by
      obtain ⟨_, -, h⟩ := h
      cases h
      exact IPairing.single hI (a := Act.read _ _) (fun h => h) (fun h => h) L
  | .bin op e₁ e₂, _, _, _, _, h, hf =>
      inv_forkJoin_pairing hI op (inv_flushAround_pairing hI (inv_vexp_pairing hI e₁))
        (inv_flushAround_pairing hI (inv_vexp_pairing hI e₂)) h hf

theorem inv_bexp_pairing (hI : PairingInv I) : ∀ (b : BExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {t : Bool}
    {L' : Buf Loc Val}, (P, t, L') ∈ b.pb L → Finite P.E → IPairing I P L L'
  | .lit _, L, _, _, _, h, _ => by
      cases h
      exact IPairing.single hI (a := Act.skip) (fun h => h) (fun h => h) L
  | .not b, _, _, _, _, h, hf => by
      obtain ⟨P, t, L', hP, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact inv_bexp_pairing hI b hP hf
  | .rel r e₁ e₂, _, _, _, _, h, hf =>
      inv_forkJoin_pairing hI r (inv_flushAround_pairing hI (inv_vexp_pairing hI e₁))
        (inv_flushAround_pairing hI (inv_vexp_pairing hI e₂)) h hf
  | .conn op b₁ b₂, _, _, _, _, h, hf =>
      inv_forkJoin_pairing hI op (inv_flushAround_pairing hI (inv_bexp_pairing hI b₁))
        (inv_flushAround_pairing hI (inv_bexp_pairing hI b₂)) h hf

theorem inv_vexp_pt_pairing (hI : PairingInv I) (e : VExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {v : Val}
    {L' : Buf Loc Val} (h : (P, v, L') ∈ e.pt L) (hf : Finite P.E) : IPairing I P L L' :=
  inv_flushAround_pairing hI (inv_vexp_pairing hI e) h hf

theorem inv_bexp_pt_pairing (hI : PairingInv I) (b : BExp Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val} {t : Bool}
    {L' : Buf Loc Val} (h : (P, t, L') ∈ b.pt L) (hf : Finite P.E) : IPairing I P L L' :=
  inv_flushAround_pairing hI (inv_bexp_pairing hI b) h hf

theorem inv_unroll_pairing (hI : PairingInv I) (b : BExp Loc Val) {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hC : ∀ {L P L'}, (P, L') ∈ C L → Finite P.E → IPairing I P L L') :
    ∀ (n : ℕ) {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val},
      (P, L') ∈ unrollTso b C n L → Finite P.E → IPairing I P L L'
  | 0, _, _, _, h, hf => inv_bexp_pt_pairing hI b h hf
  | n + 1, _, _, _, h, hf => by
      obtain ⟨P₀, L₀, PN, LN, hP₀, hPN, h⟩ := h
      obtain ⟨PB, LB, PK, LK, hPB, hPK, h₀⟩ := hP₀
      simp only [Prod.mk.injEq] at h h₀
      obtain ⟨rfl, rfl⟩ := h₀
      obtain ⟨rfl, rfl⟩ := h
      exact inv_pairing_seq hI hf (fun hf' => inv_pairing_seq hI hf' (inv_bexp_pt_pairing hI b hPB) (hC hPK))
        (inv_unroll_pairing hI b hC n hPN)

theorem inv_cmd_pairing (hI : PairingInv I) : ∀ (c : Cmd Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val}, (P, L') ∈ c.pb L → Finite P.E → IPairing I P L L'
  | .skip, L, _, _, h, _ => by
      cases h
      exact IPairing.single hI (a := Act.skip) (fun h => h) (fun h => h) L
  | .assign x e, _, _, _, h, hf => by
      obtain ⟨P, v, L', hP, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact inv_pairing_seq hI hf (inv_flushAround_pairing hI (inv_vexp_pairing hI e) hP)
        fun _ => IPairing.bufWrite hI x v L'
  | .seq c₁ c₂, _, _, _, h, hf => by
      obtain ⟨P₁, L₁, P₂, L₂, hP₁, hP₂, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact inv_pairing_seq hI hf (inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c₁) hP₁)
        (inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c₂) hP₂)
  | .par c₁ c₂, _, _, _, h, hf => by
      obtain ⟨P₁, P₂, hP₁, hP₂, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact inv_pairing_forkJoin hI hf (inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c₁) hP₁)
        (inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c₂) hP₂)
  | .ite b c₁ c₂, _, _, _, h, hf => by
      rcases h with ⟨PB, LB, PC, LC, hPB, hPC, h⟩ | ⟨PB, LB, PC, LC, hPB, hPC, h⟩ <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact inv_pairing_seq hI hf (inv_bexp_pt_pairing hI b hPB) (inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c₁) hPC)
      · exact inv_pairing_seq hI hf (inv_bexp_pt_pairing hI b hPB) (inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c₂) hPC)
  | .whileDo b c, _, _, _, h, hf => by
      rcases h with h | h
      · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
        exact inv_unroll_pairing hI b (inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c)) n h hf
      · exact absurd hf (not_finite_unrollOmega b h)

theorem inv_cmd_pt_pairing (hI : PairingInv I) (c : Cmd Loc Val) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val} (h : (P, L') ∈ c.pt L) (hf : Finite P.E) : IPairing I P L L' :=
  inv_flushAroundCmd_pairing hI (inv_cmd_pairing hI c) h hf


/-- A finite `P ∈ P_TSO(p)` has a closed pairing satisfying `I`. -/
theorem inv_ptso (hI : PairingInv I) (p : Cmd Loc Val) {P : TPomset Loc Val} (h : P ∈ p.ptso)
    (hf : Finite P.E) : IPairing I P [] [] :=
  inv_cmd_pt_pairing hI p h hf

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
