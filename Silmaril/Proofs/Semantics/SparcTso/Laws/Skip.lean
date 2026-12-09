module

public import Silmaril.Proofs.Semantics.SparcTso.Laws.Cmd
public import Silmaril.Proofs.Semantics.SparcTso.ProgramOrder.SkipCalc

/-!
# SPARC TSO: `skip` unit laws (§3.3.1)

`skip;c ≡ c ≡ c;skip` holds up to `δ`-identification (`CmdEquivSkip`), and fails
up to isomorphism alone (`skip;skip` versus `skip`).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Laws

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.Proofs.Semantics.SparcTso.ProgramOrder

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## Denotations are non-empty -/

theorem nonempty_seq_left {P Q : TPomset Loc Val} (h : Nonempty P.E) : Nonempty (seq P Q).E :=
  let ⟨p⟩ := h; ⟨⟨.inl p, Or.inl rfl⟩⟩

theorem nonempty_seq_right {P Q : TPomset Loc Val} (hP : Finite P.E) (h : Nonempty Q.E) :
    Nonempty (seq P Q).E :=
  let ⟨q⟩ := h; ⟨⟨.inr q, Or.inr hP⟩⟩

theorem nonempty_flushAround {A : Type*} {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    (hpb : ∀ L q, q ∈ pb L → Nonempty q.1.E) {L : Buf Loc Val} {P : TPomset Loc Val} {a : A}
    {L' : Buf Loc Val} (h : (P, a, L') ∈ flushAround pb L) : Nonempty P.E := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, -, hQ, -, rfl⟩ := mem_flushAround.mp h
  exact nonempty_seq_left (nonempty_seq_right inferInstance (hpb L₂ _ hQ))

theorem nonempty_flushAroundCmd {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hpb : ∀ L q, q ∈ pb L → Nonempty q.1.E) {L : Buf Loc Val} {P : TPomset Loc Val}
    {L' : Buf Loc Val} (h : (P, L') ∈ flushAroundCmd pb L) : Nonempty P.E := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, -, hQ, -, rfl⟩ := mem_flushAroundCmd.mp h
  exact nonempty_seq_left (nonempty_seq_right inferInstance (hpb L₂ _ hQ))

variable [DecidableEq Loc]

theorem vexp_pb_nonempty : ∀ (e : VExp Loc Val) L q, q ∈ e.pb L → Nonempty q.1.E
  | .val _, _, _, rfl => ⟨PUnit.unit⟩
  | .var _, _, _, ⟨_, _, rfl⟩ => ⟨PUnit.unit⟩
  | .bin _ e₁ _, _, _, ⟨P₁, _, _, _, h₁, _, rfl⟩ =>
      let ⟨p⟩ := nonempty_flushAround (vexp_pb_nonempty e₁) h₁
      nonempty_seq_right inferInstance ⟨.inl p⟩

theorem bexp_pb_nonempty : ∀ (b : BExp Loc Val) L q, q ∈ b.pb L → Nonempty q.1.E
  | .lit _, _, _, rfl => ⟨PUnit.unit⟩
  | .not b, L, _, ⟨P, t, L', h, rfl⟩ => bexp_pb_nonempty b L (P, t, L') h
  | .rel _ e₁ _, _, _, ⟨P₁, _, _, _, h₁, _, rfl⟩ =>
      let ⟨p⟩ := nonempty_flushAround (vexp_pb_nonempty e₁) h₁
      nonempty_seq_right inferInstance ⟨.inl p⟩
  | .conn _ b₁ _, _, _, ⟨P₁, _, _, _, h₁, _, rfl⟩ =>
      let ⟨p⟩ := nonempty_flushAround (bexp_pb_nonempty b₁) h₁
      nonempty_seq_right inferInstance ⟨.inl p⟩

theorem ptAt_nonempty (b : BExp Loc Val) (t : Bool) {L : Buf Loc Val} {q}
    (h : q ∈ b.ptAt t L) : Nonempty q.1.E :=
  nonempty_flushAround (bexp_pb_nonempty b) h

theorem cmd_pb_nonempty : ∀ (c : Cmd Loc Val) L q, q ∈ c.pb L → Nonempty q.1.E
  | .skip, _, _, rfl => ⟨PUnit.unit⟩
  | .assign _ e, _, _, ⟨_, _, _, h, rfl⟩ =>
      nonempty_seq_left (nonempty_flushAround (vexp_pb_nonempty e) h)
  | .seq c₁ _, _, _, ⟨_, _, _, _, h, _, rfl⟩ =>
      nonempty_seq_left (nonempty_flushAroundCmd (cmd_pb_nonempty c₁) h)
  | .par c₁ _, _, _, ⟨_, _, h₁, _, rfl⟩ =>
      let ⟨p⟩ := nonempty_flushAroundCmd (cmd_pb_nonempty c₁) h₁
      nonempty_seq_right inferInstance ⟨.inl p⟩
  | .ite b _ _, _, _, h => by
      rcases h with ⟨_, _, _, _, h, _, rfl⟩ | ⟨_, _, _, _, h, _, rfl⟩
      · exact nonempty_seq_left (ptAt_nonempty b true h)
      · exact nonempty_seq_left (ptAt_nonempty b false h)
  | .whileDo b c, L, q, h => by
      rcases h with h | ⟨Ls, Ls', B, K, -, hB, -, rfl⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
        induction n generalizing L q with
        | zero => exact ptAt_nonempty b false hn
        | succ n _ =>
            obtain ⟨P, a, _, _, ⟨_, _, _, _, hT, _, he⟩, _, rfl⟩ := hn
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, -⟩ := he
            exact nonempty_seq_left (nonempty_seq_left (ptAt_nonempty b true hT))
      · obtain ⟨p⟩ := nonempty_seq_left (Q := K 0) (ptAt_nonempty b true (hB 0))
        exact ⟨⟨⟨0, p⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

theorem cmd_pt_nonempty (c : Cmd Loc Val) {L : Buf Loc Val} {q} (h : q ∈ c.pt L) :
    Nonempty q.1.E :=
  nonempty_flushAroundCmd (cmd_pb_nonempty c) h

/-! ## The pomsets of `skip` -/

theorem mem_pt_skip {L L' : Buf Loc Val} {X : TPomset Loc Val} :
    (X, L') ∈ (Cmd.skip : Cmd Loc Val).pt L ↔ ∃ A B, L = A ++ B ++ L' ∧
      X = seq (seq (Buf.pomset A) (single .skip)) (Buf.pomset B) := by
  rw [pt_eq, mem_flushAroundCmd]
  constructor
  · rintro ⟨A, L₂, Q, L₃, B, rfl, hQ, rfl, rfl⟩
    simp only [Cmd.pb, Set.mem_singleton_iff, Prod.mk.injEq] at hQ
    obtain ⟨rfl, hL⟩ := hQ
    subst hL
    exact ⟨A, B, (List.append_assoc ..).symm, rfl⟩
  · rintro ⟨A, B, rfl, rfl⟩
    exact ⟨A, B ++ L', _, _, B, List.append_assoc .., rfl, rfl, rfl⟩

omit [DecidableEq Loc] in
/-- Deleting the `δ` of `A;{δ};B` leaves `A ++ B`. -/
theorem deletesSkips_skipPomset (A B : Buf Loc Val) :
    DeletesSkips (seq (seq (Buf.pomset A) (single .skip)) (Buf.pomset B)) (Buf.pomset (A ++ B)) :=
  deletesSkips_iso_right
    (deletesSkips_seq (deletesSkips_seq (deletesSkips_refl _) deletesSkips_single_skip)
      (deletesSkips_refl _))
    ((seqCongr (seqEmpty _) (Iso.refl _)).trans (seqBufPomset A B))

/-! ## `skip;c ≡ c` and `c;skip ≡ c` up to `δ`-identification -/

theorem skip_seq_sim (c : Cmd Loc Val) (L : Buf Loc Val) :
    SetSimSkip ((Cmd.seq .skip c).pt L) (c.pt L) := by
  intro p hp
  obtain ⟨p₀, hp₀, ⟨e₀⟩, hb₀⟩ := (pt_seq .skip c L).1 p hp
  obtain ⟨X, a, Q, b, hX, hQ, rfl⟩ := hp₀
  obtain ⟨A, B, rfl, rfl⟩ := mem_pt_skip.mp hX
  have hsplit : (seq (Buf.pomset (A ++ B)) Q, b) ∈ kcomp Buf.split c.pt (A ++ B ++ a) :=
    ⟨_, a, Q, b, Buf.split_iff.mpr ⟨A ++ B, rfl, rfl⟩, hQ, rfl⟩
  obtain ⟨q, hq, ⟨e₁⟩, hb₁⟩ := ((absorbing_pt c).1 _).1 _ hsplit
  refine ⟨q, hq, skipEquiv_of_deletesSkips ?_ (cmd_pt_nonempty c hq), hb₀.trans hb₁⟩
  exact deletesSkips_iso_left e₀.symm (deletesSkips_iso_right
    (deletesSkips_seq (deletesSkips_skipPomset A B) (deletesSkips_refl Q)) e₁)

theorem seq_skip_sim (c : Cmd Loc Val) (L : Buf Loc Val) :
    SetSimSkip ((Cmd.seq c .skip).pt L) (c.pt L) := by
  intro p hp
  obtain ⟨p₀, hp₀, ⟨e₀⟩, hb₀⟩ := (pt_seq c .skip L).1 p hp
  obtain ⟨Q, a, X, b, hQ, hX, rfl⟩ := hp₀
  obtain ⟨A, B, rfl, rfl⟩ := mem_pt_skip.mp hX
  have hsplit : (seq Q (Buf.pomset (A ++ B)), b) ∈ kcomp c.pt Buf.split L :=
    ⟨Q, _, _, b, hQ, Buf.split_iff.mpr ⟨A ++ B, rfl, rfl⟩, rfl⟩
  obtain ⟨q, hq, ⟨e₁⟩, hb₁⟩ := ((absorbing_pt c).2 _).1 _ hsplit
  refine ⟨q, hq, skipEquiv_of_deletesSkips ?_ (cmd_pt_nonempty c hq), hb₀.trans hb₁⟩
  exact deletesSkips_iso_left e₀.symm (deletesSkips_iso_right
    (deletesSkips_seq (deletesSkips_refl Q) (deletesSkips_skipPomset A B)) e₁)

/-- `[] ; {δ} ; []` is a `skip` pomset from any buffer, which it leaves unchanged. -/
theorem skip_mem_pt (L : Buf Loc Val) :
    (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset []), L) ∈ (Cmd.skip : Cmd Loc Val).pt L :=
  mem_pt_skip.mpr ⟨[], [], rfl, rfl⟩

/-- `[] ++ [] ≅ ∅`. -/
noncomputable def bufNilNil : Iso (Buf.pomset (([] : Buf Loc Val) ++ [])) empty :=
  Buf.pomsetNil

theorem sim_skip_seq (c : Cmd Loc Val) (L : Buf Loc Val) :
    SetSimSkip (c.pt L) ((Cmd.seq .skip c).pt L) := by
  rintro ⟨Q, b⟩ hq
  have hp₀ : (seq (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])) Q, b) ∈
      kcomp Cmd.skip.pt c.pt L := ⟨_, L, Q, b, skip_mem_pt L, hq, rfl⟩
  obtain ⟨p, hp, ⟨e⟩, hb⟩ := (pt_seq .skip c L).2 _ hp₀
  refine ⟨p, hp, skipEquiv_symm (skipEquiv_of_deletesSkips ?_ (cmd_pt_nonempty c hq)), hb⟩
  refine deletesSkips_iso_left e (deletesSkips_iso_right
    (deletesSkips_seq (deletesSkips_skipPomset [] []) (deletesSkips_refl Q)) ?_)
  exact (seqCongr bufNilNil (Iso.refl Q)).trans (emptySeq Q)

theorem sim_seq_skip (c : Cmd Loc Val) (L : Buf Loc Val) :
    SetSimSkip (c.pt L) ((Cmd.seq c .skip).pt L) := by
  rintro ⟨Q, b⟩ hq
  have hp₀ : (seq Q (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])), b) ∈
      kcomp c.pt Cmd.skip.pt L := ⟨Q, b, _, b, hq, skip_mem_pt b, rfl⟩
  obtain ⟨p, hp, ⟨e⟩, hb⟩ := (pt_seq c .skip L).2 _ hp₀
  refine ⟨p, hp, skipEquiv_symm (skipEquiv_of_deletesSkips ?_ (cmd_pt_nonempty c hq)), hb⟩
  refine deletesSkips_iso_left e (deletesSkips_iso_right
    (deletesSkips_seq (deletesSkips_refl Q) (deletesSkips_skipPomset [] [])) ?_)
  exact (seqCongr (Iso.refl Q) bufNilNil).trans (seqEmpty Q)

/-! ## The unit laws fail up to isomorphism alone -/

theorem not_setSim_skip_skip :
    ¬ SetSim ((Cmd.seq .skip .skip : Cmd Loc Val).pt []) ((Cmd.skip : Cmd Loc Val).pt []) := by
  intro h
  set X : TPomset Loc Val := seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])
  have hp₀ : (seq X X, []) ∈ kcomp Cmd.skip.pt (Cmd.skip : Cmd Loc Val).pt [] :=
    ⟨X, [], X, [], skip_mem_pt [], skip_mem_pt [], rfl⟩
  obtain ⟨p, hp, ⟨e⟩, -⟩ := (pt_seq .skip .skip []).2 _ hp₀
  obtain ⟨⟨Y, L'⟩, hq, ⟨f⟩, -⟩ := h p hp
  obtain ⟨A, B, hL, rfl⟩ := mem_pt_skip.mp hq
  obtain ⟨hAB, -⟩ := List.append_eq_nil_iff.mp hL.symm
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hAB
  -- `X ≅ {δ}` has one event while `X;X` has two.
  have g : Iso (seq X X) (single (Act.skip : Act Loc Val)) :=
    (e.trans f).trans (flushNothing (single (Act.skip : Act Loc Val)))
  obtain ⟨x⟩ : Nonempty X.E := nonempty_seq_left (nonempty_seq_right inferInstance ⟨PUnit.unit⟩)
  have hX : Finite X.E := (finite_iff_of_iso (flushNothing (single .skip))).2 (inferInstanceAs (Finite PUnit))
  have := g.toEquiv.injective (a₁ := ⟨.inl x, Or.inl rfl⟩) (a₂ := ⟨.inr x, Or.inr hX⟩) rfl
  exact Sum.inl_ne_inr (congrArg Subtype.val this)

end Silmaril.Proofs.Semantics.SparcTso.Laws
