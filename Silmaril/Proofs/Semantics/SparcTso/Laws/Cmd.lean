module

public import Silmaril.Proofs.Semantics.SparcTso.Laws.Basic

/-!
# SPARC TSO laws of parallel programming (§3.3.1), up to isomorphism
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Laws

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem pt_eq (c : Cmd Loc Val) : c.pt = flushAroundCmd c.pb := rfl

theorem absorbing_pt (c : Cmd Loc Val) : Absorbing c.pt := absorbing_flushAroundCmd c.pb

theorem pb_seq (c₁ c₂ : Cmd Loc Val) : (Cmd.seq c₁ c₂).pb = kcomp c₁.pt c₂.pt := by
  funext L; simp [Cmd.pb, kcomp, Cmd.pt]

theorem pb_ite (b : BExp Loc Val) (c₁ c₂ : Cmd Loc Val) :
    (Cmd.ite b c₁ c₂).pb = fun L => kcomp (b.ptAt true) c₁.pt L ∪ kcomp (b.ptAt false) c₂.pt L := by
  funext L; simp [Cmd.pb, kcomp, Cmd.pt]

/-- `P_B` of `b` restricted to the value `t`. -/
def pbAt (b : BExp Loc Val) (t : Bool) (L : Buf Loc Val) : Set (TPomset Loc Val × Buf Loc Val) :=
  {q | (q.1, t, q.2) ∈ b.pb L}

theorem ptAt_eq (b : BExp Loc Val) (t : Bool) : b.ptAt t = flushAroundCmd (pbAt b t) := by
  funext L; ext ⟨P, L'⟩
  show (P, t, L') ∈ flushAround b.pb L ↔ _
  rw [mem_flushAround, mem_flushAroundCmd]
  rfl

theorem absorbing_ptAt (b : BExp Loc Val) (t : Bool) : Absorbing (b.ptAt t) := by
  rw [ptAt_eq]; exact absorbing_flushAroundCmd _

/-- `P_T(c₁;c₂) ≈ P_T(c₁) ⊳ P_T(c₂)`. -/
theorem pt_seq (c₁ c₂ : Cmd Loc Val) : KEquiv (Cmd.seq c₁ c₂).pt (kcomp c₁.pt c₂.pt) := by
  rw [pt_eq, pb_seq]
  exact flushAroundCmd_of_absorbing (absorbing_kcomp (absorbing_pt c₁) (absorbing_pt c₂))

/-- `(c₁;c₂);c₃ ≡ c₁;(c₂;c₃)`. -/
theorem seq_assoc (c₁ c₂ c₃ : Cmd Loc Val) :
    KEquiv (Cmd.seq (Cmd.seq c₁ c₂) c₃).pt (Cmd.seq c₁ (Cmd.seq c₂ c₃)).pt := by
  rw [pt_eq, pt_eq, pb_seq, pb_seq]
  refine flushAroundCmd_congr ?_
  refine kequiv_trans (kcomp_congr (pt_seq c₁ c₂) (kequiv_refl _)) ?_
  refine kequiv_trans (kcomp_assoc _ _ _) ?_
  exact kcomp_congr (kequiv_refl _) (kequiv_symm (pt_seq c₂ c₃))

/-- `(if b then c₁ else c₂);c₃ ≡ if b then c₁;c₃ else c₂;c₃`. -/
theorem ite_seq (b : BExp Loc Val) (c₁ c₂ c₃ : Cmd Loc Val) :
    KEquiv (Cmd.seq (Cmd.ite b c₁ c₂) c₃).pt (Cmd.ite b (Cmd.seq c₁ c₃) (Cmd.seq c₂ c₃)).pt := by
  rw [pt_eq, pt_eq, pb_seq, pb_ite]
  refine flushAroundCmd_congr ?_
  have hite : KEquiv (Cmd.ite b c₁ c₂).pt
      (fun L => kcomp (b.ptAt true) c₁.pt L ∪ kcomp (b.ptAt false) c₂.pt L) := by
    rw [pt_eq, pb_ite]
    exact flushAroundCmd_of_absorbing (absorbing_union
      (absorbing_kcomp (absorbing_ptAt b true) (absorbing_pt c₁))
      (absorbing_kcomp (absorbing_ptAt b false) (absorbing_pt c₂)))
  refine kequiv_trans (kcomp_congr hite (kequiv_refl _)) ?_
  rw [kcomp_union_left]
  exact kequiv_union
    (kequiv_trans (kcomp_assoc _ _ _) (kcomp_congr (kequiv_refl _) (kequiv_symm (pt_seq c₁ c₃))))
    (kequiv_trans (kcomp_assoc _ _ _) (kcomp_congr (kequiv_refl _) (kequiv_symm (pt_seq c₂ c₃))))

/-! ## Parallel composition -/

/-- `[] ; ([] ; X) ; [] ≅ X`. -/
noncomputable def flushNil (X : TPomset Loc Val) :
    Iso (seq (seq (Buf.pomset []) (seq (Buf.pomset []) X)) (Buf.pomset [])) X :=
  (flushNothing _).trans ((seqCongr Buf.pomsetNil (Iso.refl X)).trans (emptySeq X))

theorem mem_pt_par_nil {c₁ c₂ : Cmd Loc Val} {P : TPomset Loc Val} :
    (P, []) ∈ (Cmd.par c₁ c₂).pt [] ↔ ∃ P₁ P₂, (P₁, []) ∈ c₁.pt [] ∧ (P₂, []) ∈ c₂.pt [] ∧
      P = seq (seq (Buf.pomset []) (seq (Buf.pomset []) (par P₁ P₂))) (Buf.pomset []) := by
  rw [pt_eq, mem_flushAroundCmd]
  constructor
  · rintro ⟨L₁, L₂, Q, L₃, L₄, hL, ⟨P₁, P₂, h₁, h₂, hq⟩, hL₃, rfl⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hL.symm
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hL₃.symm
    exact ⟨P₁, P₂, h₁, h₂, rfl⟩
  · rintro ⟨P₁, P₂, h₁, h₂, rfl⟩
    exact ⟨[], [], _, [], [], rfl, ⟨P₁, P₂, h₁, h₂, rfl⟩, rfl, rfl⟩

theorem pb_par_comm (c₁ c₂ : Cmd Loc Val) : KEquiv (Cmd.par c₁ c₂).pb (Cmd.par c₂ c₁).pb := by
  have key : ∀ (d₁ d₂ : Cmd Loc Val) L, SetSim ((Cmd.par d₁ d₂).pb L) ((Cmd.par d₂ d₁).pb L) := by
    rintro d₁ d₂ L _ ⟨P₁, P₂, h₁, h₂, rfl⟩
    exact ⟨_, ⟨P₂, P₁, h₂, h₁, rfl⟩, ⟨seqCongr (Iso.refl _) (parComm P₁ P₂)⟩, rfl⟩
  exact fun L => ⟨key c₁ c₂ L, key c₂ c₁ L⟩

/-- `c₁ ∥ c₂ ≡ c₂ ∥ c₁`. -/
theorem par_comm (c₁ c₂ : Cmd Loc Val) : KEquiv (Cmd.par c₁ c₂).pt (Cmd.par c₂ c₁).pt :=
  flushAroundCmd_congr (pb_par_comm c₁ c₂)

theorem pb_par_assoc (c₁ c₂ c₃ : Cmd Loc Val) :
    KEquiv (Cmd.par (Cmd.par c₁ c₂) c₃).pb (Cmd.par c₁ (Cmd.par c₂ c₃)).pb := by
  intro L
  constructor
  · rintro _ ⟨P₁₂, P₃, h₁₂, h₃, rfl⟩
    obtain ⟨P₁, P₂, h₁, h₂, rfl⟩ := mem_pt_par_nil.mp h₁₂
    refine ⟨_, ⟨P₁, _, h₁, mem_pt_par_nil.mpr ⟨P₂, P₃, h₂, h₃, rfl⟩, rfl⟩, ⟨?_⟩, rfl⟩
    exact seqCongr (Iso.refl _) ((parCongr (flushNil _) (Iso.refl _)).trans
      ((parAssoc P₁ P₂ P₃).trans (parCongr (Iso.refl _) (flushNil _).symm)))
  · rintro _ ⟨P₁, P₂₃, h₁, h₂₃, rfl⟩
    obtain ⟨P₂, P₃, h₂, h₃, rfl⟩ := mem_pt_par_nil.mp h₂₃
    refine ⟨_, ⟨_, P₃, mem_pt_par_nil.mpr ⟨P₁, P₂, h₁, h₂, rfl⟩, h₃, rfl⟩, ⟨?_⟩, rfl⟩
    exact seqCongr (Iso.refl _) ((parCongr (Iso.refl _) (flushNil _)).trans
      ((parAssoc P₁ P₂ P₃).symm.trans (parCongr (flushNil _).symm (Iso.refl _))))

/-- `(c₁ ∥ c₂) ∥ c₃ ≡ c₁ ∥ (c₂ ∥ c₃)`. -/
theorem par_assoc (c₁ c₂ c₃ : Cmd Loc Val) :
    KEquiv (Cmd.par (Cmd.par c₁ c₂) c₃).pt (Cmd.par c₁ (Cmd.par c₂ c₃)).pt :=
  flushAroundCmd_congr (pb_par_assoc c₁ c₂ c₃)

/-! ## `skip` is not a unit for `∥` -/

/-- `x := v` from an empty buffer may end with `x := v` still buffered. -/
theorem assign_buffered (x : Loc) (v : Val) :
    ∃ P, (P, [(x, v)]) ∈ (Cmd.assign x (.val v)).pt [] :=
  ⟨_, mem_flushAroundCmd.mpr ⟨[], [], _, [(x, v)], [], rfl,
    ⟨_, v, [], mem_flushAround.mpr ⟨[], [], _, [], [], rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩⟩

/-- Every `P_T` triple of a parallel composition ends with an empty buffer. -/
theorem pt_par_buf {c₁ c₂ : Cmd Loc Val} {L : Buf Loc Val} {q : TPomset Loc Val × Buf Loc Val}
    (h : q ∈ (Cmd.par c₁ c₂).pt L) : q.2 = [] := by
  obtain ⟨P, L'⟩ := q
  obtain ⟨L₁, L₂, Q, L₃, L₄, -, hpb, hL₃, -⟩ := mem_flushAroundCmd.mp h
  have := Cmd.par_pb_buf c₁ c₂ hpb
  simp only at this
  subst this
  exact (List.append_eq_nil_iff.mp hL₃.symm).2

theorem not_setSim_skip_par (x : Loc) (v : Val) :
    ¬ SetSim ((Cmd.assign x (.val v)).pt []) ((Cmd.par .skip (Cmd.assign x (.val v))).pt []) := by
  intro h
  obtain ⟨P, hP⟩ := assign_buffered x v
  obtain ⟨q, hq, -, he⟩ := h _ hP
  rw [pt_par_buf hq] at he
  simp at he

theorem not_setSimSkip_skip_par (x : Loc) (v : Val) :
    ¬ SetSimSkip ((Cmd.assign x (.val v)).pt [])
      ((Cmd.par .skip (Cmd.assign x (.val v))).pt []) := by
  intro h
  obtain ⟨P, hP⟩ := assign_buffered x v
  obtain ⟨q, hq, -, he⟩ := h _ hP
  rw [pt_par_buf hq] at he
  simp at he

end Silmaril.Proofs.Semantics.SparcTso.Laws
