module

public import Silmaril.Proofs.Semantics.SparcTso.Laws.Skip

/-!
# SPARC TSO: the `while` unfolding law (§3.3.1)

`while b do c ≡ if b then (c; while b do c) else skip`, up to `δ`-identification.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Laws

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.Proofs.Semantics.SparcTso.ProgramOrder

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## Mixing isomorphism and `δ`-identification -/

section Mix

variable {B : Type*}

theorem skipEquiv_iso_left {P P' Q : TPomset Loc Val} (e : Iso P P') (h : SkipEquiv P Q) :
    SkipEquiv P' Q := by
  obtain ⟨R, hR, h₁, h₂⟩ := h
  exact ⟨R, hR, deletesSkips_iso_left e h₁, h₂⟩

theorem skipEquiv_iso_right {P Q Q' : TPomset Loc Val} (h : SkipEquiv P Q) (e : Iso Q Q') :
    SkipEquiv P Q' := by
  obtain ⟨R, hR, h₁, h₂⟩ := h
  exact ⟨R, hR, h₁, deletesSkips_iso_left e h₂⟩

theorem setSimSkip_of_setSim {S T : Set (TPomset Loc Val × B)} (h : SetSim S T)
    (hT : ∀ q ∈ T, Nonempty q.1.E) : SetSimSkip S T := by
  intro p hp
  obtain ⟨q, hq, ⟨e⟩, he⟩ := h p hp
  exact ⟨q, hq, skipEquiv_of_iso ((nonempty_iso_iff e).2 (hT q hq)) e, he⟩
where
  nonempty_iso_iff {P Q : TPomset Loc Val} (e : Iso P Q) : Nonempty P.E ↔ Nonempty Q.E :=
    ⟨fun ⟨p⟩ => ⟨e.toEquiv p⟩, fun ⟨q⟩ => ⟨e.toEquiv.symm q⟩⟩

theorem setSim_trans_skip {S T U : Set (TPomset Loc Val × B)} (h₁ : SetSim S T)
    (h₂ : SetSimSkip T U) : SetSimSkip S U := by
  intro p hp
  obtain ⟨q, hq, ⟨e⟩, he⟩ := h₁ p hp
  obtain ⟨r, hr, hs, hf⟩ := h₂ q hq
  exact ⟨r, hr, skipEquiv_iso_left e.symm hs, he.trans hf⟩

theorem skip_trans_setSim {S T U : Set (TPomset Loc Val × B)} (h₁ : SetSimSkip S T)
    (h₂ : SetSim T U) : SetSimSkip S U := by
  intro p hp
  obtain ⟨q, hq, hs, he⟩ := h₁ p hp
  obtain ⟨r, hr, ⟨e⟩, hf⟩ := h₂ q hq
  exact ⟨r, hr, skipEquiv_iso_right hs e, he.trans hf⟩

theorem setSimSkip_union {S S' T T' : Set (TPomset Loc Val × B)} (h : SetSimSkip S T)
    (h' : SetSimSkip S' T') : SetSimSkip (S ∪ S') (T ∪ T') := by
  rintro p (hp | hp)
  · obtain ⟨q, hq, e, he⟩ := h p hp
    exact ⟨q, Or.inl hq, e, he⟩
  · obtain ⟨q, hq, e, he⟩ := h' p hp
    exact ⟨q, Or.inr hq, e, he⟩

theorem setSimSkip_refl {S : Set (TPomset Loc Val × B)} (hS : ∀ q ∈ S, Nonempty q.1.E) :
    SetSimSkip S S :=
  setSimSkip_of_setSim (setSim_refl S) hS

end Mix

/-! ## More flushing algebra -/

theorem flushAroundCmd_union (f g : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) :
    flushAroundCmd (fun L => f L ∪ g L) =
      fun L => flushAroundCmd f L ∪ flushAroundCmd g L := by
  rw [flushAroundCmd_eq, kcomp_union_right, kcomp_union_left]; rfl

theorem flushAroundCmd_kcomp_split (Z : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) :
    KEquiv (flushAroundCmd (kcomp Z Buf.split)) (flushAroundCmd Z) := by
  rw [flushAroundCmd_eq, flushAroundCmd_eq]
  refine kequiv_trans (kcomp_congr (kequiv_symm (kcomp_assoc _ _ _)) (kequiv_refl _)) ?_
  refine kequiv_trans (kcomp_assoc _ _ _) ?_
  exact kcomp_congr (kequiv_refl _) split_split_k

/-! ## `f;skip ≈ f` up to `δ` for flush-absorbing, non-empty `f` -/

variable [DecidableEq Loc]

theorem kcomp_skip_sim (f : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (hf : KEquiv (kcomp f Buf.split) f) (hne : ∀ L q, q ∈ f L → Nonempty q.1.E)
    (L : Buf Loc Val) : SetSimSkip (kcomp f Cmd.skip.pt L) (f L) := by
  rintro _ ⟨Q, a, X, b, hQ, hX, rfl⟩
  obtain ⟨A, B, rfl, rfl⟩ := mem_pt_skip.mp hX
  have hsplit : (seq Q (Buf.pomset (A ++ B)), b) ∈ kcomp f Buf.split L :=
    ⟨Q, _, _, b, hQ, Buf.split_iff.mpr ⟨A ++ B, rfl, rfl⟩, rfl⟩
  obtain ⟨q, hq, ⟨e₁⟩, hb₁⟩ := (hf L).1 _ hsplit
  exact ⟨q, hq, skipEquiv_of_deletesSkips (deletesSkips_iso_right
    (deletesSkips_seq (deletesSkips_refl Q) (deletesSkips_skipPomset A B)) e₁) (hne L q hq), hb₁⟩

theorem sim_kcomp_skip (f : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (hne : ∀ L q, q ∈ f L → Nonempty q.1.E) (L : Buf Loc Val) :
    SetSimSkip (f L) (kcomp f Cmd.skip.pt L) := by
  rintro ⟨Q, b⟩ hq
  refine ⟨_, ⟨Q, b, _, b, hq, skip_mem_pt b, rfl⟩, skipEquiv_symm
    (skipEquiv_of_deletesSkips ?_ (hne L _ hq)), rfl⟩
  exact deletesSkips_iso_right
    (deletesSkips_seq (deletesSkips_refl Q) (deletesSkips_skipPomset [] []))
    ((seqCongr (Iso.refl Q) bufNilNil).trans (seqEmpty Q))

/-! ## Unfolding `P_B(while b do c)` -/

section Unfold

variable (b : BExp Loc Val) (c : Cmd Loc Val)

/-- `F ∪ T ⊳ P_T(c) ⊳ P_B(while b do c)`. -/
def unfoldOnce : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val) :=
  fun L => b.ptAt false L ∪ kcomp (b.ptAt true) (kcomp c.pt (Cmd.whileDo b c).pb) L

theorem pb_while (L : Buf Loc Val) :
    (Cmd.whileDo b c).pb L = (⋃ n, unrollTso b c.pt n L) ∪ unrollOmegaTso b c.pt L := rfl

/-- One step of the ω-unrolling: peel off the first iteration. -/
theorem omega_unfold_sim (L : Buf Loc Val) :
    SetSim (unrollOmegaTso b c.pt L)
      (kcomp (b.ptAt true) (kcomp c.pt (unrollOmegaTso b c.pt)) L) := by
  rintro _ ⟨Ls, Ls', B, K, h0, hB, hK, rfl⟩
  subst h0
  refine ⟨(seq (B 0) (seq (K 0) (omegaSeq fun n => seq (B (n + 1)) (K (n + 1)))), []),
    ⟨B 0, Ls' 0, _, [], hB 0, ⟨K 0, Ls 1, _, [], hK 0,
      ⟨fun n => Ls (n + 1), fun n => Ls' (n + 1), fun n => B (n + 1), fun n => K (n + 1), rfl,
        fun n => hB (n + 1), fun n => hK (n + 1), rfl⟩, rfl⟩, rfl⟩, ⟨?_⟩, rfl⟩
  exact (omegaSeqUnfold _).trans (seqAssoc _ _ _)

theorem omega_fold_sim (L : Buf Loc Val) :
    SetSim (kcomp (b.ptAt true) (kcomp c.pt (unrollOmegaTso b c.pt)) L)
      (unrollOmegaTso b c.pt L) := by
  rintro _ ⟨B₀, L', X, b₁, hB₀, hX, rfl⟩
  obtain ⟨K₀, L₁, R, b₂, hK₀, ⟨Ls, Ls', B, K, h0, hB, hK, he⟩, he₂⟩ := hX
  simp only [Prod.mk.injEq] at he he₂
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := he₂
  subst h0
  refine ⟨_, ⟨fun | 0 => L | n + 1 => Ls n, fun | 0 => L' | n + 1 => Ls' n,
      fun | 0 => B₀ | n + 1 => B n, fun | 0 => K₀ | n + 1 => K n, rfl,
      fun | 0 => hB₀ | n + 1 => hB n, fun | 0 => hK₀ | n + 1 => hK n, rfl⟩, ⟨?_⟩, rfl⟩
  exact ((seqAssoc _ _ _).symm.trans (omegaSeqUnfold
    (fun n => seq ((fun | 0 => B₀ | n + 1 => B n : ℕ → TPomset Loc Val) n)
      ((fun | 0 => K₀ | n + 1 => K n : ℕ → TPomset Loc Val) n))).symm)

theorem unroll_succ_sim (n : ℕ) (L : Buf Loc Val) :
    SetEquiv (unrollTso b c.pt (n + 1) L)
      (kcomp (b.ptAt true) (kcomp c.pt (unrollTso b c.pt n)) L) :=
  bind_assoc _ _ _

omit [DecidableEq Loc] in
theorem kcomp_mono {B : Type*} (h : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    {f g : Buf Loc Val → Set (TPomset Loc Val × B)} (hfg : ∀ L', f L' ⊆ g L') (L : Buf Loc Val) :
    kcomp h f L ⊆ kcomp h g L := by
  rintro _ ⟨P, a, P', b, hP, hP', rfl⟩
  exact ⟨P, a, P', b, hP, hfg a hP', rfl⟩

theorem pb_while_unfold : KEquiv (Cmd.whileDo b c).pb (unfoldOnce b c) := by
  intro L
  have mono : ∀ (f : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)),
      (∀ L', f L' ⊆ (Cmd.whileDo b c).pb L') →
      kcomp (b.ptAt true) (kcomp c.pt f) L ⊆ kcomp (b.ptAt true) (kcomp c.pt (Cmd.whileDo b c).pb) L :=
    fun f hf => kcomp_mono _ (fun L' => kcomp_mono _ hf L') L
  constructor
  · rintro p (hp | hp)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      cases n with
      | zero => exact ⟨p, Or.inl hn, ⟨Iso.refl _⟩, rfl⟩
      | succ n =>
          obtain ⟨q, hq, e, he⟩ := (unroll_succ_sim b c n L).1 p hn
          exact ⟨q, Or.inr (mono _ (fun L' r hr => Or.inl (Set.mem_iUnion.mpr ⟨n, hr⟩)) hq), e, he⟩
    · obtain ⟨q, hq, e, he⟩ := omega_unfold_sim b c L p hp
      exact ⟨q, Or.inr (mono _ (fun L' r hr => Or.inr hr) hq), e, he⟩
  · rintro p (hp | hp)
    · exact ⟨p, Or.inl (Set.mem_iUnion.mpr ⟨0, hp⟩), ⟨Iso.refl _⟩, rfl⟩
    · obtain ⟨B₀, L', X, b₁, hB₀, hX, rfl⟩ := hp
      obtain ⟨K₀, L₁, R, b₂, hK₀, hR, he⟩ := hX
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases hR with hR | hR
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hR
        obtain ⟨q, hq, e, he⟩ := (unroll_succ_sim b c n L).2 _
          ⟨B₀, L', _, _, hB₀, ⟨K₀, L₁, R, _, hK₀, hn, rfl⟩, rfl⟩
        exact ⟨q, Or.inl (Set.mem_iUnion.mpr ⟨n + 1, hq⟩), e, he⟩
      · obtain ⟨q, hq, e, he⟩ := omega_fold_sim b c L _
          ⟨B₀, L', _, _, hB₀, ⟨K₀, L₁, R, _, hK₀, hR, rfl⟩, rfl⟩
        exact ⟨q, Or.inr hq, e, he⟩

/-! ## The law -/

theorem kcomp_ptAt_nonempty (t : Bool) {B : Type*} (g : Buf Loc Val → Set (TPomset Loc Val × B))
    (L : Buf Loc Val) : ∀ q ∈ kcomp (b.ptAt t) g L, Nonempty q.1.E := by
  rintro _ ⟨P, a, P', b', hP, -, rfl⟩
  exact nonempty_seq_left (ptAt_nonempty b t hP)

theorem pt_while_kequiv :
    KEquiv (Cmd.whileDo b c).pt
      (fun L => b.ptAt false L ∪ kcomp (b.ptAt true) (Cmd.seq c (Cmd.whileDo b c)).pt L) := by
  set P := (Cmd.whileDo b c).pb
  have h₁ : KEquiv (Cmd.whileDo b c).pt (flushAroundCmd (unfoldOnce b c)) :=
    flushAroundCmd_congr (pb_while_unfold b c)
  have hinner : KEquiv (kcomp c.pt (Cmd.whileDo b c).pt) (kcomp (kcomp c.pt P) Buf.split) := by
    show KEquiv (kcomp c.pt (kcomp (kcomp Buf.split P) Buf.split)) _
    refine kequiv_trans (kequiv_symm (kcomp_assoc _ _ _)) (kcomp_congr ?_ (kequiv_refl _))
    exact kequiv_trans (kequiv_symm (kcomp_assoc _ _ _))
      (kcomp_congr (absorbing_pt c).2 (kequiv_refl _))
  have h₂ : KEquiv (flushAroundCmd (kcomp (b.ptAt true) (kcomp c.pt P)))
      (kcomp (b.ptAt true) (Cmd.seq c (Cmd.whileDo b c)).pt) := by
    refine kequiv_trans (kequiv_symm (flushAroundCmd_kcomp_split _)) ?_
    refine kequiv_trans (flushAroundCmd_congr ?_) (flushAroundCmd_of_absorbing
      (absorbing_kcomp (absorbing_ptAt b true) (absorbing_pt _)))
    refine kequiv_trans (kcomp_assoc _ _ _) (kcomp_congr (kequiv_refl _) ?_)
    exact kequiv_trans (kequiv_symm hinner) (kequiv_symm (pt_seq c (Cmd.whileDo b c)))
  refine kequiv_trans h₁ ?_
  have hu : flushAroundCmd (unfoldOnce b c) = fun L => flushAroundCmd (b.ptAt false) L ∪
      flushAroundCmd (kcomp (b.ptAt true) (kcomp c.pt P)) L :=
    flushAroundCmd_union _ _
  rw [hu]
  exact kequiv_union (flushAroundCmd_of_absorbing (absorbing_ptAt b false)) h₂

/-- `while b do c ≡ if b then (c; while b do c) else skip`, up to `δ`-identification. -/
theorem while_unfold (L : Buf Loc Val) :
    SetEquivSkip ((Cmd.whileDo b c).pt L)
      ((Cmd.ite b (Cmd.seq c (Cmd.whileDo b c)) .skip).pt L) := by
  set X := kcomp (b.ptAt true) (Cmd.seq c (Cmd.whileDo b c)).pt
  set G := kcomp (b.ptAt false) (Cmd.skip : Cmd Loc Val).pt
  have hI : KEquiv (Cmd.ite b (Cmd.seq c (Cmd.whileDo b c)) .skip).pt (fun L => X L ∪ G L) := by
    rw [pt_eq, pb_ite]
    exact flushAroundCmd_of_absorbing (absorbing_union
      (absorbing_kcomp (absorbing_ptAt b true) (absorbing_pt _))
      (absorbing_kcomp (absorbing_ptAt b false) (absorbing_pt _)))
  have hW := pt_while_kequiv b c
  have hneX := kcomp_ptAt_nonempty b true (Cmd.seq c (Cmd.whileDo b c)).pt L
  constructor
  · refine skip_trans_setSim (setSim_trans_skip (hW L).1 ?_) (hI L).2
    show SetSimSkip (b.ptAt false L ∪ X L) (X L ∪ G L)
    rw [Set.union_comm (X L)]
    exact setSimSkip_union
      (sim_kcomp_skip (b.ptAt false) (fun L q hq => ptAt_nonempty b false hq) L)
      (setSimSkip_refl hneX)
  · refine skip_trans_setSim (setSim_trans_skip (hI L).1 ?_) (hW L).2
    show SetSimSkip (X L ∪ G L) (b.ptAt false L ∪ X L)
    rw [Set.union_comm (X L)]
    exact setSimSkip_union
      (kcomp_skip_sim (b.ptAt false) (absorbing_ptAt b false).2
        (fun L q hq => ptAt_nonempty b false hq) L)
      (setSimSkip_refl hneX)

end Unfold

/-! ## The unfolding fails up to isomorphism alone -/

theorem mem_ptAt_lit {t u : Bool} {P : TPomset Loc Val} {L' : Buf Loc Val} :
    (P, L') ∈ (BExp.lit t : BExp Loc Val).ptAt u [] ↔
      t = u ∧ L' = [] ∧ P = seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset []) := by
  show (P, u, L') ∈ flushAround (BExp.lit t).pb [] ↔ _
  rw [mem_flushAround]
  constructor
  · rintro ⟨A, L₂, Q, L₃, B, hL, hQ, hL₃, rfl⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hL.symm
    simp only [BExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at hQ
    obtain ⟨rfl, rfl, rfl⟩ := hQ
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hL₃.symm
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨[], [], _, [], [], rfl, rfl, rfl, rfl⟩

theorem not_setSim_while_false (c : Cmd Loc Val) :
    ¬ SetSim ((Cmd.ite (.lit false) (Cmd.seq c (Cmd.whileDo (.lit false) c)) .skip).pt [])
      ((Cmd.whileDo (.lit false) c).pt []) := by
  intro h
  set X : TPomset Loc Val := seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])
  -- `if false then … else skip` has the two-event pomset `X;X` …
  have hI : (seq X X, []) ∈ (fun L => kcomp ((BExp.lit false : BExp Loc Val).ptAt true)
      (Cmd.seq c (Cmd.whileDo (.lit false) c)).pt L ∪
      kcomp ((BExp.lit false : BExp Loc Val).ptAt false) (Cmd.skip : Cmd Loc Val).pt L) [] :=
    Or.inr ⟨X, [], X, [], mem_ptAt_lit.mpr ⟨rfl, rfl, rfl⟩, skip_mem_pt [], rfl⟩
  have hIeq : KEquiv (Cmd.ite (.lit false) (Cmd.seq c (Cmd.whileDo (.lit false) c)) .skip).pt
      (fun L => kcomp ((BExp.lit false : BExp Loc Val).ptAt true)
        (Cmd.seq c (Cmd.whileDo (.lit false) c)).pt L ∪
        kcomp ((BExp.lit false : BExp Loc Val).ptAt false) (Cmd.skip : Cmd Loc Val).pt L) := by
    rw [pt_eq, pb_ite]
    exact flushAroundCmd_of_absorbing (absorbing_union
      (absorbing_kcomp (absorbing_ptAt _ true) (absorbing_pt _))
      (absorbing_kcomp (absorbing_ptAt _ false) (absorbing_pt _)))
  obtain ⟨p, hp, ⟨e₁⟩, -⟩ := (hIeq []).2 _ hI
  obtain ⟨q, hq, ⟨e₂⟩, -⟩ := h p hp
  -- … while every pomset of `while false do c` is `X`.
  obtain ⟨r, hr, ⟨e₃⟩, -⟩ := (pt_while_kequiv (.lit false) c []).1 q hq
  have hY : Nonempty (Iso r.1 X) := by
    rcases hr with hr | ⟨P, a, P', b', hP, -, -⟩
    · obtain ⟨-, -, h⟩ := mem_ptAt_lit.mp hr
      exact ⟨h ▸ Iso.refl _⟩
    · exact absurd (mem_ptAt_lit.mp hP).1 (by decide)
  obtain ⟨e₄⟩ := hY
  have g : Iso (seq X X) (single (Act.skip : Act Loc Val)) :=
    (e₁.trans (e₂.trans (e₃.trans e₄))).trans (flushNothing (single (Act.skip : Act Loc Val)))
  obtain ⟨x⟩ : Nonempty X.E := nonempty_seq_left (nonempty_seq_right inferInstance ⟨PUnit.unit⟩)
  have hX : Finite X.E :=
    (finite_iff_of_iso (flushNothing (single .skip))).2 (inferInstanceAs (Finite PUnit))
  have := g.toEquiv.injective (a₁ := ⟨.inl x, Or.inl rfl⟩) (a₂ := ⟨.inr x, Or.inr hX⟩) rfl
  exact Sum.inl_ne_inr (congrArg Subtype.val this)

end Silmaril.Proofs.Semantics.SparcTso.Laws
