module

public import Silmaril.SSA.RoundSides.Receipt.Defs

/-! Run-token exclusivity and receipt in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {a t : A} {Q : F} {p z : Part A W F} {l : MvLbl A W F X} {N : Finset A}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem exclusive (fit : FitsAt sem σ g z) (e : σ.tok.val a = some Q) :
    a ∉ g.2.2.2.dom := by
  obtain ⟨r, prod, j⟩ := fit.prod.take (Cfg.tok_mem_slots.mpr (FMap.mem_dom_of_eq_some e))
  obtain ⟨u, _, k⟩ := prod.take (i := Slot.env) (by simp)
  have h : a ∈ (σ.part g (.tok a)).2.2.2.dom := by simp [Cfg.part, Cfg.tokPart, optTok, e, runTok]
  have notIn := Finset.disjoint_left.mp (FMap.join_excl_disjoint j.2.2.2) h
  rw [FMap.join_dom k.2.2.2] at notIn
  exact fun ha => notIn (Finset.mem_union_left _ ha)

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem retained_stop (keep : Retained sem m σ) (fit : FitsAt sem σ g z)
    (mv : Move sem σ g l τ g') : SafeStop m σ.toTbl l := by
  intro a Q p eq own live
  subst l
  cases mv with
  | node act _ =>
    cases act with
    | gone _ _ _ _ absent _ => simp [absent] at live
    | node plain _ => exact plain.elim
    | stop _ _ _ j entry st =>
      rcases keep _ _ own live with tok | safe
      · apply (exclusive fit tok).elim
        rw [FMap.join_dom j.2.2.2]
        simp [runTok]
      · cases st with
        | stop _ _ _ e sat _ =>
          rw [live] at e
          cases Option.some.inj e
          exact safe _ sat

private theorem refresh_retained (named : NamedKeys sem) (kn : Known E D σ q)
    (keep : Retained sem m σ) (dis : Disjoint B D) :
    Retained sem (m.add i B C) σ := by
  intro a Q own entry
  obtain ⟨ha, hQ, _⟩ := Tbl.supports_th (Cfg.supports_tbl kn.pool) entry
  have old : a ∈ m.inside := by
    cases i <;> simpa [Sides.add, Finset.disjoint_right.mp dis ha] using own
  rcases keep _ _ old entry with held | safe
  · exact Or.inl held
  · right
    intro p hp b hb
    have old := safe p hp b hb
    have known := hQ (named Q p hp hb)
    cases i <;> simpa [Sides.permits, Sides.add, Finset.disjoint_right.mp dis known] using old

private theorem running {T U : Tbl A W F} {l : Lbl A W F} (st : TAct sem T g l U g')
    (eq : U.th.val a = some (Q, .running)) :
    T.th.val a = some (Q, .running) ∨ l = .fork a Q := by
  cases st with
  | fork b R _ _ =>
    by_cases same : a = b
    · subst b
      simp [Tbl.thIns] at eq
      exact Or.inr (by rw [eq])
    · left; simpa [Tbl.thIns, same] using eq
  | stop b _ _ _ _ _ =>
    by_cases same : a = b
    · simp [Tbl.thIns, same] at eq
    · left; simpa [Tbl.thIns, same] using eq
  | join b _ _ _ _ _ | detach b _ _ _ _ _ _ =>
    by_cases same : a = b
    · simp [Tbl.thDel, same] at eq
    · left; simpa [Tbl.thDel, same] using eq
  | newlock | acquire | release | destroy => exact Or.inl eq

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem thread_retained (keep : Retained sem m σ) (st : Step M sem σ g t B N τ) :
    Retained sem m τ := by
  intro a Q own eq
  cases st with
  | base | ret => exact keep _ _ own eq
  | @fork _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ act _ _ =>
    cases act with
    | fork =>
      by_cases same : a = b
      · subst b
        simp [Cfg.setTok, Cfg.setThr, Cfg.withTbl, Tbl.thIns] at eq
        left; simp [Cfg.setTok, eq]
      · simp [Cfg.setTok, Cfg.setThr, Cfg.withTbl, Tbl.thIns, same] at eq ⊢
        exact keep _ _ own eq
  | stop =>
    by_cases same : a = t
    · simp [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Tbl.thIns, same] at eq
    · simp [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Tbl.thIns, same] at eq ⊢
      exact keep _ _ own eq
  | stopRest _ _ _ gone _ =>
    by_cases same : a = t
    · simp [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, same, gone] at eq
    · simpa [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, same] using keep _ _ own eq
  | join _ act | detach _ act | acquire _ act | release _ act | destroy _ act | newlock _ act =>
    rcases running act eq with old | bad
    · exact keep _ _ own old
    · cases bad

theorem retained_step (named : NamedKeys sem) (kn : Known E D σ q) (keep : Retained sem m σ)
    (st : Step M sem σ (E.part q) t B N τ) (dis : Disjoint B D) :
    Retained sem (m.after t B τ) τ :=
  thread_retained (refresh_retained named kn keep (dis.mono_left Finset.inter_subset_left)) st

private theorem outside_running {T U : Tbl A W F} {l : Lbl A W F} (act : EAct sem T g l U g')
    (eq : U.th.val a = some (Q, .running)) :
    T.th.val a = some (Q, .running) ∨ a ∈ l.made := by
  cases act with
  | gone => exact Or.inl eq
  | fork _ _ st _ | stop _ _ _ _ _ st | node _ st =>
    rcases running st eq with old | made
    · exact Or.inl old
    · right; rw [made]; simp [Lbl.made]

theorem retained_move (named : NamedKeys sem) (h : Invariant sem E D₀ false m (D, σ, q))
    (keep : Retained sem m σ) (mv : Move sem σ g l τ g') (dis : Disjoint l.made D)
    (allow : SafeReceipt sem m σ.toTbl l) :
    Retained sem (m.add false l.made ∅) τ := by
  have prev : Retained sem (m.add false l.made ∅) σ := refresh_retained named h.known keep dis
  intro a Q own eq
  cases mv with
  | quiet => exact prev _ _ own eq
  | node act _ =>
    rcases outside_running act eq with old | made
    · exact prev _ _ own old
    · exact (Finset.disjoint_left.mp dis made (h.reserved.inside own)).elim
  | @cont _ t x p _ _ _ _ =>
    rcases prev a Q own eq with tok | safe
    · by_cases same : a = t
      · subst t
        right
        unfold MvLbl.made
        simpa [Sides.add] using allow a x p Q (by rw [tok]) own eq
      · left; simpa [Cfg.dropOut, Cfg.dropTok, same] using tok
    · exact Or.inr safe

end SSA.Pool.RoundSides.Proofs
