module

public import Silmaril.SSA.Refinement.RunUniformity.Delay.Defs

/-!
# The delay obstruction to outer feedback

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunUniformity

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

open Pool.PoolTraces
open Sys.MarkBudget (Bounded Many Stall)

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h)

variable (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l))
  (hf' : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))

namespace Proofs

variable {D : Finset A} {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
  {z : E.Q} {i : A} {U : Tbl A W T.Fml} {o : Option T.Fml} {p : Part A W T.Fml}

private theorem start_word (st : Start E D U i p o z) (w : List (Letter E)) (more : Tail E) :
    Start (along D more) D U i p o ⟨z, w, 0⟩ :=
  ⟨named st.env more, st.id, st.tbl, st.part, st.tok, fun π h =>
    congrArg (fun q => Cursor.mk q w 0) (st.state π h)⟩

include he hw hf in
private theorem at_word {c : T.Tr (I.lab l)} {w : List (Letter E)} {more : Tail E}
    (safe : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (st : Start E D U i p o z) (fit : Fits T.sem (Cfg.one U i c p o) (E.part z)) :
    let R := sys I.Mt T.sem (along D more)
    let a := (D, Cfg.one U i c p o, (⟨z, w, 0⟩ : Cursor E))
    (R.Inf a ↔ Bounded R a) ∧ (Many R a → ¬ R.Inf a → Stall R a) := by
  have k := (start_word st w more).known safe.supports
  have g := good_one_of_safeD safe.toPinned (Finset.Subset.refl _) (stopOk_empty _) fit
  exact ⟨MarkBudget.trace_iff (Model.mt_equivariant he) T.sem_smul hf hw k g,
    MarkBudget.trace_stall (Model.mt_equivariant he) T.sem_smul hf hw k g⟩

include he hi hw hl pure hs ht ht' hh eq hf hf'

private theorem failure (bad : ¬ CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M) :
    DelayFailure M (.fix s t) (h.ssubst (.fix s t')) h := by
  obtain ⟨γ, x, q, y, a, b, hx, hx', py, py', ha, hn, hb, D, E, act, z, i, U, o, sub, st, fit,
    _, _, path, reject⟩ := (UniformSwap.feedback_failure_iff he hi hw hl pure hs ht ht' hh eq hf').mp bad
  let _ := act
  obtain ⟨w, f, yes⟩ := (infs_iff st.env).mp (History.inf_iff_marked.mpr path)
  let E' := along D (some f : Tail E)
  let v : Cursor E := ⟨z, w, 0⟩
  let x' := FinPerm.swap a b • x
  let src := (CTm.fix s t).den γ
  let tgt := (h.ssubst (.fix s t')).den γ
  have same : tgt x = tgt x' := by
    unfold tgt x'
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, py, py']
  obtain ⟨bd, rest⟩ := Finset.insert_subset_iff.mp sub
  obtain ⟨dx, dp⟩ := Finset.union_subset_iff.mp rest
  have dx' : supp γ ∪ supp x' ⊆ D := by
    apply Finset.union_subset (Finset.subset_union_left.trans dx)
    rw [show x' = FinPerm.swap a b • x from rfl, supp_smul]
    rintro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    change FinPerm.swap a b k ∈ D
    by_cases e : k = a
    · rw [e, FinPerm.swap_apply_left]; exact bd
    · rw [FinPerm.swap_apply_of_ne_of_ne e (fun eqb => hb (by simp [← eqb, hk]))]
      exact dx (Finset.mem_union_right _ hk)
  have st' : Start E' D U i q.1 o v := start_word st w (some f)
  have no : ¬ Infs I.Mt T.sem E' D (Cfg.one U i (src x') q.1 o) v :=
    fun r => reject ((infs_iff st.env).mpr ⟨w, f, r⟩)
  have rev := (feedback_partial he hi hw hl pure hs ht ht' hh eq γ x' q hx' D dx' dp).2
  have notTgt : ¬ Infs I.Mt T.sem E' D (Cfg.one U i (tgt x) q.1 o) v := by
    rw [same]
    exact fun r => no (rev.shows.infs E' D v i U o (Finset.Subset.refl _) st' (stopOk_empty _)
      (fits_one_iff.mp fit) r)
  refine ⟨γ, x, q, y, a, b, hx, hx', py, py', ha, hn, hb, D, E, act, z, i, U, o, sub, st, fit,
    w, f, Sys.MarkBudget.bounded_of_inf yes, ?_⟩
  intro c cases'
  have infOK : History.FiniteInclusion I.Mt T.sem E' D (Cfg.one U i (src x) q.1 o)
      (Cfg.one U i c q.1 o) v ∧ ¬ Infs I.Mt T.sem E' D (Cfg.one U i c q.1 o) v ∧
      I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c q.1 := by
    rcases cases' with rfl | rfl
    · exact ⟨UniformSwap.fiber_histories he hi hw hl pure hs ht ht' hh eq hf' hx hx'
        (py.trans py'.symm) dx dx' st' fit, no, rev.safe'⟩
    · exact ⟨(UniformSwap.feedback_histories he hi hw hl pure hs ht ht' hh eq hf' hx dx st' fit).1,
        notTgt, (feedback_partial he hi hw hl pure hs ht ht' hh eq γ x q hx D dx dp).2.safe⟩
  obtain ⟨fin, never, safe⟩ := infOK
  have many := MarkBudget.many_of_histories fin yes
  obtain ⟨iff', stall⟩ := at_word he hw hf (w := w) (more := some f) safe st (fits_one_iff.mp fit)
  exact ⟨many, fun e => never (iff'.mpr e), stall many never⟩

omit pure hs ht ht' hh eq hf' in
private theorem transfers_of_eq {u v : CTm T Γ ξ l (.lab m)}
    (full : CEqLab (EqSem.pool T he hi hw hl) L u v M) : Transfers M u v := by
  intro γ x q hx D E act z i U o dx st fit w f R yes
  have cmp := (full γ x q hx D dx st.part).2.2.1
  have inf := (at_word he hw hf (w := w) (more := some f) cmp.safe st fit).1.mpr yes
  apply Sys.MarkBudget.bounded_of_inf
  exact cmp.shows.infs (along D (some f : Tail E)) D ⟨z, w, 0⟩ i U o (Finset.Subset.refl _)
    (start_word st w (some f)) (stopOk_empty _) fit inf

omit he hi hw hl pure hs ht ht' hh eq hf hf' in
private theorem excludes {u v : CTm T Γ ξ l (.lab m)} (transfer : Transfers M u v) : ¬ DelayFailure M u v h := by
  rintro ⟨γ, x, q, _, _, b, hx, _, _, _, _, _, _, D, E, act, z, i, U, o, hd, st, fit, w, f, yes, no⟩
  let _ := act
  have dx := (Finset.subset_union_left.trans (Finset.subset_insert b _)).trans hd
  exact (no _ (.inr rfl)).2.1 (transfer γ x q hx D E z i U o dx st fit w f yes)

theorem feedback_iff_budgets :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      Transfers M (.fix s t) (h.ssubst (.fix s t')) := by
  refine ⟨transfers_of_eq he hi hw hl hf, fun ok => ?_⟩
  by_contra bad
  exact excludes ok (failure he hi hw hl pure hs ht ht' hh eq hf hf' bad)

theorem feedback_failure_iff_delay :
    ¬ CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      DelayFailure M (.fix s t) (h.ssubst (.fix s t')) h := by
  exact ⟨failure he hi hw hl pure hs ht ht' hh eq hf hf',
    fun bad e => excludes (transfers_of_eq he hi hw hl hf e) bad⟩

omit he hi hw hl pure hs ht ht' hh eq hf hf' in
private theorem acc_excludes {Z : Type} {R : Sys Z} {path : ℕ → Z}
    (steps : ∀ n, R.step (path n) (path (n + 1))) {x} (a : Acc (fun y x => R.step x y) x) :
    ∀ n, path n ≠ x := by
  induction a with
  | intro x _ ih =>
    rintro n rfl
    exact ih _ (steps n) (n + 1) rfl

omit he hi hw hl pure hs ht ht' hh eq hf hf' in
theorem acc_no_failure {u v : CTm T Γ ξ l (.lab m)} (a : InternalAcc M v) :
    ¬ DelayFailure M u v h := by
  rintro ⟨γ, x, q, _, _, b, hx, _, _, _, _, _, _, D, E, act, z, i, U, o, hd, st, fit, w, f, _, no⟩
  let _ := act
  have dx := (Finset.subset_union_left.trans (Finset.subset_insert b _)).trans hd
  obtain ⟨xs, r, chain, _⟩ := (no _ (.inr rfl)).2.2
  have ha := a γ x q hx D (along D (some f : Tail E)) ⟨z, w, 0⟩ i U o dx (start_word st w (some f))
    (fits_one_iff.mp fit) _ r
  exact acc_excludes (fun n => (chain n).1) ha 0 rfl

end Proofs

end SSA.Designated.Ref.RunUniformity
