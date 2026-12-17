module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Prefix

/-! The standard heap equations and inner ghost laws. Adapts Cycles/HeapLaws and Laws. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

private theorem cell {l : Tm sig .pure Γ (.base .loc)} {w : Tm sig .pure Γ (.base .val)}
    (h : Here γ z (((liftA T (pt l w)).star .top).sat γ) s) :
    s.2.val ((I).val l γ) = some ((I).val w γ) := by
  obtain ⟨_, _, _, q, j⟩ := h
  exact Heap.join_val j.1.1 (val_of_pt q)

private theorem zval (γ : (I).env Γ) (a : (I).ty A) :
    (I).val (Γ := A :: Γ) (.var .z) (γ, a) = a := by simp [Model.val]; rfl

theorem heapLaw {r r' : CTm T Γ l .reg}
    (d : ax 𝔸 L r r' P) (h : Here γ z (P.sat γ) s) : test r γ () s = test r' γ () s := by
  cases d with
  | read l w r t =>
    have c := cell (h.map (t γ))
    have i : Same s (run false (act .read ((I).val l γ))) (pureC ((I).val w γ)) := by
      apply sing
      intro B x g
      change (B = ∅ ∧ s.2.val _ = some x ∧ _) ↔ _
      rw [c]
      exact and_congr_right fun _ => and_congr ⟨fun p => (Option.some.inj p).symm, fun p => congrArg some p.symm⟩ Iff.rfl
    rw [test_one]
    exact i.use (g := fun x => test r (γ, x) ()) (test_wait ..) s .self
  | writeSame l w r t =>
    have c := cell (h.map (t γ))
    have i : Same s (run false (wr ((I).val l γ) ((I).val w γ))) (pureC ()) := by
      apply sing
      intro B x g
      simp only [wr, act, keep, Heap.mem_dom_of_eq_some c, set_eq_self c, true_and]
    simp only [test, val_pair, test_wk (𝔸 := 𝔸)]
    exact i.use (g := fun _ => test r' γ ()) (test_wait ..) s .self
  | writeWrite | writeFree =>
    simp only [test, val_pair, (I).val_wk', test_wk (𝔸 := 𝔸)]
    rw [← seq_assoc, chain_run]
    first | rw [writes] | rw [eraseWrite]
    rfl
  | allocWrite v w r =>
    simp only [test, tick, val_pair, zval (𝔸 := 𝔸), (I).val_wk', test_wk (𝔸 := 𝔸)]
    rw [combine (al _) (fun x => wr x _) (fun x _ => x) (fun x => test r (γ, x) ()) false false, setAlloc]
    rfl
  | allocFree =>
    simp only [test, tick, zval (𝔸 := 𝔸), test_wk (𝔸 := 𝔸)]
    rw [eraseAlloc _ _ h.heap, test_wait]
  | commute f g v u e e' r t =>
    obtain ⟨_, ⟨w, y, a, b, j⟩, _, i, _⟩ := (h.map (t γ)).split
    simp only [test, (I).val_wk', test_swap]
    exact swapSteps (exchange h.heap a b j i) (exchange h.heap b a (join_comm j) i) _
  | allocNew =>
    simp only [test, fam_pt_new (𝔸 := 𝔸), test_wk (𝔸 := 𝔸)]
    exact (makeAlloc _ _ h.heap).symm
  | freeExhale =>
    simp only [test, fam_ptAny_wk]
    rw [← free_eq]; rfl
  | readObserve =>
    simp only [test, fam_pt_val]
    rw [read_eq]; rfl
  | writeHavoc =>
    simp only [test, test_havoc, fam_ptAny_wk, val_pair, (I).val_wk', test_wk (𝔸 := 𝔸), havoc, ← free_eq (𝔸 := 𝔸)]
    rw [← seq_assoc, chain_run, eraseWrite]; rfl
  | havocFree =>
    simp only [test_havoc, test, fam_ptAny_wk, test_wk (𝔸 := 𝔸)]
    exact freeHavoc _ _ h.heap (test_wait ..)

theorem laws {r r' : CTm T Γ l .reg} {Ty : CJudg T (eff 𝔸) → Prop} {flag : Bool} {ε : Fx}
    (d : CLaw (eff 𝔸) (ax 𝔸) Ty flag L r r' P) (ht : ∀ j, Ty j → Holds j)
    (v : CValidReg L r P) (hr : Holds (.reg .part L r P ε)) : Holds (.eqReg flag L r r' P) := by
  intro hb γ z s i
  have h := i.choose_spec.2
  subst flag
  refine (hr γ z s i).equal ?_
  cases d with
  | ax t => exact heapLaw t h
  | observe e u f m =>
    rw [test_one]
    exact (seen (h.map (m γ)) (f γ)).use (g := fun y => test u (γ, y) ()) (test_wait ..) s .self
  | @exhaleWeaken _ _ _ _ _ H J _ e u m f =>
    obtain ⟨v, n, w, j, _⟩ := h.split
    exact weaken (P := H.fam γ) (P' := J.fam γ) (fun x => m (γ, x)) (f γ) ⟨(I).val e γ, w, rfl, v, n, j⟩ (fun x => test u (γ, x) ())
  | newDiscard => simp only [test, test_wk (𝔸 := 𝔸), skipNew, test_wait]
  | inhaleInhale | exhaleExhale =>
    simp only [test, fam_lift (𝔸 := 𝔸), test_swap]
    first | exact swapSteps swapIn swapIn _ | exact swapSteps swapOut swapOut _
  | newCommOp =>
    simp only [test, (I).val_wk', test_swap]
    exact swapNew _
  | newCommInhale | newCommExhale | newCommObserve =>
    simp only [test, fam_lift (𝔸 := 𝔸), test_swap]
    exact swapNew _
  | newCommNew =>
    simp only [test, test_swap]
    exact swapNew _
  | @inhaleExhale _ _ _ _ _ H _ _ av det =>
    simp only [test, test_wk (𝔸 := 𝔸)]
    exact (matched (P := H.fam γ) (R := fun x => (H.wk (A := .unit)).fam (γ, x))
      _ h.heap (av γ s.2) (fun _ => Set.Subset.rfl) (fun x => det (γ, x))).trans
      (congrFun (test_wait ..) s)
  | @newInhaleExhale _ _ _ _ _ H _ _ av det =>
    simp only [test, test_wk (𝔸 := 𝔸)]
    refine Eq.trans ?_ (congrFun ((skipNew _).trans (test_wait ..)) s)
    apply Ans.congrBind
    rintro _ ⟨y, E, w⟩ ⟨_, i, _, j, rfl, rfl⟩
    have k := (j (Finset.mem_singleton_self y)).2
    have t := av γ s.2 y (fun a => k (h.1 a)) (fun a => k (h.heap a))
    exact (matched (P := H.fam (γ, y)) (R := fun x => (H.wk (A := .unit)).fam ((γ, y), x))
      (s := (E, s.2)) _ (h.heap.up i) t (fun _ => Set.Subset.rfl) (fun x => det ((γ, y), x))).trans
      (congrFun (test_wait ..) _)
  | newInhale => simp only [test]; rw [empIn (γ := γ)]
  | havocIdem _ d =>
    simp only [test_havoc]
    exact absorb _ h.heap Set.Subset.rfl (d γ) (present v h)
  | havocAbsorb _ m d =>
    simp only [test_havoc]
    exact absorb _ h.heap (m γ) (d γ) (present v h)
  | discard _ t ro =>
    have hv := ht _ t γ z s i
    obtain ⟨_|x, e, _⟩ := hv.read ro
    · have u := hv.has trivial
      unfold Has at u
      rw [e _ .self] at u
      simp [quiet, emptyC] at u
    · simp only [test, test_wk (𝔸 := 𝔸)]
      exact e.use (g := fun _ => test r' γ ()) (test_wait ..) s .self
  | duplicate _ t ro =>
    obtain ⟨v, e, _⟩ := (ht _ t γ z s i).read ro
    simp only [test, test_wk (𝔸 := 𝔸), test_one]
    rw [quiet_bind e _ (by intro; rw [wait_seq, test_wait]), quiet_bind e _ (by intro; apply test_wait)]
    cases v with
    | none => rfl
    | some x =>
      simp only [Option.elim_some]
      rw [quiet_bind e _ (by intro; apply test_wait)]
      simp [Model.val]; rfl
  | commuteRo _ t ro u ro' =>
    obtain ⟨v, e, _⟩ := (ht _ t γ z s i).read ro
    obtain ⟨w, f, _⟩ := (ht _ u γ z s i).read ro'
    simp only [test, test_wk (𝔸 := 𝔸), test_swap]
    rw [quiet_bind e _ (by intro; rw [wait_seq, test_wait]), quiet_bind f _ (by intro; rw [wait_seq, test_wait])]
    cases v <;> cases w <;> simp only [Option.elim_some, Option.elim_none]
    all_goals try rw [quiet_bind e _ (by intro; apply test_wait)]
    all_goals try rw [quiet_bind f _ (by intro; apply test_wait)]
    all_goals rfl

end SSA.HeapTest.Locks
