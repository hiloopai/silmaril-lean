module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Table

/-! Preserve every inner law, including read-only laws that use typing evidence.
The case analysis follows `Cycles.Laws`. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}


private theorem silent {u : CTm T Γ (.arr A) .reg} {U : CAssn T (A :: Γ)} {n : Meter 𝔸}
    (h : Valid (.arr A U Fx.one) γ z n a b s (test u γ n)) (ro : b) :
    ∃ v : Option ((I).ty A), Same s (test u γ n) (quiet (v.map (·, n))) := by
  obtain ⟨_|⟨x, m⟩, e, q⟩ := h.read ro
  · exact ⟨none, e⟩
  have t : m = n := (q _ rfl).2.2
  subst m
  exact ⟨some x, e⟩

theorem laws {r r' : CTm T Γ l .reg} {Ty : CJudg T (eff 𝔸) → Prop} {flag : Bool} {ε : Fx}
    (d : CLaw (eff 𝔸) (ax 𝔸) Ty flag L r r' P) (ht : ∀ j, Ty j → Holds j)
    (v : CValidReg L r P) (hr : Holds (.reg .part L r P ε)) : Holds (.eqReg flag L r r' P) := by
  intro hb γ z n s h
  subst flag
  refine (hr γ z n s h).equal ?_
  cases d with
  | ax t => exact heapLaw t h n
  | observe e u f m =>
    rw [test_one]
    exact (seen (h.map (m γ)) (f γ)).use (g := fun y => test u (γ, y) n) (test_wait ..) s .self
  | @exhaleWeaken _ _ _ _ _ H J _ e u m f =>
    obtain ⟨v, p, w, j, _⟩ := h.split
    exact restrictRemove (P := H.fam γ) (P' := J.fam γ) (fun x => m (γ, x)) (f γ)
      ⟨(I).val e γ, w, rfl, v, p, j⟩ (fun y => test u (γ, y.1) (pop y.2.dom n))
  | newDiscard => simp only [test, test_wk (𝔸 := 𝔸), skipNew, test_wait]
  | inhaleInhale | exhaleExhale =>
    simp only [test, fam_lift (𝔸 := 𝔸), test_swap]
    first
    | rw [swapSteps swapAdd swapAdd]; simp only [push_swap]
    | rw [swapSteps swapRemove swapRemove]; simp only [pop_swap]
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
      _ n h.heap (av γ s.2) (fun _ => Set.Subset.rfl) (fun x => det (γ, x))).trans
      (congrFun (test_wait ..) s)
  | @newInhaleExhale _ _ _ _ _ H _ _ av det =>
    simp only [test, test_wk (𝔸 := 𝔸)]
    refine Eq.trans ?_ (congrFun ((skipNew _).trans (test_wait ..)) s)
    apply Ans.congrBind
    rintro _ ⟨y, E, w⟩ ⟨_, i, _, j, rfl, rfl⟩
    have k := (j (Finset.mem_singleton_self y)).2
    have t := av γ s.2 y (fun a => k (h.1 a)) (fun a => k (h.heap a))
    exact (matched (P := H.fam (γ, y)) (R := fun x => (H.wk (A := .unit)).fam ((γ, y), x))
      (s := (E, s.2)) _ n (h.heap.up i) t (fun _ => Set.Subset.rfl) (fun x => det ((γ, y), x))).trans
      (congrFun (test_wait ..) _)
  | newInhale r _ =>
    have hd : ∀ x u, u ∈ ((Assn.emp («I» := I) (Γ := .base .loc :: Γ)).fam γ).sat x → u.dom = ∅ := by
      rintro _ _ rfl; rfl
    change _ = deposit _ (fun x => test r (γ, x)) n s
    rw [deposit_at hd, push_empty, empIn]; rfl
  | havocIdem _ d =>
    simp only [test_havoc]
    exact absorb _ n h.heap Set.Subset.rfl (d γ) (present v h)
  | havocAbsorb _ m d =>
    simp only [test_havoc]
    exact absorb _ n h.heap (m γ) (d γ) (present v h)
  | discard _ t ro =>
    have hv := ht _ t γ z n s h
    obtain ⟨_|x, e⟩ := silent hv ro
    · have u := hv.has trivial
      unfold Has at u
      rw [e _ .self] at u
      simp [quiet, emptyC] at u
    · simp only [test, test_wk (𝔸 := 𝔸)]
      exact e.use (g := fun y => test r' γ y.2) (test_wait ..) s .self
  | duplicate _ t ro =>
    obtain ⟨v, e⟩ := silent (ht _ t γ z n s h) ro
    simp only [test, test_wk (𝔸 := 𝔸), test_one]
    rw [quiet_bind e _ (by intro; rw [wait_seq, test_wait]), quiet_bind e _ (by intro; apply test_wait)]
    cases v with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.elim_some]
      rw [quiet_bind e _ (by intro; apply test_wait)]
      simp [Model.val]; rfl
  | commuteRo _ t ro u ro' =>
    obtain ⟨v, e⟩ := silent (ht _ t γ z n s h) ro
    obtain ⟨w, f⟩ := silent (ht _ u γ z n s h) ro'
    simp only [test, test_wk (𝔸 := 𝔸), test_swap]
    rw [quiet_bind e _ (by intro; rw [wait_seq, test_wait]), quiet_bind f _ (by intro; rw [wait_seq, test_wait])]
    cases v <;> cases w <;> simp only [Option.map_some, Option.map_none, Option.elim_some, Option.elim_none]
    all_goals try rw [quiet_bind e _ (by intro; apply test_wait)]
    all_goals try rw [quiet_bind f _ (by intro; apply test_wait)]
    all_goals rfl

end SSA.HeapTest.Depth
