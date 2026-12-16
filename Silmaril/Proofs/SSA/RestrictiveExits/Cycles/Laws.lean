module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.HeapLaws

/-! Preservation through all inner law schemas, including read-only code and arbitrary ghost formulas. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

/-- Havoc absorption needs an initial footprint for the stronger assertion.
Recover it from pinned safety even when the test has no successful outcome. -/
theorem present {U : Assn I Γ} {r : CTm T Γ l .reg}
    (v : CValidReg L (CTm.havoc U r) P) (h : Here γ z (P.sat γ) s) :
    ∃ w, giveOut ((U.wk (A := .unit)).fam γ) ∅ s.2 () w := by
  obtain ⟨_, _, q, m, j⟩ := h
  let D := supp (𝔸 := 𝔸) γ ∪ supp q.1
  have t := v γ q m D Finset.subset_union_left Finset.subset_union_right
  rw [SafeAt, den_havoc] at t
  have u := Machine.SafeD.thrF_of_bind ((supports_havocT U γ).mono (Finset.coe_subset.mpr Finset.subset_union_left)) t
  obtain ⟨_, p, w, n, i, _⟩ := safeRet_exhale_inv Heap.w1 (safeRet_exhale_det u) u
  obtain ⟨w', _, a⟩ := join_assoc (join_comm i) j.1.1
  exact ⟨w', rfl, p, n, a⟩

theorem empIn : takeIn ((Assn.emp («I» := I) (Γ := .base .loc :: Γ)).fam γ) = fresh := by
  have e : (Assn.emp («I» := I) (Γ := .base .loc :: Γ)).fam γ =
      (Assn.emp («I» := I) (Γ := [.base .loc])).fam () := rfl
  have h := (Assn.emp («I» := I) (Γ := [.base .loc])).supp_fam ()
  have z : supp (𝔸 := 𝔸) ((Assn.emp («I» := I) (Γ := .base .loc :: Γ)).fam γ) = ∅ := by
    rw [e]; exact Finset.subset_empty.mp (h.trans (by simp [Std.supp_punit]))
  ext B w x g
  have n : supp (𝔸 := 𝔸) (x, (emp : Heap 𝔸)) = {x} := by
    rw [supp_prod, supp_emp, Finset.union_empty]; exact supp_name x
  unfold takeIn fresh
  rw [z]
  constructor
  · rintro ⟨_, rfl, j, e⟩
    exact ⟨by simpa [n] using e, join_func j (join_comm (join_emp _))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨emp, rfl, join_comm (join_emp _), by rw [Finset.sdiff_empty, n]⟩

omit [Infinite 𝔸] in
theorem quiet_bind {X Y : Type} {c : Cmd 𝔸 X} {v : Option X} (e : Same s c (quiet v))
    (d : X → Cmd 𝔸 Y) (i : ∀ x, wait (d x) = d x) :
    seq c d s = v.elim (emptyC s) (fun x => d x s) := by
  cases v with
  | none => exact e.none d s .self
  | some x => exact e.use (i x) s .self

theorem laws {r r' : CTm T Γ l .reg} {Ty : CJudg T (eff 𝔸) → Prop} {flag : Bool} {ε : Fx}
    (d : CLaw (eff 𝔸) (ax 𝔸) Ty flag L r r' P) (ht : ∀ j, Ty j → Holds j)
    (v : CValidReg L r P) (hr : Holds (.reg .part L r P ε)) : Holds (.eqReg flag L r r' P) := by
  intro hb γ z s h
  subst flag
  refine (hr γ z s h).equal ?_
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
    have hv := ht _ t γ z s h
    obtain ⟨_|x, e, _⟩ := hv.read ro
    · have u := hv.has trivial
      unfold Has at u
      rw [e _ .self] at u
      simp [quiet, emptyC] at u
    · simp only [test, test_wk (𝔸 := 𝔸)]
      exact e.use (g := fun _ => test r' γ ()) (test_wait ..) s .self
  | duplicate _ t ro =>
    obtain ⟨v, e, _⟩ := (ht _ t γ z s h).read ro
    simp only [test, test_wk (𝔸 := 𝔸), test_one]
    rw [quiet_bind e _ (by intro; rw [wait_seq, test_wait]), quiet_bind e _ (by intro; apply test_wait)]
    cases v with
    | none => rfl
    | some x =>
      simp only [Option.elim_some]
      rw [quiet_bind e _ (by intro; apply test_wait)]
      simp [Model.val]; rfl
  | commuteRo _ t ro u ro' =>
    obtain ⟨v, e, _⟩ := (ht _ t γ z s h).read ro
    obtain ⟨w, f, _⟩ := (ht _ u γ z s h).read ro'
    simp only [test, test_wk (𝔸 := 𝔸), test_swap]
    rw [quiet_bind e _ (by intro; rw [wait_seq, test_wait]), quiet_bind f _ (by intro; rw [wait_seq, test_wait])]
    cases v <;> cases w <;> simp only [Option.elim_some, Option.elim_none]
    all_goals try rw [quiet_bind e _ (by intro; apply test_wait)]
    all_goals try rw [quiet_bind f _ (by intro; apply test_wait)]
    all_goals rfl

end SSA.HeapTest
