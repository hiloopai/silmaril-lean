module

public import Silmaril.SSA.Krishnaswami.Model.RAMachine.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

namespace RA

theorem proof_readF_smul (π : FinPerm 𝔸) (x : 𝔸) (c₁ c₂ : Cell 𝔸 𝕍) (b : 𝕍) (c₁' : Cell 𝔸 𝕍)
    (o₂ : Option (Cell 𝔸 𝕍)) (h : readF x c₁ c₂ b c₁' o₂) :
    readF (π x) (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) := by
  obtain ⟨V, H, t, Vm, rfl, rfl, ht, hm, rfl, rfl⟩ := h
  refine ⟨π • V, π • H, t, π • Vm, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · rw [View.smul_ts_apply]
    exact ht
  · rw [Hist.smul_msg, hm]
    rfl

theorem proof_writeF_smul (π : FinPerm 𝔸) (x : 𝔸) (v : 𝕍) (c₁ c₂ : Cell 𝔸 𝕍) (b : Unit)
    (c₁' : Cell 𝔸 𝕍) (o₂ : Option (Cell 𝔸 𝕍)) (h : writeF x v c₁ c₂ b c₁' o₂) :
    writeF (π x) (π • v) (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) := by
  obtain ⟨V, H, t, rfl, rfl, ht, hm, rfl, rfl⟩ := h
  refine ⟨π • V, π • H, t, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [View.smul_ts_apply]
    exact ht
  · rw [Hist.smul_msg, hm]
    rfl
  · rw [Cell.smul_view, View.smul_set]
  · rw [Option.smul_some, Cell.smul_hist, Hist.smul_add, ← View.smul_set]
    rfl

theorem proof_casF_smul (π : FinPerm 𝔸) (x : 𝔸) (v v' : 𝕍) (c₁ c₂ : Cell 𝔸 𝕍) (b : Bool)
    (c₁' : Cell 𝔸 𝕍) (o₂ : Option (Cell 𝔸 𝕍)) (h : casF x v v' c₁ c₂ b c₁' o₂) :
    casF (π x) (π • v) (π • v') (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) := by
  obtain ⟨V, H, t, u, Vm, rfl, rfl, ht, hm, h⟩ := h
  refine ⟨π • V, π • H, t, π • u, π • Vm, rfl, rfl, ?_, ?_, ?_⟩
  · rw [View.smul_ts_apply]
    exact ht
  · rw [Hist.smul_msg, hm]
    rfl
  · rcases h with ⟨hu, rfl, rfl, rfl⟩ | ⟨rfl, hfree, rfl, rfl, rfl⟩
    · exact Or.inl ⟨fun e => hu (MulAction.injective π e), rfl, rfl, rfl⟩
    · refine Or.inr ⟨rfl, ?_, rfl, ?_, ?_⟩
      · rw [Hist.smul_msg, hfree]
        rfl
      · rw [Cell.smul_view, View.smul_set]
        rfl
      · rw [Option.smul_some, Cell.smul_hist, Hist.smul_add]
        show some (Cell.hist ((π • H).add (t + 1) (π • v', π • (V ⊔ Vm).set x (t + 1)))) = _
        rw [View.smul_set]
        rfl

theorem proof_joinF_smul (π : FinPerm 𝔸) (c₁ c₂ : Cell 𝔸 𝕍) (b : Unit) (c₁' : Cell 𝔸 𝕍)
    (o₂ : Option (Cell 𝔸 𝕍)) (h : joinF c₁ c₂ b c₁' o₂) :
    joinF (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) := by
  obtain ⟨V, V', rfl, rfl, rfl, rfl⟩ := h
  exact ⟨π • V, π • V', rfl, rfl, rfl, rfl⟩

omit [DecidableEq 𝔸] in
theorem proof_allocF_smul (π : FinPerm 𝔸) (v : 𝕍) (c : Cell 𝔸 𝕍) :
    allocF (π • v) (π • c) = π • allocF v c := by
  cases c with
  | hist H => rfl
  | view V =>
    show some (Cell.hist (Hist.empty.add 0 (π • v, π • V))) =
      π • some (Cell.hist (Hist.empty.add 0 (v, V)))
    rw [Option.smul_some, Cell.smul_hist, Hist.smul_add, Hist.smul_empty]
    rfl

omit [DecidableEq 𝔸] in
theorem proof_forkF_smul (π : FinPerm 𝔸) (c : Cell 𝔸 𝕍) :
    forkF (π • c) = π • forkF c := by
  cases c <;> rfl

theorem proof_readF_fix {π : FinPerm 𝔸} {x : 𝔸} {c₁ c₂ : Cell 𝔸 𝕍} {b : 𝕍} {c₁' : Cell 𝔸 𝕍}
    {o₂ : Option (Cell 𝔸 𝕍)} (h : readF x c₁ c₂ b c₁' o₂) (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ := by
  obtain ⟨V, H, t, Vm, rfl, rfl, -, hm, rfl, rfl⟩ := h
  have hV := Cell.view_fix h₁
  obtain ⟨hb, hVm⟩ := Prod.mk.inj (Hist.smul_msg_fix (Cell.hist_fix h₂) hm)
  refine ⟨hb, ?_, by rw [Option.smul_some, h₂]⟩
  rw [Cell.smul_view, View.smul_sup, hV, hVm]

theorem proof_writeF_fix {π : FinPerm 𝔸} {x : 𝔸} {v : 𝕍} {c₁ c₂ : Cell 𝔸 𝕍} {b : Unit}
    {c₁' : Cell 𝔸 𝕍} {o₂ : Option (Cell 𝔸 𝕍)} (h : writeF x v c₁ c₂ b c₁' o₂) (hx : π x = x)
    (hv : π • v = v) (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ := by
  obtain ⟨V, H, t, rfl, rfl, -, -, rfl, rfl⟩ := h
  have hV := Cell.view_fix h₁
  have hH := Cell.hist_fix h₂
  refine ⟨rfl, ?_, ?_⟩
  · rw [Cell.smul_view, View.smul_set, hV, hx]
  · rw [Option.smul_some, Cell.smul_hist, Hist.smul_add, hH]
    show some (Cell.hist (H.add t (π • v, π • V.set x t))) = _
    rw [View.smul_set, hV, hx, hv]

theorem proof_casF_fix {π : FinPerm 𝔸} {x : 𝔸} {v v' : 𝕍} {c₁ c₂ : Cell 𝔸 𝕍} {b : Bool}
    {c₁' : Cell 𝔸 𝕍} {o₂ : Option (Cell 𝔸 𝕍)} (h : casF x v v' c₁ c₂ b c₁' o₂) (hx : π x = x)
    (hv' : π • v' = v') (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ := by
  obtain ⟨V, H, t, u, Vm, rfl, rfl, -, hm, h⟩ := h
  have hV := Cell.view_fix h₁
  have hH := Cell.hist_fix h₂
  obtain ⟨-, hVm⟩ := Prod.mk.inj (Hist.smul_msg_fix hH hm)
  rcases h with ⟨-, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · refine ⟨rfl, ?_, by rw [Option.smul_some, h₂]⟩
    rw [Cell.smul_view, View.smul_sup, hV, hVm]
  · refine ⟨rfl, ?_, ?_⟩
    · rw [Cell.smul_view, View.smul_set, View.smul_sup, hV, hVm, hx]
    · rw [Option.smul_some, Cell.smul_hist, Hist.smul_add, hH]
      show some (Cell.hist (H.add (t + 1) (π • v', π • (V ⊔ Vm).set x (t + 1)))) = _
      rw [View.smul_set, View.smul_sup, hV, hVm, hx, hv']

theorem proof_joinF_fix {π : FinPerm 𝔸} {c₁ c₂ : Cell 𝔸 𝕍} {b : Unit} {c₁' : Cell 𝔸 𝕍}
    {o₂ : Option (Cell 𝔸 𝕍)} (h : joinF c₁ c₂ b c₁' o₂) (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ := by
  obtain ⟨V, V', rfl, rfl, rfl, rfl⟩ := h
  refine ⟨rfl, ?_, rfl⟩
  rw [Cell.smul_view, View.smul_sup, Cell.view_fix h₁, Cell.view_fix h₂]

omit [DecidableEq 𝔸] in
theorem proof_allocF_fix {v : 𝕍} {c c' : Cell 𝔸 𝕍} {π : FinPerm 𝔸} (h : allocF v c = some c')
    (hc : π • c = c) (hv : π • v = v) : π • c' = c' := by
  have h1 : allocF (π • v) (π • c) = π • allocF v c := proof_allocF_smul π v c
  rw [hc, hv, h, Option.smul_some] at h1
  exact (Option.some.inj h1).symm

omit [DecidableEq 𝔸] in
theorem proof_forkF_fix {c c' : Cell 𝔸 𝕍} {π : FinPerm 𝔸} (h : forkF c = some c') (hc : π • c = c) :
    π • c' = c' := by
  have h1 : forkF (π • c) = π • forkF c := proof_forkF_smul π c
  rw [hc, h, Option.smul_some] at h1
  exact (Option.some.inj h1).symm

end RA

variable [Infinite 𝔸]

theorem RA.proof_step_read (τ x : 𝔸) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w = relStep (B := 𝕍) (Out τ x (readF x)) w := rfl

theorem RA.proof_step_write (τ x : 𝔸) (v : 𝕍) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.write, (τ, x, v)⟩ w =
      relStep (B := Unit) (Out τ x (writeF x v)) w := rfl

theorem RA.proof_step_cas (τ x : 𝔸) (v v' : 𝕍) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.cas, (τ, x, v, v')⟩ w =
      relStep (B := Bool) (Out τ x (casF x v v')) w := rfl

theorem RA.proof_step_alloc (τ : 𝔸) (v : 𝕍) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.alloc, (τ, v)⟩ w = newStep τ (supp v) (allocF v) w := rfl

theorem RA.proof_step_fork (τ : 𝔸) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.fork, τ⟩ w = newStep τ ∅ forkF w := rfl

theorem RA.proof_step_join (τ τ' : 𝔸) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.join, (τ, τ')⟩ w = relStep (B := Unit) (Out τ τ' joinF) w := rfl

theorem RA.proof_step_ch (t : Unit) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.ch, t⟩ w =
      some ({o | o = Res.mk ∅ (true, w) ∨ o = Res.mk ∅ (false, w)} :
        Set (Res 𝔸 (Bool × Store 𝔸 𝕍))) := rfl

theorem proof_ra_equivariant : (raMachine 𝔸 𝕍).Equivariant := by
  rintro π ⟨k, arg⟩ w
  cases k with
  | read =>
    obtain ⟨τ, x⟩ : 𝔸 × 𝔸 := arg
    show (raMachine 𝔸 𝕍).step ⟨RKind.read, (π τ, π x)⟩ (π • w) =
      ((raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w).map fun O => (fun o => π • o) '' O
    rw [proof_step_read, proof_step_read]
    exact relStep_out_smul π (proof_readF_smul π x) (fun c₁ c₂ b c₁' o₂ h => by
      have h' := proof_readF_smul π⁻¹ (π x) _ _ _ _ _ h
      rwa [FinPerm.inv_apply_self] at h') τ x w
  | write =>
    obtain ⟨τ, x, v⟩ : 𝔸 × 𝔸 × 𝕍 := arg
    show (raMachine 𝔸 𝕍).step ⟨RKind.write, (π τ, π x, π • v)⟩ (π • w) =
      ((raMachine 𝔸 𝕍).step ⟨RKind.write, (τ, x, v)⟩ w).map fun O => (fun o => π • o) '' O
    rw [proof_step_write, proof_step_write]
    exact relStep_out_smul π (proof_writeF_smul π x v) (fun c₁ c₂ b c₁' o₂ h => by
      have h' := proof_writeF_smul π⁻¹ (π x) (π • v) _ _ _ _ _ h
      rwa [FinPerm.inv_apply_self, inv_smul_smul] at h') τ x w
  | cas =>
    obtain ⟨τ, x, v, v'⟩ : 𝔸 × 𝔸 × 𝕍 × 𝕍 := arg
    show (raMachine 𝔸 𝕍).step ⟨RKind.cas, (π τ, π x, π • v, π • v')⟩ (π • w) =
      ((raMachine 𝔸 𝕍).step ⟨RKind.cas, (τ, x, v, v')⟩ w).map fun O => (fun o => π • o) '' O
    rw [proof_step_cas, proof_step_cas]
    exact relStep_out_smul π (proof_casF_smul π x v v') (fun c₁ c₂ b c₁' o₂ h => by
      have h' := proof_casF_smul π⁻¹ (π x) (π • v) (π • v') _ _ _ _ _ h
      rwa [FinPerm.inv_apply_self, inv_smul_smul, inv_smul_smul] at h') τ x w
  | alloc =>
    obtain ⟨τ, v⟩ : 𝔸 × 𝕍 := arg
    show (raMachine 𝔸 𝕍).step ⟨RKind.alloc, (π τ, π • v)⟩ (π • w) =
      ((raMachine 𝔸 𝕍).step ⟨RKind.alloc, (τ, v)⟩ w).map fun O => (fun o => π • o) '' O
    rw [proof_step_alloc, proof_step_alloc, ← map_supp π v]
    exact newStep_smul π (proof_allocF_smul π v) τ (supp v) w
  | fork =>
    revert arg
    intro (τ : 𝔸)
    show (raMachine 𝔸 𝕍).step ⟨RKind.fork, π τ⟩ (π • w) =
      ((raMachine 𝔸 𝕍).step ⟨RKind.fork, τ⟩ w).map fun O => (fun o => π • o) '' O
    rw [proof_step_fork, proof_step_fork]
    have h := newStep_smul π (proof_forkF_smul (𝕍 := 𝕍) π) τ ∅ w
    rwa [Finset.map_empty] at h
  | join =>
    obtain ⟨τ, τ'⟩ : 𝔸 × 𝔸 := arg
    show (raMachine 𝔸 𝕍).step ⟨RKind.join, (π τ, π τ')⟩ (π • w) =
      ((raMachine 𝔸 𝕍).step ⟨RKind.join, (τ, τ')⟩ w).map fun O => (fun o => π • o) '' O
    rw [proof_step_join, proof_step_join]
    exact relStep_out_smul π (proof_joinF_smul π) (proof_joinF_smul π⁻¹) τ τ' w
  | ch =>
    revert arg
    intro (arg : Unit)
    show (raMachine 𝔸 𝕍).step ⟨RKind.ch, arg⟩ (π • w) =
      ((raMachine 𝔸 𝕍).step ⟨RKind.ch, arg⟩ w).map fun O => (fun x => π • x) '' O
    rw [proof_step_ch, proof_step_ch]
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem RA.proof_supp_bool (b : Bool) : supp (𝔸 := 𝔸) b = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem RA.proof_act_arg_fix {k : RKind} {arg : RArg 𝔸 𝕍 k} {π : FinPerm 𝔸}
    (hπ : ∀ n ∈ supp (𝔸 := 𝔸) (⟨k, arg⟩ : (raSig 𝔸 𝕍).Act), π n = n) : π • arg = arg := by
  have h : π • (⟨k, arg⟩ : (raSig 𝔸 𝕍).Act) = ⟨k, arg⟩ := smul_eq_of_fixes_supp hπ
  have h' : (⟨k, π • arg⟩ : (raSig 𝔸 𝕍).Act) = ⟨k, arg⟩ := h
  injection h' with _ h2

theorem RA.proof_supp_val_subset_alloc (τ : 𝔸) (v : 𝕍) :
    supp (𝔸 := 𝔸) v ⊆ supp (𝔸 := 𝔸) (⟨RKind.alloc, (τ, v)⟩ : (raSig 𝔸 𝕍).Act) :=
  supp_subset fun _ hπ =>
    (Prod.mk.inj (proof_act_arg_fix (k := RKind.alloc) (arg := (τ, v))
      fun n hn => hπ n (Finset.mem_coe.2 hn))).2

theorem proof_ra_noInvent : (raMachine 𝔸 𝕍).NoInvent := by
  rintro ⟨k, arg⟩ w O hstep o ho
  cases k with
  | read =>
    obtain ⟨τ, x⟩ : 𝔸 × 𝔸 := arg
    exact out_supp (fun π _ c₁ c₂ b c₁' o₂ h h₁ h₂ => proof_readF_fix h h₁ h₂) hstep ho
  | write =>
    obtain ⟨τ, x, v⟩ : 𝔸 × 𝔸 × 𝕍 := arg
    refine out_supp (fun π hπ c₁ c₂ b c₁' o₂ h h₁ h₂ => ?_) hstep ho
    have e : π • ((τ, x, v) : 𝔸 × 𝔸 × 𝕍) = (τ, x, v) :=
      proof_act_arg_fix (k := RKind.write) hπ
    exact proof_writeF_fix h (congrArg (fun p => p.2.1) e) (congrArg (fun p => p.2.2) e) h₁ h₂
  | cas =>
    obtain ⟨τ, x, v, v'⟩ : 𝔸 × 𝔸 × 𝕍 × 𝕍 := arg
    refine out_supp (fun π hπ c₁ c₂ b c₁' o₂ h h₁ h₂ => ?_) hstep ho
    have e : π • ((τ, x, v, v') : 𝔸 × 𝔸 × 𝕍 × 𝕍) = (τ, x, v, v') :=
      proof_act_arg_fix (k := RKind.cas) hπ
    exact proof_casF_fix h (congrArg (fun p => p.2.1) e) (congrArg (fun p => p.2.2.2) e) h₁ h₂
  | alloc =>
    obtain ⟨τ, v⟩ : 𝔸 × 𝕍 := arg
    exact newStep_supp (fun c c' π h hc hπ => proof_allocF_fix h hc (smul_eq_of_fixes_supp hπ))
      (proof_supp_val_subset_alloc τ v) hstep ho
  | fork =>
    exact newStep_supp (fun c c' π h hc _ => proof_forkF_fix h hc) (Finset.empty_subset _) hstep ho
  | join =>
    obtain ⟨τ, τ'⟩ : 𝔸 × 𝔸 := arg
    exact out_supp (fun π _ c₁ c₂ b c₁' o₂ h h₁ h₂ => proof_joinF_fix h h₁ h₂) hstep ho
  | ch =>
    revert arg
    intro (t : Unit) O hstep o ho
    rw [proof_step_ch] at hstep
    obtain rfl := Option.some.inj hstep
    refine fun n hn => Finset.mem_union_right _ ?_
    rcases ho with rfl | rfl <;>
    · rw [Res.supp_mk, Finset.sdiff_empty, supp_prod] at hn
      rcases Finset.mem_union.1 hn with h | h
      · rw [proof_supp_bool] at h
        cases h
      · exact h

theorem proof_ra_localAct : ∀ a : (raSig 𝔸 𝕍).Act, (raMachine 𝔸 𝕍).LocalAct a := by
  rintro ⟨k, arg⟩
  cases k with
  | read =>
    obtain ⟨τ, x⟩ : 𝔸 × 𝔸 := arg
    exact LocalStep.localAct (out_local τ x (readF x) _)
  | write =>
    obtain ⟨τ, x, v⟩ : 𝔸 × 𝔸 × 𝕍 := arg
    exact LocalStep.localAct (out_local τ x (writeF x v) _)
  | cas =>
    obtain ⟨τ, x, v, v'⟩ : 𝔸 × 𝔸 × 𝕍 × 𝕍 := arg
    exact LocalStep.localAct (out_local τ x (casF x v v') _)
  | alloc =>
    obtain ⟨τ, v⟩ : 𝔸 × 𝕍 := arg
    exact LocalStep.localAct (newStep_local
      (fun c c' π h hc hπ => proof_allocF_fix h hc (smul_eq_of_fixes_supp hπ))
      (proof_supp_val_subset_alloc τ v))
  | fork =>
    exact LocalStep.localAct (newStep_local (fun c c' π h hc _ => proof_forkF_fix h hc)
      (Finset.empty_subset _))
  | join =>
    obtain ⟨τ, τ'⟩ : 𝔸 × 𝔸 := arg
    exact LocalStep.localAct (out_local τ τ' joinF _)
  | ch => exact (raSched (𝔸 := 𝔸) (𝕍 := 𝕍)).localAct

theorem proof_ra_not_blocked (a : (raSig 𝔸 𝕍).Act) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step a w ≠ some ∅ := by
  obtain ⟨k, arg⟩ := a
  cases k with
  | read => exact relStep_ne_empty
  | write => exact relStep_ne_empty
  | cas => exact relStep_ne_empty
  | alloc => exact newStep_ne_empty
  | fork => exact newStep_ne_empty
  | join => exact relStep_ne_empty
  | ch =>
    intro h
    have hm : Res.mk ∅ (true, w) ∈ ({o | o = Res.mk ∅ (true, w) ∨ o = Res.mk ∅ (false, w)} :
        Set (Res 𝔸 (Bool × Store 𝔸 𝕍))) := Or.inl rfl
    rw [Option.some.inj h] at hm
    exact hm

theorem RA.proof_read_ne_none_iff {τ x : 𝔸} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w ≠ none ↔
      ∃ V H t m, w.val τ = some (.view V) ∧ w.val x = some (.hist H) ∧ V.ts x ≤ t ∧
        H.msg t = some m := by
  rw [proof_step_read, relStep_ne_none]
  constructor
  · rintro ⟨b, w', -, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, Vm, rfl, rfl, ht, hm, -, -⟩, -⟩
    exact ⟨V, H, t, _, e₁, e₂, ht, hm⟩
  · rintro ⟨V, H, t, ⟨b, Vm⟩, e₁, e₂, ht, hm⟩
    refine ⟨b, _, fun e => ?_, _, _, _, _, e₁, e₂, ⟨V, H, t, Vm, rfl, rfl, ht, hm, rfl, rfl⟩, rfl⟩
    rw [e, e₂] at e₁
    cases e₁

theorem RA.proof_write_ne_none_iff {τ x : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.write, (τ, x, v)⟩ w ≠ none ↔
      ∃ V H, w.val τ = some (.view V) ∧ w.val x = some (.hist H) := by
  rw [proof_step_write, relStep_ne_none]
  constructor
  · rintro ⟨b, w', -, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, rfl, rfl, -⟩, -⟩
    exact ⟨V, H, e₁, e₂⟩
  · rintro ⟨V, H, e₁, e₂⟩
    obtain ⟨t, ht, hfree⟩ := H.exists_fresh (V.ts x)
    refine ⟨(), _, fun e => ?_, _, _, _, _, e₁, e₂, ⟨V, H, t, rfl, rfl, ht, hfree, rfl, rfl⟩, rfl⟩
    rw [e, e₂] at e₁
    cases e₁

theorem RA.proof_cas_ne_none_iff {τ x : 𝔸} {v v' : 𝕍} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.cas, (τ, x, v, v')⟩ w ≠ none ↔
      ∃ V H t m, w.val τ = some (.view V) ∧ w.val x = some (.hist H) ∧ V.ts x ≤ t ∧
        H.msg t = some m := by
  rw [proof_step_cas, relStep_ne_none]
  constructor
  · rintro ⟨b, w', -, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, u, Vm, rfl, rfl, ht, hm, -⟩, -⟩
    exact ⟨V, H, t, _, e₁, e₂, ht, hm⟩
  · rintro ⟨V, H, t, m, e₁, e₂, ht, hm⟩
    obtain ⟨T, hT, hlast, hmax⟩ := H.exists_last (t := t) (by rw [hm]; exact Option.some_ne_none _)
    have hne : τ ≠ x := fun e => by
      rw [e, e₂] at e₁
      cases e₁
    have hfree : H.msg (T + 1) = none := by
      by_contra h
      have := hmax _ h
      omega
    cases hT' : H.msg T with
    | none => exact (hlast hT').elim
    | some m' =>
      obtain ⟨u, Vm⟩ := m'
      by_cases hu : u = v
      · exact ⟨true, _, hne, _, _, _, _, e₁, e₂,
          ⟨V, H, T, u, Vm, rfl, rfl, ht.trans hT, hT', Or.inr ⟨hu, hfree, rfl, rfl, rfl⟩⟩, rfl⟩
      · exact ⟨false, _, hne, _, _, _, _, e₁, e₂,
          ⟨V, H, T, u, Vm, rfl, rfl, ht.trans hT, hT', Or.inl ⟨hu, rfl, rfl, rfl⟩⟩, rfl⟩

theorem RA.proof_join_ne_none_iff {τ τ' : 𝔸} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.join, (τ, τ')⟩ w ≠ none ↔
      τ ≠ τ' ∧ ∃ V V', w.val τ = some (.view V) ∧ w.val τ' = some (.view V') := by
  rw [proof_step_join, relStep_ne_none]
  constructor
  · rintro ⟨b, w', hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, V', rfl, rfl, -⟩, -⟩
    exact ⟨hne, V, V', e₁, e₂⟩
  · rintro ⟨hne, V, V', e₁, e₂⟩
    exact ⟨(), _, hne, _, _, _, _, e₁, e₂, ⟨V, V', rfl, rfl, rfl, rfl⟩, rfl⟩

theorem RA.proof_alloc_ne_none_iff {τ : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.alloc, (τ, v)⟩ w ≠ none ↔ ∃ V, w.val τ = some (.view V) := by
  rw [proof_step_alloc, newStep_ne_none]
  constructor
  · rintro ⟨c, c', e, e'⟩
    cases c with
    | hist H => cases e'
    | view V => exact ⟨V, e⟩
  · rintro ⟨V, e⟩
    exact ⟨_, _, e, rfl⟩

theorem RA.proof_fork_ne_none_iff {τ : 𝔸} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.fork, τ⟩ w ≠ none ↔ ∃ V, w.val τ = some (.view V) := by
  rw [proof_step_fork, newStep_ne_none]
  constructor
  · rintro ⟨c, c', e, e'⟩
    cases c with
    | hist H => cases e'
    | view V => exact ⟨V, e⟩
  · rintro ⟨V, e⟩
    exact ⟨_, _, e, rfl⟩

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
theorem RA.proof_twoMsg_out {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) {t : ℕ} {Vm : View 𝔸}
    (hm : ((Hist.empty.add 0 (v, View.zero)).add 1 (v, View.zero.set x 1) : Hist 𝔸 𝕍).msg t =
      some (v, Vm)) :
    ∃ w', Out τ x (readF x) (twoMsg τ x v) v w' ∧
      w'.val τ = some (.view (View.zero ⊔ Vm)) := by
  refine ⟨_, ⟨hne, _, _, _, _, Store.put_val_self _ _ _, ?_,
    ⟨View.zero, _, t, Vm, rfl, rfl, Nat.zero_le _, hm, rfl, rfl⟩, rfl⟩, Store.put_val_self _ _ _⟩
  unfold twoMsg
  rw [Store.put_val_ne _ _ hne.symm, Store.put_val_self]

theorem RA.proof_read_not_det {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) :
    ∃ (w : Store 𝔸 𝕍) (O : Set (Res 𝔸 (𝕍 × Store 𝔸 𝕍))) (o₁ o₂ : Res 𝔸 (𝕍 × Store 𝔸 𝕍)),
      (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w = some O ∧ o₁ ∈ O ∧ o₂ ∈ O ∧ o₁ ≠ o₂ := by
  obtain ⟨w₀, h₀, e₀⟩ := proof_twoMsg_out hne v (t := 0) (Vm := View.zero)
    (by rw [Hist.add_msg_ne _ _ (by omega), Hist.add_msg_self])
  obtain ⟨w₁, h₁, e₁⟩ := proof_twoMsg_out hne v (t := 1) (Vm := View.zero.set x 1)
    (Hist.add_msg_self _ _ _)
  refine ⟨twoMsg τ x v, _, Res.mk ∅ (v, w₀), Res.mk ∅ (v, w₁),
    (proof_step_read τ x _).trans (relStep_some ⟨v, w₀, h₀⟩), ⟨v, w₀, h₀, rfl⟩, ⟨v, w₁, h₁, rfl⟩, ?_⟩
  intro e
  obtain ⟨e', -⟩ := Res.eq_of_mk_eq_mk_empty e
  have e₂ : w₀ = w₁ := (Prod.mk.inj e').2
  rw [e₂, e₁] at e₀
  have e₃ := congrArg (fun V : View 𝔸 => V.ts x) (Cell.view.inj (Option.some.inj e₀))
  simp at e₃

theorem RA.proof_read_not_ro {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) :
    ∃ (w : Store 𝔸 𝕍) (O : Set (Res 𝔸 (𝕍 × Store 𝔸 𝕍))) (w' : Store 𝔸 𝕍),
      (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w = some O ∧ Res.mk ∅ (v, w') ∈ O ∧ w' ≠ w := by
  obtain ⟨w₁, h₁, e₁⟩ := proof_twoMsg_out hne v (t := 1) (Vm := View.zero.set x 1)
    (Hist.add_msg_self _ _ _)
  refine ⟨twoMsg τ x v, _, w₁, (proof_step_read τ x _).trans (relStep_some ⟨v, w₁, h₁⟩),
    ⟨v, w₁, h₁, rfl⟩, ?_⟩
  intro e
  have e₀ : (twoMsg τ x v).val τ = some (.view View.zero) := Store.put_val_self _ _ _
  rw [← e, e₁] at e₀
  have e₃ := congrArg (fun V : View 𝔸 => V.ts x) (Cell.view.inj (Option.some.inj e₀))
  simp at e₃

end SSA
