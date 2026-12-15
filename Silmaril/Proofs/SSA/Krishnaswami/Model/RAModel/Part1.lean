module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

omit [DecidableEq 𝔸] in
theorem Cell.proof_hasView_of_smul {π : FinPerm 𝔸} {c : Cell 𝔸 𝕍} {V : View 𝔸}
    (h : (π • c).HasView V) : c.HasView (π⁻¹ • V) := by
  cases c with
  | view V₀ =>
    have h' : V = π • V₀ := h
    show π⁻¹ • V = V₀
    rw [h', inv_smul_smul]
  | hist H =>
    obtain ⟨t, v, e⟩ := h
    rw [Hist.smul_msg] at e
    cases e' : H.msg t with
    | none => rw [e'] at e; cases e
    | some m =>
      obtain ⟨v₀, V₀⟩ := m
      rw [e'] at e
      have e₂ : π • V₀ = V := (Prod.mk.inj (Option.some.inj e)).2
      refine ⟨t, v₀, ?_⟩
      rw [e', ← e₂, inv_smul_smul]

omit [DecidableEq 𝔸] in
theorem WF.proof_smul (π : FinPerm 𝔸) {w : Store 𝔸 𝕍} (hw : WF w) : WF (π • w) := by
  intro a c V ea hv y H ey
  rw [Store.smul_val] at ea ey
  cases e₁ : w.val (π⁻¹ a) with
  | none => rw [e₁] at ea; cases ea
  | some c₀ =>
    rw [e₁] at ea
    obtain rfl : π • c₀ = c := Option.some.inj ea
    cases e₂ : w.val (π⁻¹ y) with
    | none => rw [e₂] at ey; cases ey
    | some d =>
      rw [e₂] at ey
      have hd : π • d = Cell.hist H := Option.some.inj ey
      cases d with
      | view U => cases hd
      | hist H₀ =>
        obtain rfl : π • H₀ = H := Cell.hist.inj hd
        have h1 := hw _ c₀ (π⁻¹ • V) e₁ (Cell.proof_hasView_of_smul hv) (π⁻¹ y) H₀ e₂
        rw [View.smul_ts_apply] at h1
        intro h2
        rw [Hist.smul_msg] at h2
        cases e₃ : H₀.msg (V.ts y) with
        | none => exact h1 e₃
        | some m => rw [e₃] at h2; cases h2

omit [Nominal 𝔸 𝕍] in
theorem proof_upd_self (σ : 𝔸 → Option 𝕍) (x : 𝔸) (o : Option 𝕍) : upd σ x o x = o := ifp rfl

omit [Nominal 𝔸 𝕍] in
theorem proof_upd_ne (σ : 𝔸 → Option 𝕍) {x y : 𝔸} (o : Option 𝕍) (h : y ≠ x) : upd σ x o y = σ y :=
  ifn h

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] in
theorem proof_hunion_apply (σ₁ σ₂ : 𝔸 → Option 𝕍) (y : 𝔸) : hunion σ₁ σ₂ y = (σ₁ y).or (σ₂ y) := rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] in
theorem SC.proof_current {w : Store 𝔸 𝕍} {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (h : SC w τ σ) : Current w τ := by
  obtain ⟨V, e, hτ, hall⟩ := h
  refine ⟨V, e, fun y H ey => ?_⟩
  have hy : y ≠ τ := fun e' => by
    rw [e', e] at ey
    cases ey
  rcases hall y hy with ⟨-, hn⟩ | ⟨v, H', Vm, -, eH, hl, -⟩
  · rw [hn] at ey
    cases ey
  · obtain rfl : H' = H := Cell.hist.inj (Option.some.inj (eH.symm.trans ey))
    exact hl

omit [DecidableEq 𝔸] in
theorem Hist.proof_last_smul {π : FinPerm 𝔸} {H : Hist 𝔸 𝕍} {T : ℕ} (h : H.Last T) :
    (π • H).Last T := by
  have key : ∀ t, (π • H).msg t ≠ none → H.msg t ≠ none := fun t ht e => by
    rw [Hist.smul_msg, e] at ht
    exact ht rfl
  refine ⟨fun e => ?_, fun t ht => h.2 t (key t ht)⟩
  rw [Hist.smul_msg] at e
  cases e' : H.msg T with
  | none => exact h.1 e'
  | some m => rw [e'] at e; cases e

omit [DecidableEq 𝔸] in
theorem SC.proof_smul (π : FinPerm 𝔸) {w : Store 𝔸 𝕍} {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (h : SC w τ σ) :
    SC (π • w) (π τ) (fun y => π • σ (π⁻¹ y)) := by
  obtain ⟨V, e, hτ, hall⟩ := h
  refine ⟨π • V, ?_, ?_, fun y hy => ?_⟩
  · rw [Store.smul_val_apply, e]
    rfl
  · show π • σ (π⁻¹ (π τ)) = none
    rw [FinPerm.inv_apply_self, hτ]
    rfl
  · have hy' : π⁻¹ y ≠ τ := fun e' => hy (by rw [← e', FinPerm.apply_inv_self])
    rw [Store.smul_val, View.smul_ts]
    beta_reduce
    rcases hall _ hy' with ⟨h1, h2⟩ | ⟨v, H, Vm, h1, h2, h3, h4⟩
    · left
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
    · right
      refine ⟨π • v, π • H, π • Vm, ?_, ?_, Hist.proof_last_smul h3, ?_⟩
      · show π • σ (π⁻¹ y) = some (π • v)
        rw [h1]
        rfl
      · rw [h2]
        rfl
      · rw [Hist.smul_msg, h4]
        rfl

theorem SC.proof_smul_fix {π : FinPerm 𝔸} {s : Finset 𝔸} {w : Store 𝔸 𝕍} {τ : 𝔸}
    {σ : 𝔸 → Option 𝕍} (hσ : FunSupports (↑s : Set 𝔸) σ) (hπ : ∀ a ∈ (↑s : Set 𝔸), π a = a)
    (h : SC w τ σ) : SC (π • w) (π τ) σ := by
  have h1 := h.proof_smul π
  have e : (fun y => π • σ (π⁻¹ y)) = σ := funext fun y => by
    rw [hσ π hπ (π⁻¹ y)]
    show σ (π (π⁻¹ y)) = σ y
    rw [FinPerm.apply_inv_self]
  rwa [e] at h1

omit [Nominal 𝔸 𝕍] in
theorem proof_sup_ts_of_last {w : Store 𝔸 𝕍} (hw : WF w) {a : 𝔸} {c : Cell 𝔸 𝕍} {U V : View 𝔸}
    (ea : w.val a = some c) (hU : c.HasView U) {y : 𝔸} {H : Hist 𝔸 𝕍}
    (ey : w.val y = some (.hist H)) (hl : H.Last (V.ts y)) : (V ⊔ U).ts y = V.ts y := by
  rw [View.sup_ts]
  exact Nat.max_eq_left (hl.2 _ (hw a c U ea hU y H ey))

omit [Nominal 𝔸 𝕍] in
theorem SC.proof_read {τ x : 𝔸} {w w' : Store 𝔸 𝕍} {b : 𝕍} {σ : 𝔸 → Option 𝕍} (hw : WF w)
    (hc : SC w τ σ) (h : Out τ x (readF x) w b w') : σ x = some b ∧ SC w' τ σ := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, Vm, rfl, rfl, ht, hm, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨V₀, e₀, hτ, hall⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e₁))
  have hx : x ≠ τ := Ne.symm hne
  have hval : σ x = some b := by
    rcases hall x hx with ⟨-, hn⟩ | ⟨v, H', Vm', hσ, eH, hl, hmsg⟩
    · rw [hn] at e₂
      cases e₂
    · obtain rfl : H' = H := Cell.hist.inj (Option.some.inj (eH.symm.trans e₂))
      have ht' : t = V₀.ts x :=
        Nat.le_antisymm (hl.2 t (by rw [hm]; exact Option.some_ne_none _)) ht
      rw [ht', hmsg] at hm
      rw [hσ]
      exact congrArg some (Prod.mk.inj (Option.some.inj hm)).1
  refine ⟨hval, V₀ ⊔ Vm, Store.put_val_self _ _ _, hτ, fun y hy => ?_⟩
  have ey : ((w.put x (some (.hist H))).put τ (some (.view (V₀ ⊔ Vm)))).val y = w.val y := by
    rw [Store.put_val_ne _ _ hy]
    by_cases e : y = x
    · rw [e, Store.put_val_self, e₂]
    · rw [Store.put_val_ne _ _ e]
  rw [ey]
  rcases hall y hy with hn | ⟨v, H', Vm', hσ, eH, hl, hmsg⟩
  · exact Or.inl hn
  · have e := proof_sup_ts_of_last hw e₂ ⟨t, b, hm⟩ eH hl
    exact Or.inr ⟨v, H', Vm', hσ, eH, by rw [e]; exact hl, by rw [e]; exact hmsg⟩

omit [Nominal 𝔸 𝕍] in
theorem SC.proof_write {τ x : 𝔸} {v : 𝕍} {w w' : Store 𝔸 𝕍} {b : Unit} {σ : 𝔸 → Option 𝕍}
    (hc : SC w τ σ) (h : Out τ x (writeF x v) w b w') : SC w' τ (upd σ x (some v)) := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, rfl, rfl, ht, hfree, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨V₀, e₀, hτ, hall⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e₁))
  have hx : x ≠ τ := Ne.symm hne
  refine ⟨V₀.set x t, Store.put_val_self _ _ _, by rw [proof_upd_ne _ _ hne]; exact hτ, fun y hy => ?_⟩
  rw [Store.put_val_ne _ _ hy]
  by_cases e : y = x
  · right
    rw [e, Store.put_val_self, proof_upd_self, View.set_ts_self]
    refine ⟨v, _, _, rfl, rfl, ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _,
      fun t' ht' => ?_⟩, Hist.add_msg_self _ _ _⟩
    rw [Hist.add_msg] at ht'
    by_cases e' : t' = t
    · exact Nat.le_of_eq e'
    · rw [ifn e'] at ht'
      rcases hall x hx with ⟨-, hn⟩ | ⟨v₀, H', Vm', -, eH, hl, -⟩
      · rw [hn] at e₂
        cases e₂
      · obtain rfl : H' = H := Cell.hist.inj (Option.some.inj (eH.symm.trans e₂))
        have := hl.2 t' ht'
        omega
  · rw [Store.put_val_ne _ _ e, proof_upd_ne _ _ e, View.set_ts_ne _ _ e]
    exact hall y hy

omit [Nominal 𝔸 𝕍] in
theorem SC.proof_cas {τ x : 𝔸} {v v' : 𝕍} {w w' : Store 𝔸 𝕍} {b : Bool} {σ : 𝔸 → Option 𝕍}
    (hw : WF w) (hc : SC w τ σ) (h : Out τ x (casF x v v') w b w') :
    ∃ u, σ x = some u ∧ ((b = false ∧ u ≠ v ∧ SC w' τ σ) ∨
      (b = true ∧ u = v ∧ SC w' τ (upd σ x (some v')))) := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, H, t, u, Vm, rfl, rfl, ht, hm, hcase⟩, rfl⟩ := h
  obtain ⟨V₀, e₀, hτ, hall⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e₀.symm.trans e₁))
  have hx : x ≠ τ := Ne.symm hne
  obtain ⟨hval, hlx, ht'⟩ : σ x = some u ∧ H.Last (V₀.ts x) ∧ t = V₀.ts x := by
    rcases hall x hx with ⟨-, hn⟩ | ⟨v₀, H', Vm', hσ, eH, hl, hmsg⟩
    · rw [hn] at e₂
      cases e₂
    · obtain rfl : H' = H := Cell.hist.inj (Option.some.inj (eH.symm.trans e₂))
      have ht' : t = V₀.ts x :=
        Nat.le_antisymm (hl.2 t (by rw [hm]; exact Option.some_ne_none _)) ht
      refine ⟨?_, hl, ht'⟩
      rw [ht', hmsg] at hm
      rw [hσ]
      exact congrArg some (Prod.mk.inj (Option.some.inj hm)).1
  refine ⟨u, hval, ?_⟩
  rcases hcase with ⟨hu, rfl, rfl, rfl⟩ | ⟨hu, hfree, rfl, rfl, rfl⟩
  · refine Or.inl ⟨rfl, hu, V₀ ⊔ Vm, Store.put_val_self _ _ _, hτ, fun y hy => ?_⟩
    have ey : ((w.put x (some (.hist H))).put τ (some (.view (V₀ ⊔ Vm)))).val y = w.val y := by
      rw [Store.put_val_ne _ _ hy]
      by_cases e : y = x
      · rw [e, Store.put_val_self, e₂]
      · rw [Store.put_val_ne _ _ e]
    rw [ey]
    rcases hall y hy with hn | ⟨v₀, H', Vm', hσ, eH, hl, hmsg⟩
    · exact Or.inl hn
    · have e := proof_sup_ts_of_last hw e₂ ⟨t, u, hm⟩ eH hl
      exact Or.inr ⟨v₀, H', Vm', hσ, eH, by rw [e]; exact hl, by rw [e]; exact hmsg⟩
  · refine Or.inr ⟨rfl, hu, (V₀ ⊔ Vm).set x (t + 1), Store.put_val_self _ _ _,
      by rw [proof_upd_ne _ _ hne]; exact hτ, fun y hy => ?_⟩
    rw [Store.put_val_ne _ _ hy]
    by_cases e : y = x
    · right
      rw [e, Store.put_val_self, proof_upd_self, View.set_ts_self]
      refine ⟨v', _, _, rfl, rfl, ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _,
        fun t' ht'' => ?_⟩, Hist.add_msg_self _ _ _⟩
      rw [Hist.add_msg] at ht''
      by_cases e' : t' = t + 1
      · exact Nat.le_of_eq e'
      · rw [ifn e'] at ht''
        have := hlx.2 t' ht''
        omega
    · rw [Store.put_val_ne _ _ e, proof_upd_ne _ _ e, View.set_ts_ne _ _ e]
      rcases hall y hy with hn | ⟨v₀, H', Vm', hσ, eH, hl, hmsg⟩
      · exact Or.inl hn
      · have e'' := proof_sup_ts_of_last hw e₂ ⟨t, u, hm⟩ eH hl
        exact Or.inr ⟨v₀, H', Vm', hσ, eH, by rw [e'']; exact hl, by rw [e'']; exact hmsg⟩

omit [Nominal 𝔸 𝕍] in
theorem SC.proof_sync {τ l : 𝔸} {h p w w' : Store 𝔸 𝕍} {b : Unit} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hw : WF w) (hj : Store.IsJoin h p w) (h₁ : SC h τ σ₁) (h₂ : SC p l σ₂)
    (ho : Out l τ joinF w b w') : SC w' l (hunion σ₁ σ₂) := by
  obtain ⟨hne, c₁, c₂, c₁', o₂, e₁, e₂, ⟨V, V', rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨V₁, f₁, hτ₁, hall₁⟩ := h₁
  obtain ⟨V₂, f₂, hl₂, hall₂⟩ := h₂
  have hjv : ∀ {a : 𝔸} {c : Cell 𝔸 𝕍}, h.val a = some c → w.val a = some c := fun {a c} e => by
    rw [hj.2, Store.union_val, e]
    rfl
  have hjp : ∀ {a : 𝔸} {c : Cell 𝔸 𝕍}, p.val a = some c → w.val a = some c := fun {a c} e => by
    have hn : h.val a = none := by
      rcases hj.1 a with h0 | h0
      · exact h0
      · rw [h0] at e
        cases e
    rw [hj.2, Store.union_val, hn, e]
    rfl
  obtain rfl : V₁ = V' := Cell.view.inj (Option.some.inj ((hjv f₁).symm.trans e₂))
  obtain rfl : V₂ = V := Cell.view.inj (Option.some.inj ((hjp f₂).symm.trans e₁))
  have hpτ : p.val τ = none := by
    rcases hj.1 τ with h0 | h0
    · rw [h0] at f₁
      cases f₁
    · exact h0
  have hhl : h.val l = none := by
    rcases hj.1 l with h0 | h0
    · exact h0
    · rw [h0] at f₂
      cases f₂
  have hσ₁l : σ₁ l = none := by
    rcases hall₁ l hne with ⟨h0, -⟩ | ⟨v, H, Vm, -, eH, -⟩
    · exact h0
    · rw [hhl] at eH
      cases eH
  have hσ₂τ : σ₂ τ = none := by
    rcases hall₂ τ (Ne.symm hne) with ⟨h0, -⟩ | ⟨v, H, Vm, -, eH, -⟩
    · exact h0
    · rw [hpτ] at eH
      cases eH
  refine ⟨V₂ ⊔ V₁, Store.put_val_self _ _ _, by rw [proof_hunion_apply, hσ₁l, hl₂]; rfl, fun y hy => ?_⟩
  rw [Store.put_val_ne _ _ hy, proof_hunion_apply]
  by_cases e : y = τ
  · left
    rw [e, Store.put_val_self, hτ₁, hσ₂τ]
    exact ⟨rfl, rfl⟩
  · rw [Store.put_val_ne _ _ e]
    rcases hall₁ y e with ⟨n₁, m₁⟩ | ⟨v, H, Vm, s₁, eH, hl, hmsg⟩
    · rcases hall₂ y hy with ⟨n₂, m₂⟩ | ⟨v, H, Vm, s₂, eH, hl, hmsg⟩
      · left
        rw [n₁, n₂, hj.2, Store.union_val, m₁, m₂]
        exact ⟨rfl, rfl⟩
      · right
        have e' : (V₂ ⊔ V₁).ts y = V₂.ts y := proof_sup_ts_of_last hw e₂ rfl (hjp eH) hl
        refine ⟨v, H, Vm, by rw [n₁, s₂]; rfl, hjp eH, by rw [e']; exact hl,
          by rw [e']; exact hmsg⟩
    · right
      have e' : (V₂ ⊔ V₁).ts y = V₁.ts y := by
        rw [View.sup_ts]
        exact Nat.max_eq_right (hl.2 _ (hw l _ V₂ e₁ rfl y H (hjv eH)))
      refine ⟨v, H, Vm, by rw [s₁]; rfl, hjv eH, by rw [e']; exact hl, by rw [e']; exact hmsg⟩

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸]

namespace RA

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem proof_hunion_none {σ₁ σ₂ : 𝔸 → Option 𝕍} {y : 𝔸} (h : hunion σ₁ σ₂ y = none) :
    σ₁ y = none ∧ σ₂ y = none := by
  rw [proof_hunion_apply] at h
  cases e₁ : σ₁ y with
  | none => rw [e₁] at h; exact ⟨rfl, h⟩
  | some v => rw [e₁] at h; cases h

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem proof_hunion_left {σ₁ σ₂ : 𝔸 → Option 𝕍} {y : 𝔸} (h : σ₂ y = none) :
    hunion σ₁ σ₂ y = σ₁ y := by
  rw [proof_hunion_apply, h]
  cases σ₁ y <;> rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem proof_hunion_right {σ₁ σ₂ : 𝔸 → Option 𝕍} {y : 𝔸} (h : σ₁ y = none) :
    hunion σ₁ σ₂ y = σ₂ y := by
  rw [proof_hunion_apply, h]
  rfl

theorem SC.proof_dom {w : Store 𝔸 𝕍} {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (h : SC w τ σ) {y : 𝔸}
    (hy : σ y ≠ none) : y ∈ supp (𝔸 := 𝔸) w := by
  obtain ⟨V, e, hτ, hall⟩ := h
  have hne : y ≠ τ := fun e' => hy (e' ▸ hτ)
  rcases hall y hne with ⟨h0, -⟩ | ⟨v, H, Vm, -, eH, -⟩
  · exact (hy h0).elim
  · exact Store.mem_supp_of_val eH

theorem proof_funSupports_of_dom {σ : 𝔸 → Option 𝕍} {D : Finset 𝔸} (hD : ∀ y, σ y ≠ none → y ∈ D) :
    FunSupports (↑(D ∪ D.biUnion fun y => supp (σ y)) : Set 𝔸) σ := by
  intro π hπ y
  have hfix : ∀ z, σ z ≠ none → π z = z := fun z hz =>
    hπ z (Finset.mem_coe.2 (Finset.mem_union_left _ (hD z hz)))
  show π • σ y = σ (π y)
  by_cases hy : σ y = none
  · have h0 : σ (π y) = none := by
      by_contra hn
      have h1 : π (π y) = π y := hfix _ hn
      have h2 : π y = y := π.injective h1
      rw [h2] at hn
      exact hn hy
    rw [hy, h0]
    rfl
  · rw [hfix y hy]
    exact smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨y, hD y hy, ha⟩)))

theorem proof_funSupports_upd {s : Finset 𝔸} {σ : 𝔸 → Option 𝕍} (hσ : FunSupports (↑s : Set 𝔸) σ)
    (x : 𝔸) (v : 𝕍) : FunSupports (↑(s ∪ {x} ∪ supp v) : Set 𝔸) (upd σ x (some v)) := by
  intro π hπ y
  have hx : π x = x := hπ x (by simp)
  have hv : π • v = v := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
  show π • upd σ x (some v) y = upd σ x (some v) (π y)
  by_cases e : y = x
  · rw [e, hx, proof_upd_self, Option.smul_some, hv]
  · have e' : π y ≠ x := fun h => e (π.injective (h.trans hx.symm))
    rw [proof_upd_ne _ _ e, proof_upd_ne _ _ e']
    exact hσ π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) y

omit [Infinite 𝔸] in
theorem proof_funSupports_hunion {s₁ s₂ : Finset 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (h₁ : FunSupports (↑s₁ : Set 𝔸) σ₁) (h₂ : FunSupports (↑s₂ : Set 𝔸) σ₂) :
    FunSupports (↑(s₁ ∪ s₂) : Set 𝔸) (hunion σ₁ σ₂) := by
  intro π hπ y
  have e₁ : π • σ₁ y = σ₁ (π y) := h₁ π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) y
  have e₂ : π • σ₂ y = σ₂ (π y) := h₂ π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) y
  show π • hunion σ₁ σ₂ y = hunion σ₁ σ₂ (π y)
  rw [proof_hunion_apply, proof_hunion_apply, ← e₁, ← e₂]
  cases σ₁ y <;> rfl

omit [Nominal 𝔸 𝕍] in
theorem proof_supports_eq_and {B W : Type*} [Nominal 𝔸 B] [MulAction (FinPerm 𝔸) W] {s : Finset 𝔸}
    {A : Set W} (hA : Supports (↑s : Set 𝔸) A) (v : B) :
    Supports (↑(s ∪ supp v) : Set 𝔸) {q : B × W | q.1 = v ∧ q.2 ∈ A} :=
  supports_set fun π hπ q hq => ⟨by
    show π • q.1 = v
    rw [hq.1]
    exact smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha]),
    Supports.smul_mem hA (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) hq.2⟩

open Classical in
omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem Store.proof_filter_pos {w : Store 𝔸 𝕍} {p : 𝔸 → Prop} {a : 𝔸} (h : p a) :
    (w.filter p).val a = w.val a := ite_eq_left h

open Classical in
omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem Store.proof_filter_neg {w : Store 𝔸 𝕍} {p : 𝔸 → Prop} {a : 𝔸} (h : ¬ p a) :
    (w.filter p).val a = none := ite_eq_right h

omit [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem Store.proof_filter_join (w : Store 𝔸 𝕍) (p : 𝔸 → Prop) :
    Store.IsJoin (w.filter p) (w.filter fun a => ¬ p a) w := by
  refine ⟨fun a => ?_, Store.ext_val (funext fun a => ?_)⟩
  · by_cases h : p a
    · exact Or.inr (Store.proof_filter_neg (not_not.2 h))
    · exact Or.inl (Store.proof_filter_neg h)
  · rw [Store.union_val]
    by_cases h : p a
    · rw [Store.proof_filter_pos h, Store.proof_filter_neg (p := fun a => ¬ p a) (not_not.2 h)]
      cases w.val a <;> rfl
    · rw [Store.proof_filter_neg h, Store.proof_filter_pos (p := fun a => ¬ p a) h]
      rfl

omit [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem SC.proof_split {w : Store 𝔸 𝕍} {l n : 𝔸} {V : View 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hsep : ∀ y, σ₁ y = none ∨ σ₂ y = none) (hc : SC w l (hunion σ₁ σ₂))
    (hV : w.val l = some (.view V)) (hn : w.val n = none) :
    ∃ h p, Store.IsJoin h p (w.put n (some (.view V))) ∧ SC h n σ₁ ∧ SC p l σ₂ := by
  obtain ⟨V₀, e, hl, hall⟩ := hc
  obtain rfl : V₀ = V := Cell.view.inj (Option.some.inj (e.symm.trans hV))
  obtain ⟨hl₁, hl₂⟩ := proof_hunion_none hl
  have hnl : n ≠ l := fun e' => by
    rw [e', hV] at hn
    cases hn
  obtain ⟨hn₁, hn₂⟩ : σ₁ n = none ∧ σ₂ n = none := by
    rcases hall n hnl with ⟨h0, -⟩ | ⟨v, H, Vm, -, eH, -⟩
    · exact proof_hunion_none h0
    · rw [hn] at eH
      cases eH
  let P : 𝔸 → Prop := fun a => a = n ∨ σ₁ a ≠ none
  have hput : ∀ {y : 𝔸}, y ≠ n → (w.put n (some (.view V₀))).val y = w.val y :=
    fun hy => Store.put_val_ne _ _ hy
  refine ⟨_, _, Store.proof_filter_join _ P, ⟨V₀, ?_, hn₁, fun y hy => ?_⟩, ⟨V₀, ?_, hl₂, fun y hy => ?_⟩⟩
  · rw [Store.proof_filter_pos (p := P) (Or.inl rfl), Store.put_val_self]
  · by_cases hy1 : σ₁ y = none
    · exact Or.inl ⟨hy1, Store.proof_filter_neg (p := P) fun h => h.elim hy fun h' => h' hy1⟩
    · have hyl : y ≠ l := fun e' => hy1 (e' ▸ hl₁)
      have h2 : σ₂ y = none := (hsep y).resolve_left hy1
      rcases hall y hyl with ⟨h0, -⟩ | ⟨v, H, Vm, hσ, eH, hlast, hmsg⟩
      · exact (hy1 (proof_hunion_none h0).1).elim
      · rw [proof_hunion_left h2] at hσ
        exact Or.inr ⟨v, H, Vm, hσ, by rw [Store.proof_filter_pos (p := P) (Or.inr hy1), hput hy]; exact eH,
          hlast, hmsg⟩
  · rw [Store.proof_filter_pos (p := fun a => ¬ P a) (fun h => h.elim (Ne.symm hnl) fun h' => h' hl₁),
      hput (Ne.symm hnl)]
    exact e
  · by_cases hP : P y
    · refine Or.inl ⟨?_, Store.proof_filter_neg (p := fun a => ¬ P a) (not_not.2 hP)⟩
      rcases hP with rfl | h1
      · exact hn₂
      · exact (hsep y).resolve_left h1
    · have hyn : y ≠ n := fun e' => hP (Or.inl e')
      have h1 : σ₁ y = none := by
        by_contra h'
        exact hP (Or.inr h')
      rw [Store.proof_filter_pos (p := fun a => ¬ P a) hP, hput hyn]
      rcases hall y hy with ⟨h0, h0'⟩ | ⟨v, H, Vm, hσ, eH, hlast, hmsg⟩
      · exact Or.inl ⟨(proof_hunion_none h0).2, h0'⟩
      · rw [proof_hunion_right h1] at hσ
        exact Or.inr ⟨v, H, Vm, hσ, eH, hlast, hmsg⟩

end RA

end SSA
