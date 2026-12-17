module

public import Silmaril.SSA.BasePreservation.InlineModel.Selector.Defs

/-! # Commuting fresh replies and excluding an ordinary allocation congruence

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {γ : (model N).env Γ} {r : RTm (model N) Γ l .reg} {q z d : N}
local notation "Md" => model N

omit [DecidableEq N] [Infinite N] in
theorem Cof.mono {P Q : N → Prop} (t : Cof P) (h : ∀ b, P b → Q b) : Cof Q :=
  let ⟨K, ht⟩ := t
  ⟨K, fun x hx => h x (ht x hx)⟩

omit [DecidableEq N] [Infinite N] in
theorem cof_congr {P Q : N → Prop} (h : ∀ b, P b ↔ Q b) : Cof P ↔ Cof Q :=
  ⟨fun e => e.mono (fun b => (h b).mp), fun e => e.mono (fun b => (h b).mpr)⟩

theorem Cof.some {P : N → Prop} (t : Cof P) (s : Finset N) : ∃ b ∉ s, P b := by
  obtain ⟨K, ht⟩ := t
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (K ∪ s)
  rw [Finset.mem_union, not_or] at hb
  exact ⟨b, hb.2, ht _ hb.1⟩

omit [DecidableEq N] [Infinite N] in
theorem Cof.move {P Q : N → Prop} (t : Cof P) (π : FinPerm N) (h : ∀ b, P b → Q (π b)) : Cof Q := by
  obtain ⟨K, ht⟩ := t
  refine ⟨K.map π.toEmbedding, fun b hb => ?_⟩
  rw [FinPerm.mem_map] at hb
  simpa only [FinPerm.apply_inv_self] using h _ (ht _ hb)

theorem fresh_iff {P : N → Prop} {s : Finset N}
    (h : ∀ π : FinPerm N, (∀ a ∈ s, π a = a) → ∀ b, P b → P (π b))
    {a : N} (ha : a ∉ s) : Cof P ↔ P a := by
  have uniform {b c} (hb : b ∉ s) (hc : c ∉ s) (p : P b) : P c := by
    have e := h (FinPerm.swap b c) (fun _ hy =>
      FinPerm.swap_apply_of_ne_of_ne (fun t => hb (t ▸ hy)) (fun t => hc (t ▸ hy))) b p
    rwa [FinPerm.swap_apply_left] at e
  constructor
  · intro k
    obtain ⟨b, hb, p⟩ := k.some s
    exact uniform hb ha p
  · exact fun k => ⟨s, fun _ h => uniform ha h k⟩

theorem commute {P : N → N → Prop} {s : Finset N}
    (h : ∀ π : FinPerm N, (∀ a ∈ s, π a = a) → ∀ b c, P b c → P (π b) (π c)) :
    Cof (fun b => Cof (P b)) ↔ Cof (fun c => Cof (fun b => P b c)) := by
  have go (P : N → N → Prop)
      (h : ∀ π : FinPerm N, (∀ a ∈ s, π a = a) → ∀ b c, P b c → P (π b) (π c))
      (p : Cof (fun b => Cof (P b))) : Cof (fun c => Cof (fun b => P b c)) := by
    refine ⟨s, fun c hc => ⟨insert c s, fun b hb => ?_⟩⟩
    rw [Finset.mem_insert, not_or] at hb
    have pb : Cof (P b) := (fresh_iff (fun π hf x v => v.move π (h π hf x)) hb.2).mp p
    refine (fresh_iff (s := insert b s) ?_ (by simp [Ne.symm hb.1, hc])).mp pb
    intro π hf x t
    simpa only [hf b (Finset.mem_insert_self _ _)] using
      h π (fun a ha => hf a (Finset.mem_insert_of_mem ha)) b x t
  exact ⟨go _ h, go _ (fun π hf b c => h π hf c b)⟩

theorem Test.exposes {r : RTm Md Γ l .reg} {δ : (Md).env Γ} (h : Test q z r γ δ) : Exposes q z r γ := by
  induction h with
  | obs a _ => exact .obs a
  | new K _ ih => exact .new K ih

theorem Proofs.Mark.exposes {t : RTm Md (Addr :: Γ) l .reg} (m : Mark q z d t γ)
    (v : Tm sig .pure Γ (sig.esrc .alloc)) : Exposes q z (.op SEOp.alloc v t) γ := by
  obtain ⟨K, h⟩ := m
  exact .alloc K (fun b hb => (h b hb).exposes)

omit [DecidableEq N] [Infinite N] in
private theorem dom_map (π : FinPerm N) (h : Heap N) (a : N) : π a ∈ (π • h).dom ↔ a ∈ h.dom := by
  rw [Heap.smul_dom, FinPerm.mem_map, FinPerm.inv_apply_self]

private theorem at_iff {A : sig.Ty} {U : Assn Md (A :: Γ)} (π : FinPerm N)
    (γ : (Md).env Γ) (x : (Md).ty A) (h : Heap N) :
    π • h ∈ (U.fam (π • γ)).sat (π • x) ↔ h ∈ (U.fam γ).sat x := by
  change π • h ∈ U.sat (π • (γ, x)) ↔ h ∈ U.sat (γ, x)
  exact ⟨fun t => by simpa using U.smul_mem π⁻¹ _ _ t, U.smul_mem π _ _⟩

private theorem move_offer {A : sig.Ty} {U : Assn Md (A :: Γ)} (π : FinPerm N)
    (γ : (Md).env Γ) (x : (Md).ty A) (e : Offers z ((U.fam γ).sat x)) :
    Offers (π z) ((U.fam (π • γ)).sat (π • x)) := by
  rintro p hp hn
  let u := π⁻¹ • p
  have eq : π • u = p := smul_inv_smul π p
  rw [← eq] at hp hn ⊢
  obtain ⟨v, k, a, j, h, ha⟩ := e _ ((at_iff π γ x u).mp hp) ((dom_map π u z).not.mp hn)
  exact ⟨π • v, π • k, π • a, by rw [← Heap.smul_set]; exact NomSepAlg.join_smul π j,
    (at_iff π γ x k).mpr h, (dom_map π a z).not.mpr ha⟩

private theorem move_free (π : FinPerm N) (h : StartsFree r γ q) : StartsFree r (π • γ) (π q) := by
  obtain ⟨v, t, rfl, k⟩ := h
  exact ⟨v, t, rfl, by rw [Model.val_smul, k]; rfl⟩

theorem Test.move {δ : (Md).env Γ} (h : Test q z r γ δ) (π : FinPerm N) :
    Test (π q) (π z) r (π • γ) (π • δ) := by
  induction h with
  | @obs _ _ A U t γ δ hot cold =>
    refine .obs ?_ ?_
    · rintro x ⟨p, e⟩
      have h := U.smul_mem π⁻¹ _ _ e
      change π⁻¹ • p ∈ (U.fam (π⁻¹ • (π • γ))).sat (π⁻¹ • x) at h
      rw [inv_smul_smul] at h
      obtain ⟨s, o⟩ := hot _ ⟨_, h⟩
      rw [← smul_inv_smul π x]
      exact ⟨move_free π s, move_offer π γ _ o⟩
    · intro x
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := U.smul_mem π⁻¹ _ _ hp
      change π⁻¹ • p ∈ (U.fam (π⁻¹ • (π • δ))).sat (π⁻¹ • x) at h
      rw [inv_smul_smul, cold] at h
      exact h
  | @new _ _ t γ δ K _ ih =>
    refine .new (K.map π.toEmbedding) (fun b hb => ?_)
    rw [FinPerm.mem_map] at hb
    have k := ih _ hb
    change Test (π q) (π z) t (π • γ, π (π⁻¹ b)) (π • δ, π (π⁻¹ b)) at k
    simpa using k

theorem Proofs.Mark.move {t : RTm Md (Addr :: Γ) l .reg} (h : Mark q z d t γ) (π : FinPerm N) :
    Mark (π q) (π z) (π d) t (π • γ) :=
  Cof.move h π (fun _ k => k.move π)

theorem Test.new_iff {t : RTm Md (Addr :: Γ) l .reg} {δ : (Md).env Γ} :
    Test q z (.new t) γ δ ↔ Cof (fun b => Test q z t (γ, b) (δ, b)) :=
  ⟨fun h => by cases h; exact ⟨_, by assumption⟩, fun ⟨K, h⟩ => .new K h⟩

private theorem free_unsubst (σ : Subst Γ Δ) (δ : (Md).env Δ)
    (a : StartsFree (r.subst σ) δ q) : StartsFree r ((Md).substEnv σ δ) q := by
  obtain ⟨w, u, eq, h⟩ := a
  cases r <;> rw [RTm.subst] at eq <;> cases eq
  exact ⟨_, _, rfl, by rwa [Model.val_subst] at h⟩

private theorem free_ssubst (t : RTm Md Γ k (.lab l)) :
    StartsFree (r.ssubst t) γ q ↔ StartsFree r γ q := by
  constructor
  · rintro ⟨w, u, eq, h⟩
    cases r <;> rw [RTm.ssubst] at eq <;> cases eq
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨w, u, rfl, h⟩
    exact ⟨_, _, rfl, h⟩

private theorem test_subst {δ : (Md).env Γ} (h : Test q z r γ δ) (σ : Subst Γ Δ)
    (a b : (Md).env Δ) (u : (Md).substEnv σ a = γ) (v : (Md).substEnv σ b = δ) :
    Test q z (r.subst σ) a b := by
  induction h generalizing Δ with
  | obs hot cold =>
    refine .obs ?_ (by rw [RTm.fam_substS, v]; exact cold)
    intro x hx
    rw [RTm.fam_substS, u] at hx ⊢
    obtain ⟨k, p⟩ := hot x hx
    exact ⟨k.substitute σ.lift (a, x) (by rw [Model.substEnv_lift, u]), p⟩
  | new K _ ih =>
    exact .new K (fun y hy => ih y hy σ.lift (a, y) (b, y)
      (by rw [Model.substEnv_lift, u]) (by rw [Model.substEnv_lift, v]))

private theorem test_unsubst {δ : (Md).env Γ} (h : Test q z r γ δ)
    (σ : Subst Δ Γ) {u : RTm Md Δ l .reg} (e : u.subst σ = r) :
    Test q z u ((Md).substEnv σ γ) ((Md).substEnv σ δ) := by
  induction h generalizing Δ with
  | obs hot cold =>
    cases u <;> rw [RTm.subst] at e <;> cases e
    rw [RTm.fam_substS] at cold hot
    refine .obs ?_ cold
    intro x hx
    obtain ⟨k, p⟩ := hot x hx
    have a := free_unsubst σ.lift _ k
    rw [Model.substEnv_lift] at a
    exact ⟨a, p⟩
  | new K _ ih =>
    cases u <;> rw [RTm.subst] at e <;> cases e
    refine .new K fun y hy => ?_
    have hk := ih y hy σ.lift rfl
    rwa [Model.substEnv_lift (A := Addr), Model.substEnv_lift (A := Addr)] at hk

theorem subst_iff (σ : Subst Γ Δ) (a b : (Md).env Δ) :
    Test q z (r.subst σ) a b ↔ Test q z r ((Md).substEnv σ a) ((Md).substEnv σ b) :=
  ⟨fun h => test_unsubst h σ rfl, fun h => test_subst h σ _ _ rfl rfl⟩

private theorem test_ssubst {δ : (Md).env Γ} (h : Test q z r γ δ) (t : RTm Md Γ k (.lab l)) :
    Test q z (r.ssubst t) γ δ := by
  induction h generalizing k with
  | obs hot cold =>
    refine .obs ?_ cold
    intro x hx
    obtain ⟨k, p⟩ := hot x hx
    exact ⟨(free_ssubst t.wk).mpr k, p⟩
  | new K _ ih => exact .new K (fun y hy => ih y hy t.wk)

private theorem test_unssubst {δ : (Md).env Γ} (h : Test q z r γ δ)
    (t : RTm Md Γ l (.lab k)) {u : RTm Md Γ k .reg} (e : u.ssubst t = r) :
    Test q z u γ δ := by
  induction h generalizing k with
  | obs hot cold =>
    cases u <;> rw [RTm.ssubst] at e <;> cases e
    refine .obs ?_ cold
    intro x hx
    obtain ⟨k, p⟩ := hot x hx
    exact ⟨(free_ssubst t.wk).mp k, p⟩
  | new K _ ih =>
    cases u <;> rw [RTm.ssubst] at e <;> cases e
    exact .new K (fun y hy => ih y hy t.wk rfl)

theorem ssubst_iff (t : RTm Md Γ k (.lab l)) (δ : (Md).env Γ) :
    Test q z (r.ssubst t) γ δ ↔ Test q z r γ δ :=
  ⟨fun h => test_unssubst h t rfl, fun h => test_ssubst h t⟩

theorem Proofs.Mark.comm {t : RTm Md (Addr :: Addr :: Γ) l .reg} {y : N}
    (hy : y ∉ insert q (insert z (insert d (supp γ)))) :
    Mark q z d (.new (t.ren Ren.swap)) γ ↔ Mark q z d t (γ, y) := by
  let K := insert q (insert z (insert d (supp (𝔸 := N) γ)))
  let P := fun b a : N => Test q z t ((γ, a), b) ((γ, a), d)
  have hot : Mark q z d (.new (t.ren Ren.swap)) γ ↔ Cof (fun b => Cof (P b)) := by
    refine cof_congr (fun b => ?_)
    rw [Test.new_iff]
    refine cof_congr (fun a => ?_)
    rw [← subst_ofRen, subst_iff, Model.substEnv_ofRen, Model.substEnv_ofRen,
      Model.renEnv_swap, Model.renEnv_swap]
  have move (π : FinPerm N) (hf : ∀ a ∈ K, π a = a) (b a : N) (t' : P b a) : P (π b) (π a) := by
    have e := Test.move t' π
    have f : π • γ = γ := smul_eq_of_fixes_supp fun u hu => hf u (by simp [K, hu])
    change Test (π q) (π z) t ((π • γ, π a), π b) ((π • γ, π a), π d) at e
    rwa [f, hf q (by simp [K]), hf z (by simp [K]), hf d (by simp [K])] at e
  rw [hot, commute move]
  exact fresh_iff (P := fun a => Cof (fun b => P b a)) (fun π hf a v => Cof.move v π (fun b => move π hf b a)) hy

theorem Proofs.Mark.subst {t : RTm Md (Addr :: Γ) l .reg} (σ : Subst Γ Δ) (δ : (Md).env Δ) :
    Mark q z d (t.subst σ.lift) δ ↔ Mark q z d t ((Md).substEnv σ δ) := by
  refine cof_congr fun a => ?_
  rw [subst_iff, Model.substEnv_lift, Model.substEnv_lift]

theorem Proofs.Mark.ssubst {t : RTm Md (Addr :: Γ) l .reg} (u : RTm Md Γ k (.lab l)) :
    Mark q z d (t.ssubst u.wk) γ ↔ Mark q z d t γ :=
  cof_congr fun _ => ssubst_iff _ _

private theorem new_step {w : Heap N} {t : RTm Md (Addr :: Γ) l .reg} {b : N}
    (hg : b ∉ supp γ) (hw : b ∉ supp w) :
    (Md).M.Step ((RTm.new t).den γ) w {b} (t.den (γ, b)) w := by
  let act : (Md).sig.Act := ⟨.inr .new, ()⟩
  refine ⟨act, fun x => t.den (γ, x), newSet w, b, ?_, rfl, ⟨b, hw, rfl⟩, ?_,
    ⟨_, (RTm.new t).supports_den γ, Finset.disjoint_singleton_left.mpr hg⟩,
    Finset.disjoint_singleton_left.mpr hw, rfl⟩
  · rw [RTm.den, Tree.node_eq_bind]; rfl
  · change {b} ⊆ supp (𝔸 := N) (b, w)
    rw [supp_prod, supp_name]; exact Finset.subset_union_left

/-- No frame can rescue the guard at a disabled reply. -/
theorem Test.faults {δ : (Md).env Γ} (e : Test q z r γ δ) (w : Heap N) :
    (Md).M.Faults (r.den δ) w := by
  induction e with
  | @obs _ _ A U t γ δ _ cold =>
    let a : (Md).sig.Act := ⟨.inr (.observe A), U.fam δ⟩
    refine ⟨_, w, a, fun x => t.den (δ, x), .refl _ _, ?_, ?_⟩
    · rw [RTm.den, Tree.node_eq_bind]; rfl
    change orFault (observeSet (U.fam δ) w) = none
    have h : observeSet (U.fam δ) w = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, _, p, _, hp, _⟩
      rw [cold] at hp
      exact hp
    rw [orFault, ite_eq_left h]
  | @new _ _ t γ δ K _ ih =>
    obtain ⟨b, h⟩ := Infinite.exists_notMem_finset (K ∪ (supp δ ∪ supp w))
    simp only [Finset.mem_union, not_or] at h
    obtain ⟨_, _, _, _, s, a, c⟩ := ih b h.1
    exact ⟨_, _, _, _, .step (new_step h.2.1 h.2.2) s, a, c⟩

theorem Proofs.Mark.no_cong {t : RTm Md (Addr :: Γ) l .reg} (h : Mark q z d t γ)
    {v : Tm sig .pure Γ (sig.esrc .alloc)} {e : Tm sig .pure Γ ((specs N).sp .alloc).G}
    {F : Assn Md Γ} {w : Heap N} (hw : w ∈ F.sat γ) (hd : d ∉ w.dom) {L : LTyR Md (Addr :: Γ) l} :
    ¬ TypReg L t ((((specs N).sp .alloc).postAt v e).star F.wk) := by
  intro ty
  obtain ⟨b, _, test⟩ := Cof.some h ∅
  let p := w.set d ((Md).val v γ)
  have k : p ∈ (((((specs N).sp .alloc).postAt v e).star F.wk)).sat (γ, d) :=
    ⟨_, w, rfl, hw, join_comm (Heap.join_single hd _)⟩
  exact (ty (γ, d) _ k _ _ (join_emp _)).1 (test.faults _)

theorem Proofs.Keys.Hit.move {a : Keys Γ} {t : RTm Md (Addr :: Γ) l .reg} {γ : (Md).env Γ}
    (h : a.Hit t γ) (π : FinPerm N) : a.Hit t (π • γ) := by
  simp only [Keys.Hit, Keys.read, Model.val_smul]
  exact Proofs.Mark.move h π

theorem Proofs.Keys.destination_move (a : Keys Γ) (t : RTm Md (Addr :: Γ) l .reg)
    (γ : (Md).env Γ) (π : FinPerm N) :
    a.destination t (π • γ) = π (a.destination t γ) := by
  have e : a.Hit t (π • γ) ↔ a.Hit t γ :=
    ⟨fun k => by simpa using Proofs.Keys.Hit.move k π⁻¹, fun k => Proofs.Keys.Hit.move k π⟩
  unfold Keys.destination
  rw [e]
  split
  · exact (Md).val_smul π a.d γ
  · exact (Md).val_smul π a.z γ

end SSA.BasePreservation.InlineModel
