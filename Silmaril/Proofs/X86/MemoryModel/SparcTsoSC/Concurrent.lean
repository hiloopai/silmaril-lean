module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Concurrent.Defs
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Complete
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.Tactic.FinCases

/-!
# SC bridge, two threads: proofs

SC linearisations of `P₁ ∥ P₂` are exactly the `shuffles` of SC linearisations of
`P₁` and `P₂`; hence `Concurrent SC.Step` outcomes are exactly the TSO-consistent
total orders that extend `chain l ∥ chain r`.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC
open Silmaril.Memory (shuffles)

universe u v w

variable {Tid : Type v} {Addr Val : Type u}

local notation "Ev" => Silmaril.Memory.Event Tid Addr Val

/-! ## Structural operations on SC linearisations -/

section Structural

variable {P Q : Pomset.{w} (Act Addr Val)}

/-- Transport along a pomset isomorphism. -/
def ofIso {es : List Ev} (L : SCLinearization P es) (e : Pomset.Iso P Q) :
    SCLinearization Q es where
  enum := L.enum.trans e.toEquiv
  label_enum i := by rw [Equiv.trans_apply, e.label_eq]; exact L.label_enum i
  extends_po i j h := L.extends_po i j (by rwa [Equiv.trans_apply, Equiv.trans_apply, e.lt_iff] at h)

/-- Drop the first event. -/
def tail {e : Ev} {es : List Ev} (L : SCLinearization P (e :: es)) (m : P.E)
    (hm : L.enum 0 = m) : SCLinearization (P.induced (· ≠ m)) es where
  enum :=
    { toFun i := ⟨L.enum i.succ, fun h => Fin.succ_ne_zero i (L.enum.injective (h.trans hm.symm))⟩
      invFun a := (L.enum.symm a.1).pred fun h => a.2 (by
        have := congrArg L.enum h; simpa [hm] using this)
      left_inv i := by simp
      right_inv a := Subtype.ext (by simp) }
  label_enum i := by
    show P.label (L.enum i.succ) = eventAct (es.get i)
    simpa using L.label_enum i.succ
  extends_po i j h := Fin.succ_lt_succ_iff.mp (L.extends_po _ _ h)

theorem tail_minimal {e : Ev} {es : List Ev} (L : SCLinearization P (e :: es)) {m : P.E}
    (hm : L.enum 0 = m) (a : P.E) : ¬ P.lt a m := fun h => by
  have := L.extends_po (L.enum.symm a) 0 (by simpa [hm] using h)
  exact Fin.not_lt_zero _ this

theorem tail_label {e : Ev} {es : List Ev} (L : SCLinearization P (e :: es)) {m : P.E}
    (hm : L.enum 0 = m) : P.label m = eventAct e := by
  rw [← hm]; exact L.label_enum 0

/-- Put a minimal event in front. -/
noncomputable def cons {e : Ev} {es : List Ev} (m : P.E) (hmin : ∀ a, ¬ P.lt a m)
    (he : P.label m = eventAct e) (L : SCLinearization (P.induced (· ≠ m)) es) :
    SCLinearization P (e :: es) := by
  classical
  exact
  { enum :=
      { toFun := Fin.cases m fun i => (L.enum i).1
        invFun a := if h : a = m then 0 else (L.enum.symm ⟨a, h⟩).succ
        left_inv i := by
          cases i using Fin.cases with
          | zero => simp
          | succ i =>
            simp only [Fin.cases_succ, (L.enum i).2, ↓reduceDIte]
            exact congrArg Fin.succ (L.enum.symm_apply_apply i)
        right_inv a := by
          by_cases h : a = m
          · subst h; simp
          · simp only [h, ↓reduceDIte, Fin.cases_succ]
            exact congrArg Subtype.val (L.enum.apply_symm_apply (⟨a, h⟩ : (P.induced (· ≠ m)).E)) }
    label_enum i := by
      cases i using Fin.cases with
      | zero => exact he
      | succ i => exact (L.label_enum i).trans (by simp)
    extends_po i j h := by
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd h (P.lt_irrefl _)
        | succ j => exact Fin.succ_pos j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd h (hmin _)
        | succ j => exact Fin.succ_lt_succ_iff.mpr (L.extends_po i j h) }

/-- The empty trace linearises any pomset without events. -/
def nil (h : IsEmpty P.E) : SCLinearization P ([] : List Ev) where
  enum := @Equiv.equivOfIsEmpty _ _ Fin.isEmpty' h
  label_enum i := i.elim0
  extends_po i := i.elim0

end Structural

/-! ## Deleting a left or right event of a parallel composition -/

section Erase

variable {Lab : Type*} {P₁ P₂ : Pomset.{w} Lab}

/-- `(P₁ ∥ P₂) \ inl m ≅ (P₁ \ m) ∥ P₂`. -/
def eraseLeft (m : P₁.E) :
    Pomset.Iso ((Pomset.par P₁ P₂).induced (· ≠ .inl m)) (Pomset.par (P₁.induced (· ≠ m)) P₂) where
  toEquiv :=
    { toFun
        | ⟨.inl a, h⟩ => .inl ⟨a, fun e => h (e ▸ rfl)⟩
        | ⟨.inr b, _⟩ => .inr b
      invFun
        | .inl a => ⟨.inl a.1, fun e => a.2 (Sum.inl.inj e)⟩
        | .inr b => ⟨.inr b, Sum.inr_ne_inl⟩
      left_inv := by rintro ⟨a | b, h⟩ <;> rfl
      right_inv := by rintro (a | b) <;> rfl }
  lt_iff := by rintro ⟨a | a, _⟩ ⟨b | b, _⟩ <;> rfl
  label_eq := by rintro ⟨a | a, _⟩ <;> rfl

/-- `(P₁ ∥ P₂) \ inr m ≅ P₁ ∥ (P₂ \ m)`. -/
def eraseRight (m : P₂.E) :
    Pomset.Iso ((Pomset.par P₁ P₂).induced (· ≠ .inr m)) (Pomset.par P₁ (P₂.induced (· ≠ m))) where
  toEquiv :=
    { toFun
        | ⟨.inl a, _⟩ => .inl a
        | ⟨.inr b, h⟩ => .inr ⟨b, fun e => h (e ▸ rfl)⟩
      invFun
        | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
        | .inr b => ⟨.inr b.1, fun e => b.2 (Sum.inr.inj e)⟩
      left_inv := by rintro ⟨a | b, h⟩ <;> rfl
      right_inv := by rintro (a | b) <;> rfl }
  lt_iff := by rintro ⟨a | a, _⟩ ⟨b | b, _⟩ <;> rfl
  label_eq := by rintro ⟨a | a, _⟩ <;> rfl

end Erase

/-! ## Shuffles -/

section Shuffles

variable {α : Type*}

theorem self_mem_shuffles_nil (xs : List α) : xs ∈ shuffles xs [] := by
  cases xs <;> simp [shuffles]

theorem self_mem_shuffles_nil_left (ys : List α) : ys ∈ shuffles [] ys := by
  simp [shuffles]

theorem cons_mem_shuffles_left {x : α} {xs ys t : List α} (h : t ∈ shuffles xs ys) :
    x :: t ∈ shuffles (x :: xs) ys := by
  cases ys with
  | nil =>
    have : t = xs := by cases xs <;> simpa [shuffles] using h
    subst this; simp [shuffles]
  | cons y ys => simp [shuffles]; exact .inl h

theorem cons_mem_shuffles_right {y : α} {xs ys t : List α} (h : t ∈ shuffles xs ys) :
    y :: t ∈ shuffles xs (y :: ys) := by
  cases xs with
  | nil =>
    have : t = ys := by simpa [shuffles] using h
    subst this; simp [shuffles]
  | cons x xs => simp [shuffles]; exact .inr h

theorem mem_shuffles_cases {l r t : List α} (h : t ∈ shuffles l r) :
    (t = [] ∧ l = [] ∧ r = []) ∨
      (∃ x xs t', l = x :: xs ∧ t = x :: t' ∧ t' ∈ shuffles xs r) ∨
      (∃ y ys t', r = y :: ys ∧ t = y :: t' ∧ t' ∈ shuffles l ys) := by
  cases l with
  | nil =>
    cases r with
    | nil => left; simpa [shuffles] using h
    | cons y ys =>
      have : t = y :: ys := by simpa [shuffles] using h
      exact .inr (.inr ⟨y, ys, ys, rfl, this, self_mem_shuffles_nil_left ys⟩)
  | cons x xs =>
    cases r with
    | nil =>
      have : t = x :: xs := by simpa [shuffles] using h
      exact .inr (.inl ⟨x, xs, xs, rfl, this, self_mem_shuffles_nil xs⟩)
    | cons y ys =>
      simp only [shuffles, List.mem_append, List.mem_map] at h
      rcases h with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · exact .inr (.inl ⟨x, xs, t', rfl, rfl, ht'⟩)
      · exact .inr (.inr ⟨y, ys, t', rfl, rfl, ht'⟩)

theorem shuffles_map {β : Type*} (f : α → β) {l r t : List α} (h : t ∈ shuffles l r) :
    t.map f ∈ shuffles (l.map f) (r.map f) := by
  induction t generalizing l r with
  | nil =>
    rcases mem_shuffles_cases h with ⟨-, rfl, rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · simp [shuffles]
    · cases h
    · cases h
  | cons a t ih =>
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h; exact cons_mem_shuffles_left (ih ht)
    · cases h; exact cons_mem_shuffles_right (ih ht)

/-- Lift a shuffle along a map whose images agree with the given lists. -/
theorem exists_shuffles_of_map {β : Type*} (f : α → β) {l r l' r' t : List α}
    (h : t ∈ shuffles l' r') (hl : l'.map f = l.map f) (hr : r'.map f = r.map f) :
    ∃ t'' ∈ shuffles l r, t''.map f = t.map f := by
  induction t generalizing l r l' r' with
  | nil =>
    rcases mem_shuffles_cases h with ⟨-, rfl, rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · simp at hl hr; subst hl hr; exact ⟨[], by simp [shuffles], rfl⟩
    · cases h
    · cases h
  | cons a t ih =>
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h
      cases l with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hl
        obtain ⟨t'', h'', e⟩ := ih ht hl.2 hr
        exact ⟨b :: t'', cons_mem_shuffles_left h'', by simp [e, hl.1]⟩
    · cases h
      cases r with
      | nil => simp at hr
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hr
        obtain ⟨t'', h'', e⟩ := ih ht hl hr.2
        exact ⟨b :: t'', cons_mem_shuffles_right h'', by simp [e, hr.1]⟩

end Shuffles

/-! ## Linearisations of a parallel composition are shuffles -/

section Par

/-- Shuffling SC linearisations of `P₁` and `P₂` linearises `P₁ ∥ P₂`. -/
theorem par_of_mem_shuffles {t : List Ev} :
    ∀ {P₁ P₂ : Pomset.{w} (Act Addr Val)} {l r : List Ev},
      SCLinearization P₁ l → SCLinearization P₂ r → t ∈ shuffles l r →
        Nonempty (SCLinearization (Pomset.par P₁ P₂) t) := by
  induction t with
  | nil =>
    intro P₁ P₂ l r L₁ L₂ h
    rcases mem_shuffles_cases h with ⟨-, rfl, rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · have : IsEmpty P₁.E := ⟨fun a => (L₁.enum.symm a).elim0⟩
      have : IsEmpty P₂.E := ⟨fun a => (L₂.enum.symm a).elim0⟩
      exact ⟨nil (show IsEmpty (P₁.E ⊕ P₂.E) from inferInstance)⟩
    · cases h
    · cases h
  | cons a t ih =>
    intro P₁ P₂ l r L₁ L₂ h
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h
      obtain ⟨L⟩ := ih (tail L₁ _ rfl) L₂ ht
      refine ⟨cons (.inl (L₁.enum 0)) ?_ (tail_label L₁ rfl) (ofIso L (eraseLeft _).symm)⟩
      rintro (b | b) hb
      · exact tail_minimal L₁ rfl b hb
      · exact hb
    · cases h
      obtain ⟨L⟩ := ih L₁ (tail L₂ _ rfl) ht
      refine ⟨cons (.inr (L₂.enum 0)) ?_ (tail_label L₂ rfl) (ofIso L (eraseRight _).symm)⟩
      rintro (b | b) hb
      · exact hb
      · exact tail_minimal L₂ rfl b hb

/-- Every SC linearisation of `P₁ ∥ P₂` shuffles SC linearisations of `P₁` and `P₂`. -/
theorem mem_shuffles_of_par {t : List Ev} :
    ∀ {P₁ P₂ : Pomset.{w} (Act Addr Val)}, SCLinearization (Pomset.par P₁ P₂) t →
      ∃ l r, t ∈ shuffles l r ∧ Nonempty (SCLinearization P₁ l) ∧
        Nonempty (SCLinearization P₂ r) := by
  induction t with
  | nil =>
    intro P₁ P₂ L
    refine ⟨[], [], by simp [shuffles], ⟨nil ⟨fun a => (L.enum.symm (.inl a)).elim0⟩⟩,
      ⟨nil ⟨fun a => (L.enum.symm (.inr a)).elim0⟩⟩⟩
  | cons e t ih =>
    intro P₁ P₂ L
    rcases h0 : L.enum 0 with m | m
    · obtain ⟨l, r, ht, ⟨L₁⟩, hr⟩ := ih (ofIso (tail L _ h0) (eraseLeft m))
      refine ⟨e :: l, r, cons_mem_shuffles_left ht, ⟨cons m (fun a ha => ?_) ?_ L₁⟩, hr⟩
      · exact tail_minimal L h0 (.inl a) ha
      · exact tail_label L h0
    · obtain ⟨l, r, ht, hl, ⟨L₂⟩⟩ := ih (ofIso (tail L _ h0) (eraseRight m))
      refine ⟨l, e :: r, cons_mem_shuffles_right ht, hl, ⟨cons m (fun a ha => ?_) ?_ L₂⟩⟩
      · exact tail_minimal L h0 (.inr a) ha
      · exact tail_label L h0

end Par

/-! ## Chains -/

section Chain

/-- A linearisation of a chain lists the chain's actions in order. -/
theorem map_eventAct_of_chain {l l' : List Ev} (L : SCLinearization (chain l) l') :
    l'.map eventAct = l.map eventAct := by
  let g : Fin l.length → Fin l'.length := L.enum.symm
  have smono : StrictMono g := fun a b hab => L.extends_po (g a) (g b) (by
    rw [show L.enum (g a) = (a : (chain l).E) from L.enum.apply_symm_apply _,
      show L.enum (g b) = (b : (chain l).E) from L.enum.apply_symm_apply _]
    exact hab)
  have hval : ∀ a, (g a).val = a.val := fun a =>
    Fin.coe_orderIso_apply (StrictMono.orderIsoOfSurjective g smono L.enum.symm.surjective) a
  have hlen : l'.length = l.length := by
    simpa using Fintype.card_congr (α := Fin l'.length) (β := Fin l.length) L.enum
  apply List.ext_getElem (by simp [hlen])
  intro n h₁ h₂
  simp only [List.getElem_map]
  have h₁' : n < l'.length := by simpa using h₁
  let x : Fin l.length := L.enum ⟨n, h₁'⟩
  have hv : x.val = n := by
    have := hval x; simp only [g, x, Equiv.symm_apply_apply] at this; exact this.symm
  have hlab : eventAct (l.get x) = eventAct (l'.get ⟨n, h₁'⟩) := L.label_enum ⟨n, h₁'⟩
  have hx : l.get x = l.get ⟨n, by simpa using h₂⟩ := congrArg l.get (Fin.ext hv)
  rw [hx] at hlab
  simpa using hlab.symm

end Chain

/-! ## Execution depends only on actions -/

theorem step_congr [DecidableEq Addr] {Tid' : Type*} {h₀ h₁ : Addr → Val} {e : Ev}
    {e' : Silmaril.Memory.Event Tid' Addr Val}
    (he : eventAct e = eventAct e') (s : Silmaril.Memory.SC.Step h₀ e h₁) :
    Silmaril.Memory.SC.Step h₀ e' h₁ := by
  cases s <;> cases e' <;> simp [eventAct] at he
  all_goals (obtain ⟨rfl, rfl⟩ := he; constructor)

theorem execution_congr [DecidableEq Addr] {es : List Ev} :
    ∀ {Tid' : Type*} {es' : List (Silmaril.Memory.Event Tid' Addr Val)} {h : Addr → Val},
      es.map eventAct = es'.map eventAct →
      ((∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') →
        ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es' h') := by
  induction es with
  | nil =>
    intro Tid' es' h hm ⟨h', _⟩
    cases es' with
    | nil => exact ⟨h, .nil h⟩
    | cons => simp at hm
  | cons e es ih =>
    intro Tid' es' h hm ⟨h', hx⟩
    cases es' with
    | nil => simp at hm
    | cons e' es' =>
      simp only [List.map_cons, List.cons.injEq] at hm
      cases hx with
      | cons s hx =>
        obtain ⟨h'', hx'⟩ := ih hm.2 ⟨_, hx⟩
        exact ⟨h'', .cons (step_congr hm.1 s) hx'⟩

/-! ## Two-thread SC outcomes are TSO-consistent linear extensions -/

theorem eventAct_isPo (e : Ev) : (eventAct e).IsPo := by cases e <;> trivial

theorem concurrent_iff_tso [DecidableEq Addr] {l r : List Ev} {h : Addr → Val} :
    Silmaril.Memory.Concurrent Silmaril.Memory.SC.Step h l r ↔
      ∃ T : (Pomset.par (chain l) (chain r)).E → (Pomset.par (chain l) (chain r)).E → Prop,
        (∀ a b, a ≠ b → T a b ∨ T b a) ∧
        (∀ a b, (Pomset.par (chain l) (chain r)).lt a b → T a b) ∧
        TsoConsistent (Pomset.par (chain l) (chain r)) T (fun x => some (h x)) := by
  constructor
  · rintro ⟨t, ht, h', hx⟩
    obtain ⟨L⟩ := par_of_mem_shuffles (SCLinearization.self l) (SCLinearization.self r) ht
    refine ⟨L.order, fun a b hab => ?_, fun a b => order_of_lt L,
      tsoConsistent_of_readsLatest L (execution_iff_readsLatest.mp ⟨h', hx⟩)⟩
    rcases lt_trichotomy (L.enum.symm a) (L.enum.symm b) with hlt | heq | hgt
    · exact .inl hlt
    · exact absurd (L.enum.symm.injective heq) hab
    · exact .inr hgt
  · rintro ⟨T, total, ext, hc⟩
    obtain ⟨es, L, -, h', hx⟩ := exists_execution_of_tsoConsistent
      (by rintro (i | i) <;> exact eventAct_isPo _)
      (Sum.elim (fun i => (l.get i).thread) (fun i => (r.get i).thread)) total ext hc
    obtain ⟨l', r', hes, ⟨L₁⟩, ⟨L₂⟩⟩ := mem_shuffles_of_par L
    obtain ⟨t, ht, hm⟩ := exists_shuffles_of_map eventAct hes
      (map_eventAct_of_chain L₁) (map_eventAct_of_chain L₂)
    obtain ⟨h'', hx''⟩ := execution_congr hm.symm ⟨h', hx⟩
    exact ⟨t, ht, h'', hx''⟩

/-! ## Store buffering -/

theorem sb_not_tso :
    ¬ ∃ T : sbOrder.E → sbOrder.E → Prop, (∀ a b, a ≠ b → T a b ∨ T b a) ∧
      (∀ a b, sbOrder.lt a b → T a b) ∧
      TsoConsistent sbOrder T (fun x => some (Silmaril.Memory.SC.Litmus.initial x)) := fun h =>
  Silmaril.Memory.SC.Litmus.store_buffering_forbidden (concurrent_iff_tso.mpr h)

theorem chain_lt {l : List (Silmaril.Memory.Event Bool Bool ℕ)} (a b : (chain l).E) :
    (chain l).lt a b ↔ (a : Fin l.length).val < (b : Fin l.length).val := Iff.rfl
theorem sb_succ_unique : ∀ a b c : sbOrder.E, sbOrder.lt a b → sbOrder.lt a c → b = c := by
  rintro (a | a) (b | b) (c | c) h₁ h₂ <;>
    simp only [sbOrder, Pomset.par, Pomset.parLt, chain_lt] at h₁ h₂ ⊢ <;>
    (congr 1; apply Fin.ext; have := b.isLt; have := c.isLt
     simp only [Silmaril.Memory.SC.Litmus.sbLeft, Silmaril.Memory.SC.Litmus.sbRight,
       List.length_cons, List.length_nil] at *; omega)
theorem sb_pred_unique : ∀ a b c : sbOrder.E, sbOrder.lt a c → sbOrder.lt b c → a = b := by
  rintro (a | a) (b | b) (c | c) h₁ h₂ <;>
    simp only [sbOrder, Pomset.par, Pomset.parLt, chain_lt] at h₁ h₂ ⊢ <;>
    (congr 1; apply Fin.ext; have := a.isLt; have := b.isLt; have := c.isLt
     simp only [Silmaril.Memory.SC.Litmus.sbLeft, Silmaril.Memory.SC.Litmus.sbRight,
       List.length_cons, List.length_nil] at *; omega)
theorem sb_tso : TsoConsistent sbOrder (fun a b => sbRank a < sbRank b)
      (fun x => some (Silmaril.Memory.SC.Litmus.initial x)) where
  irrefl a := Nat.lt_irrefl _
  trans := Nat.lt_trans
  ordering := by unfold AxO; decide
  value := by
    have hlab : ∀ r : sbOrder.E, sbOrder.label r = .write false 1 ∨ sbOrder.label r = .read true 0 ∨
        sbOrder.label r = .write true 1 ∨ sbOrder.label r = .read false 0 := by decide
    have hc : ∀ r : sbOrder.E, ∀ x : Bool, sbOrder.label r = .read x 0 →
        AxVc sbOrder (fun a b => sbRank a < sbRank b)
          (fun x => some (Silmaril.Memory.SC.Litmus.initial x)) r x 0 := by
      unfold AxVc TLe Pomset.le; decide
    intro r x v hr
    rcases hlab r with h | h | h | h <;> rw [h] at hr <;> cases hr <;> exact .inr (.inr (hc r _ h))
  loadOp := by unfold AxL; decide
  storeStore := by unfold AxS; decide
  fork a₁ a₂ a₃ h₁ h₂ h₃ := absurd (.inl (sb_succ_unique a₁ a₂ a₃ h₁ h₂)) h₃.1
  join a₁ a₂ a₃ h₁ h₂ h₃ := absurd (.inl (sb_pred_unique a₁ a₂ a₃ h₁ h₂)) h₃.1

theorem sb_tso_not_extends : ¬ ∀ a b, sbOrder.lt a b → sbRank a < sbRank b := by
  intro h
  have := h (.inl (0 : Fin 2)) (.inl (1 : Fin 2)) (show (0 : Fin 2) < 1 by decide)
  exact absurd this (by decide)

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
