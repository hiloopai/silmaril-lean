module

public import Silmaril.Proofs.Semantics.SparcTso.Litmus.Peterson

/-!
# Proofs: the IRIW pomset of §3.4 is not executable

Take `Λ ∈ Lin(P)`; by symmetry `x:=1` precedes `y:=1` in `Λ`. Prop. 3.8 (`FPR.par_split`,
twice) gives footsteps of the two readers with compatible requirements, and
Cor. 3.7 (`FPR.lin`) turns each into a chain `⟦E₀⟧* ◁ ⟦r₁⟧ ◁ ⟦E₁⟧* ◁ ⟦r₂⟧ ◁ ⟦E₂⟧*` with
`E₀;E₁;E₂ = [x:=1, y:=1]`. The reader `y=1 → x=0` either sees `y:=1`, and then also
`x:=1` (`iriw_reader`), or requires `y : 1` initially (`read_env`); the reader
`x=1 → y=0` cannot see `y:=1` and so requires `y : 0` initially (`second_read`). The
two requirements are incompatible.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Execution ExecutionExamples

universe u v w

/-! ## Environments as chains -/

section Split

variable {Loc : Type v} {Val : Type w} {P : Pomset.{u} (Act Loc Val)}

/-- Split a list of slots into leading foreign writes and events with the foreign
writes that follow each. -/
def splitEnv : List (Slot P) → List (Loc × Val) × List (P.E × List (Loc × Val))
  | [] => ([], [])
  | .inr w :: l => (w :: (splitEnv l).1, (splitEnv l).2)
  | .inl e :: l => ([], (e, (splitEnv l).1) :: (splitEnv l).2)

theorem splitEnv_eq : ∀ l : List (Slot P),
    (splitEnv l).1.map .inr ++ linEnv (splitEnv l).2 = l
  | [] => rfl
  | .inr w :: l => by
    simp only [splitEnv, List.map_cons, List.cons_append]; rw [splitEnv_eq l]
  | .inl e :: l => by
    simp only [splitEnv, List.map_nil, List.nil_append, linEnv]; rw [splitEnv_eq l]

theorem splitEnv_events : ∀ l : List (Slot P),
    (splitEnv l).2.map Prod.fst = l.filterMap Sum.getLeft?
  | [] => rfl
  | .inr w :: l => by
    simp only [splitEnv, List.filterMap_cons, Sum.getLeft?_inr]
    exact splitEnv_events l
  | .inl e :: l => by
    simp only [splitEnv, List.map_cons, List.filterMap_cons, Sum.getLeft?_inl]
    rw [splitEnv_events l]

theorem splitEnv_rights : ∀ l : List (Slot P),
    (splitEnv l).1 ++ (splitEnv l).2.flatMap Prod.snd = l.filterMap Sum.getRight?
  | [] => rfl
  | .inr w :: l => by
    simp only [splitEnv, List.cons_append, List.filterMap_cons, Sum.getRight?_inr]
    rw [splitEnv_rights l]
  | .inl e :: l => by
    simp only [splitEnv, List.flatMap_cons, List.nil_append, List.filterMap_cons,
      Sum.getRight?_inl]
    exact splitEnv_rights l

/-- The global write of an action, if any. -/
def writeOf : Act Loc Val → Option (Loc × Val)
  | .write x v => some (x, v)
  | _ => none

theorem relProj_inl {T : P.E → Prop} [DecidablePred T] (e : P.E) :
    Slot.relProj T (.inl e) =
      if T e then some (.inl e) else (writeOf (P.label e)).map .inr := by
  simp only [Slot.relProj]
  split_ifs
  · rfl
  · cases P.label e <;> rfl

theorem proj_events (T : P.E → Prop) [DecidablePred T] (es : List P.E) :
    ((es.map .inl).filterMap (Slot.relProj T)).filterMap Sum.getLeft? =
      es.filter fun e => decide (T e) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filterMap_cons, relProj_inl, List.filter_cons]
    by_cases h : T e
    · simpa [h] using ih
    · cases hw : writeOf (P.label e) <;> simpa [h, hw, List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr] using ih

theorem proj_rights (T : P.E → Prop) [DecidablePred T] (es : List P.E)
    (hT : ∀ e, T e → writeOf (P.label e) = none) :
    ((es.map .inl).filterMap (Slot.relProj T)).filterMap Sum.getRight? =
      es.filterMap fun e => writeOf (P.label e) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filterMap_cons, relProj_inl]
    by_cases h : T e
    · simpa [h, hT e h, List.filterMap_cons, Sum.getRight?_inl] using ih
    · cases hw : writeOf (P.label e) <;> simpa [h, hw, List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr] using ih

theorem proj_nowrite (T : P.E → Prop) [DecidablePred T] (es : List P.E)
    (hT : ∀ e, ¬ T e → writeOf (P.label e) = none) :
    (es.map .inl).filterMap (Slot.relProj T) = (es.filter fun e => decide (T e)).map .inl := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filterMap_cons, relProj_inl, List.filter_cons]
    by_cases h : T e
    · simpa [h] using ih
    · simpa [h, hT e h] using ih

end Split

/-! ## Small list facts -/

theorem pair_sorted {α : Type*} {lt : α → α → Prop} {a b : α} (hab : lt a b) (hne : a ≠ b)
    {l : List α} (hnd : l.Nodup) (hsub : ∀ e ∈ l, e = a ∨ e = b) (ha : a ∈ l) (hb : b ∈ l)
    (hpw : l.Pairwise fun x y => ¬ lt y x) : l = [a, b] := by
  match l, hnd, hsub, ha, hb, hpw with
  | [], _, _, ha, _, _ => cases ha
  | [p], _, hsub, ha, hb, _ =>
    simp only [List.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne
  | p :: q :: r, hnd, hsub, ha, hb, hpw =>
    have hpq : p ≠ q := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
    have hr : r = [] := by
      cases r with
      | nil => rfl
      | cons z r =>
        exfalso
        have hz := hsub z (by simp)
        have hzp : z ≠ p := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
        have hzq : z ≠ q := fun h => (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (by simp [h])
        rcases hsub p (by simp) with rfl | rfl <;> rcases hsub q (by simp) with rfl | rfl <;>
          rcases hz with rfl | rfl <;> simp_all
    subst hr
    rcases hsub p (by simp) with rfl | rfl <;> rcases hsub q (by simp) with rfl | rfl
    · exact absurd rfl hpq
    · rfl
    · exact absurd hab ((List.pairwise_cons.1 hpw).1 _ List.mem_cons_self)
    · exact absurd rfl hpq

theorem prefix2 {α : Type*} {p q : α} {E R : List α} (h : E ++ R = [p, q]) :
    E = [] ∨ E = [p] ∨ (E = [p, q] ∧ R = []) := by
  match E, h with
  | [], _ => exact Or.inl rfl
  | [a], h => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
              exact Or.inr (Or.inl (by rw [h.1]))
  | [a, b], h => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
                 obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | a :: b :: c :: t, h => simp at h

theorem filterMap_filter_of {α β : Type*} (f : α → Option β) (p : α → Bool) (l : List α)
    (h : ∀ a, p a = false → f a = none) : (l.filter p).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filterMap_cons, List.filterMap_cons, ih]
    · have hpf : p a = false := by simpa using hp
      rw [List.filter_cons_of_neg (by simp [hpf]), ih, List.filterMap_cons, h a hpf]

/-! ## IRIW -/

namespace Iriw

open L4

/-- Events of thread `k`. -/
abbrev T (k : Fin 4) : iriw.E → Prop := fun e => e.1 = k

/-- The writes of a list of events, in order. -/
abbrev W (es : List iriw.E) : List (L4 × ℕ) := es.filterMap fun e => writeOf (iriw.label e)

theorem writeOf_label (e : iriw.E) :
    writeOf (iriw.label e) =
      if e = (0, 1) then some (.x, 1) else if e = (1, 1) then some (.y, 1) else none := by
  obtain ⟨a, i⟩ := e
  fin_cases a <;> fin_cases i <;> rfl

theorem reader_nowrite {k : Fin 4} (hk : k = 2 ∨ k = 3) (e : iriw.E) (he : T k e) :
    writeOf (iriw.label e) = none := by
  rw [writeOf_label]
  obtain ⟨a, i⟩ := e
  simp only [T] at he
  subst he
  rcases hk with rfl | rfl <;> simp

theorem W_cases {es : List iriw.E} (hnd : es.Nodup) (hall : ∀ e, e ∈ es) :
    W es = [(.x, 1), (.y, 1)] ∨ W es = [(.y, 1), (.x, 1)] := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (hall (1, 1))
  have hA : ((1, 1) : iriw.E) ∉ A := fun h =>
    (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have hB : ((1, 1) : iriw.E) ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hW : ∀ l : List iriw.E, ((0, 1) : iriw.E) ∉ l → ((1, 1) : iriw.E) ∉ l → W l = [] :=
    fun l h₀ h₁ => List.filterMap_eq_nil_iff.2 fun e he => by
      rw [writeOf_label]
      have : e ≠ (0, 1) := fun h => h₀ (h ▸ he)
      have : e ≠ (1, 1) := fun h => h₁ (h ▸ he)
      simp_all
  have hW1 : ∀ l : List iriw.E, l.Nodup → ((0, 1) : iriw.E) ∈ l → ((1, 1) : iriw.E) ∉ l →
      W l = [(.x, 1)] := fun l hl h₀ h₁ =>
    filterMap_singleton hl h₀ (by rw [writeOf_label]; simp) fun e he hne => by
      rw [writeOf_label]
      have : e ≠ (1, 1) := fun h => h₁ (h ▸ he)
      simp_all
  have hy : writeOf (iriw.label (1, 1)) = some (.y, 1) := rfl
  have h01 := hall (0, 1)
  rw [List.mem_append, List.mem_cons] at h01
  rcases h01 with h | h | h
  · left
    have hB0 : ((0, 1) : iriw.E) ∉ B := fun h' => (List.nodup_append.1 hnd).2.2 _ h _
      (List.mem_cons_of_mem _ h') rfl
    simp only [W, List.filterMap_append, List.filterMap_cons, hy]
    rw [show A.filterMap _ = [(.x, 1)] from hW1 A (List.nodup_append.1 hnd).1 h hA,
      show B.filterMap _ = [] from hW B hB0 hB]
    rfl
  · cases h
  · right
    have hA0 : ((0, 1) : iriw.E) ∉ A := fun h' => (List.nodup_append.1 hnd).2.2 _ h' _
      (List.mem_cons_of_mem _ h) rfl
    simp only [W, List.filterMap_append, List.filterMap_cons, hy]
    rw [show A.filterMap _ = [] from hW A hA0 hA,
      show B.filterMap _ = [(.x, 1)] from
        hW1 B (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2 h hB]
    rfl

theorem events_eq (k : Fin 4) {es : List iriw.E} (hnd : es.Nodup) (hall : ∀ e, e ∈ es)
    (hpw : es.Pairwise fun a b => ¬ iriw.lt b a) :
    es.filter (fun e => decide (T k e)) = [(k, 0), (k, 1)] :=
  pair_sorted (lt := iriw.lt) (a := (k, 0)) (b := (k, 1)) ⟨rfl, show (0 : Fin 2) < 1 by decide⟩
    (by simp)
    (hnd.filter _) (fun e he => by
      obtain ⟨a, i⟩ := e
      simp only [List.mem_filter, decide_eq_true_eq, T] at he
      obtain rfl := he.2
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl)
    (List.mem_filter.2 ⟨hall _, by simp⟩) (List.mem_filter.2 ⟨hall _, by simp⟩)
    (hpw.filter _)

theorem reader_chain (k : Fin 4) (l : List (Slot iriw))
    (hev : l.filterMap Sum.getLeft? = [(k, 0), (k, 1)]) (W₀ : List (L4 × ℕ))
    (hr : l.filterMap Sum.getRight? = W₀) {t : Footstep L4 ℕ} (h : FPR iriw (T k) l t) :
    ∃ E₀ E₁ E₂ : List (L4 × ℕ), E₀ ++ (E₁ ++ E₂) = W₀ ∧
      t ∈ seqFp (envFp E₀)
        (chainFp [(iriw.label (k, 0), E₁), (iriw.label (k, 1), E₂)]) := by
  have he := splitEnv_events l
  have hrr := splitEnv_rights l
  have hl := splitEnv_eq l
  rw [hev] at he
  rw [hr] at hrr
  generalize splitEnv l = p at he hrr hl
  obtain ⟨E₀, segs⟩ := p
  simp only at he hrr hl
  match segs, he with
  | [], he => simp at he
  | [_], he => simp at he
  | _ :: _ :: _ :: _, he => simp at he
  | [(a, E₁), (b, E₂)], he =>
    obtain ⟨rfl, rfl⟩ : a = (k, 0) ∧ b = (k, 1) := by simpa using he
    refine ⟨E₀, E₁, E₂, by simpa using hrr, ?_⟩
    rw [← hl] at h
    have := (FPR.lin [((k, 0), E₁), ((k, 1), E₂)] (T k) (by simp)
      (List.pairwise_pair.2 ⟨rfl, show (0 : Fin 2) < 1 by decide⟩)
      (fun a => by
        obtain ⟨a₁, i⟩ := a
        simp only [T, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
          List.not_mem_nil, or_false]
        constructor
        · rintro rfl; fin_cases i <;> simp
        · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> rfl)
      E₀ t).1 h
    rw [← chainFp_eq_linFp] at this
    exact this

theorem iriw_ne : (L4.x : L4) ≠ L4.y := by decide

theorem not_executable : ¬ Executable iriw := by
  rintro ⟨⟨σ, σ'⟩, -, Λ, hΛ, s, ⟨hs, -, -⟩, -⟩
  have hΛe := lin_eq_map hΛ
  obtain ⟨hnd, hall, hpw⟩ := (lin_iff_pairwise (events Λ)).1 (hΛe ▸ hΛ)
  rw [hΛe, FP.iff_fpr_top] at hs
  set es := events Λ
  -- split off reader `3`, then reader `2`
  obtain ⟨t₃, t', h₃, h', z₃, -, -, -, c₃, -, -⟩ := FPR.par_split hs (T 3) (fun _ _ => trivial)
    (fun a b ha _ hb => ⟨fun h => hb (h.1.symm.trans ha), fun h => hb (h.1.trans ha)⟩)
    ⟨(3, 0), rfl⟩ ⟨(0, 0), trivial, by decide⟩
  obtain ⟨t₂, t'', h₂, -, z₂, -, -, -, -, -, ht'⟩ := FPR.par_split h' (T 2)
    (fun a ha => ⟨trivial, by simp only [T] at ha ⊢; rw [ha]; decide⟩)
    (fun a b ha _ hb => ⟨fun h => hb (h.1.symm.trans ha), fun h => hb (h.1.trans ha)⟩)
    ⟨(2, 0), rfl⟩ ⟨(0, 0), ⟨trivial, by decide⟩, by decide⟩
  -- the readers' environments
  have hΛ' : (es.map .inl).filterMap (Slot.relProj fun a => True ∧ ¬ T 3 a) =
      (es.filter fun e => decide (True ∧ ¬ T 3 e)).map .inl :=
    proj_nowrite _ es fun e he => reader_nowrite (Or.inr rfl) e (by simpa using he)
  rw [hΛ'] at h₂
  have hW₂ : W (es.filter fun e => decide (True ∧ ¬ T 3 e)) = W es :=
    filterMap_filter_of _ _ _ fun e he => reader_nowrite (Or.inr rfl) e (by simpa using he)
  obtain ⟨F₀, F₁, F₂, hF, m₂⟩ := reader_chain 2 _
    (by
      rw [proj_events, List.filter_filter]
      rw [show (es.filter fun e => decide (T 2 e) && decide (True ∧ ¬ T 3 e)) =
          es.filter fun e => decide (T 2 e) from List.filter_congr fun e _ => by
            by_cases h : e.1 = 2 <;> simp [T, h]]
      exact events_eq 2 hnd hall hpw)
    _ (proj_rights _ _ fun e he => reader_nowrite (Or.inl rfl) e he) h₂
  obtain ⟨E₀, E₁, E₂, hE, m₃⟩ := reader_chain 3 _
    (by rw [proj_events]; exact events_eq 3 hnd hall hpw)
    _ (proj_rights _ _ fun e he => reader_nowrite (Or.inr rfl) e he) h₃
  replace hF : F₀ ++ (F₁ ++ F₂) = W es := hF.trans hW₂
  replace hE : E₀ ++ (E₁ ++ E₂) = W es := hE
  have ht'1 : t'.1 = union t₂.1 t''.1 := by rw [ht']
  rcases W_cases hnd hall with hw | hw <;> rw [hw] at hE hF
  · -- `x:=1` before `y:=1`: reader `3` requires `y : 1`, reader `2` requires `y : 0`
    have hy3 : t₃.1 (.glob .y) = some 1 := by
      have := read_env (x := .y) (c := 1) (E := E₀) (by
        simp only [chainFp] at m₃; rw [seqFp_assoc] at m₃; exact m₃) z₃
      rcases prefix2 hE with rfl | rfl | ⟨rfl, hR⟩
      · simpa [lastWrite] using this
      · simpa [lastWrite] using this
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hR
        exact (iriw_reader (x := .x) (y := .y) iriw_ne (a := 1) (b := 1) (c := 0) (by decide)
          _ [] [] (by simp [lastWrite]) (by simp) m₃ z₃).elim
    have hy2 : t₂.1 (.glob .y) = some 0 := by
      have := second_read (x := .y) (y := .x) iriw_ne.symm F₀ F₁ F₂ m₂ z₂
      rw [← List.append_assoc] at hF
      rcases prefix2 hF with h | h | ⟨h, -⟩ <;> rw [h] at this <;> simp [lastWrite] at this <;>
        exact this
    have := compat_at c₃ (q := 0) hy3 (by rw [ht'1]; simp [hy2])
    cases this
  · -- `y:=1` before `x:=1`: reader `2` requires `x : 1`, reader `3` requires `x : 0`
    have hx2 : t₂.1 (.glob .x) = some 1 := by
      have := read_env (x := .x) (c := 1) (E := F₀) (by
        simp only [chainFp] at m₂; rw [seqFp_assoc] at m₂; exact m₂) z₂
      rcases prefix2 hF with rfl | rfl | ⟨rfl, hR⟩
      · simpa [lastWrite] using this
      · simpa [lastWrite] using this
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hR
        exact (iriw_reader (x := .y) (y := .x) iriw_ne.symm (a := 1) (b := 1) (c := 0)
          (by decide) _ [] [] (by simp [lastWrite]) (by simp) m₂ z₂).elim
    have hx3 : t₃.1 (.glob .x) = some 0 := by
      have := second_read (x := .x) (y := .y) iriw_ne E₀ E₁ E₂ m₃ z₃
      rw [← List.append_assoc] at hE
      rcases prefix2 hE with h | h | ⟨h, -⟩ <;> rw [h] at this <;> simp [lastWrite] at this <;>
        exact this
    have := compat_at c₃ (q := 1) hx3 (by rw [ht'1]; simp [hx2])
    cases this

end Iriw

end Silmaril.Proofs.Semantics.SparcTso.Litmus
