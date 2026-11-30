module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Decidability.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Thms
import Mathlib.Data.Finset.Card

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Stlc (Ty)

variable {term : Term} {Γ : List (Ty Nat)} {T : Ty Nat}

theorem contextSize_le_iff (term : Term) (depth : Nat) :
    contextSize term ≤ depth ↔ WellScoped depth term := by
  induction term generalizing depth with
  | var i => exact Nat.succ_le_iff
  | lam body ih =>
      simp only [contextSize, WellScoped, ← ih]
      omega
  | app fn arg ihFn ihArg => simp [contextSize, WellScoped, ihFn, ihArg, Nat.max_le]

private theorem hasType_take {Base : Type} {Γ : List (Ty Base)} {T : Ty Base} {n : Nat}
    (ht : HasType Γ term T) (hs : WellScoped n term) : HasType (Γ.take n) term T := by
  induction ht generalizing n with
  | var lookup => exact .var ((List.getElem?_take_of_lt hs).trans lookup)
  | lam _ ih => exact .lam (ih hs)
  | app _ _ ihFn ihArg => exact .app (ihFn hs.1) (ihArg hs.2)

private theorem mem_typeChoices_iff (n : Nat) (T : Ty Unit) :
    T ∈ typeChoices n ↔ typeDepth T ≤ n := by
  induction n generalizing T with
  | zero =>
      cases T with
      | base b => cases b; simp [typeChoices, typeDepth]
      | arrow A B => simp [typeChoices, typeDepth]
  | succ n ih =>
      cases T with
      | base b => cases b; simp [typeChoices, typeDepth]
      | arrow A B => simp [typeChoices, typeDepth, ih, Nat.max_le]

private theorem searchTypes_sound {choices : List (Ty Unit)} {accept : Ty Unit → Bool}
    {Γ : List (Ty Unit)} (h : searchTypes choices Γ term accept = true) :
    ∃ T, HasType Γ term T ∧ accept T = true := by
  induction term generalizing Γ accept with
  | var i =>
      rw [searchTypes] at h
      cases lookup : Γ[i]? with
      | none => simp [lookup, Option.any] at h
      | some A => exact ⟨A, .var lookup, by simpa [lookup, Option.any] using h⟩
  | lam body ih =>
      rw [searchTypes, List.any_eq_true] at h
      obtain ⟨A, _, hA⟩ := h
      obtain ⟨B, hb, hy⟩ := ih hA
      exact ⟨.arrow A B, .lam hb, hy⟩
  | app fn arg ihFn ihArg =>
      rw [searchTypes] at h
      obtain ⟨F, hf, ha⟩ := ihFn h
      cases F with
      | base b => cases ha
      | arrow A B =>
          obtain ⟨hy, hArg⟩ := Bool.and_eq_true_iff.mp ha
          obtain ⟨A', ht, heq⟩ := ihArg hArg
          cases of_decide_eq_true heq
          exact ⟨B, .app hf ht, hy⟩

private theorem searchContexts_iff (choices : List (Ty Unit)) (n : Nat)
    (accept : List (Ty Unit) → Bool) :
    searchContexts choices n accept = true ↔
      ∃ Γ, Γ.length = n ∧ (∀ A ∈ Γ, A ∈ choices) ∧ accept Γ = true := by
  induction n generalizing accept with
  | zero => simp [searchContexts]
  | succ n ih =>
      rw [searchContexts, List.any_eq_true]
      constructor
      · rintro ⟨A, hA, h⟩
        obtain ⟨Γ, hlen, hall, ht⟩ := (ih _).mp h
        exact ⟨A :: Γ, by simp [hlen], by simpa using ⟨hA, hall⟩, ht⟩
      · rintro ⟨Γ, hlen, hall, ht⟩
        cases Γ with
        | nil => simp at hlen
        | cons A Γ =>
            refine ⟨A, hall A (by simp), (ih _).mpr ⟨Γ, by simpa using hlen, ?_, ht⟩⟩
            exact fun B hB => hall B (List.mem_cons_of_mem _ hB)

-- Collect the distinct arrow types required at arrow introductions and eliminations.
-- Any mapping that preserves their two components preserves the derivation in the search.
private theorem searchTypes_demands (h : HasType Γ term T) :
    ∃ demanded : Finset (Ty Nat), demanded.card ≤ arrowCount term ∧
      ∀ (choices : List (Ty Unit)) (f : Ty Nat → Ty Unit) (accept : Ty Unit → Bool),
        (∀ A, f A ∈ choices) →
        (∀ A B, Ty.arrow A B ∈ demanded → f (.arrow A B) = .arrow (f A) (f B)) →
        accept (f T) = true → searchTypes choices (Γ.map f) term accept = true := by
  induction h with
  | var lookup =>
      refine ⟨∅, by simp, ?_⟩
      intro choices f accept _ _ ha
      simp [searchTypes, List.getElem?_map, lookup, Option.any, ha]
  | @lam Γ body A B _ ih =>
      obtain ⟨demanded, hcard, hbody⟩ := ih
      refine ⟨insert (.arrow A B) demanded, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)
      intro choices f accept hchoice hf ha
      rw [searchTypes, List.any_eq_true]
      refine ⟨f A, hchoice A, hbody choices f _ hchoice (fun C D hd =>
        hf C D (Finset.mem_insert_of_mem hd)) ?_⟩
      rwa [← hf A B (Finset.mem_insert_self _ _)]
  | @app Γ fn arg A B _ _ ihFn ihArg =>
      obtain ⟨df, cf, hf'⟩ := ihFn
      obtain ⟨da, ca, ha'⟩ := ihArg
      refine ⟨insert (.arrow A B) (df ∪ da), (Finset.card_insert_le _ _).trans ?_, ?_⟩
      · have hUnion := Finset.card_union_le df da
        simp only [arrowCount]
        omega
      · intro choices f accept hchoice hf ha
        rw [searchTypes]
        apply hf' choices f _ hchoice (fun C D hd =>
          hf C D (Finset.mem_insert_of_mem (Finset.mem_union_left _ hd)))
        rw [hf A B (Finset.mem_insert_self _ _)]
        simp only [ha, Bool.true_and]
        exact ha' choices f _ hchoice (fun C D hd =>
          hf C D (Finset.mem_insert_of_mem (Finset.mem_union_right _ hd))) (by simp)

-- Outside the demanded arrow types a single atom suffices. Equal original types
-- receive equal replacements, so all the variable and application equalities survive.
private def compress (demanded : Finset (Ty Nat)) : Ty Nat → Ty Unit
  | .base _ => .base ()
  | .arrow A B =>
      if .arrow A B ∈ demanded then .arrow (compress demanded A) (compress demanded B)
      else .base ()

private def demandRank (demanded : Finset (Ty Nat)) (T : Ty Nat) : Nat :=
  (demanded.filter fun S => typeDepth S ≤ typeDepth T).card

private theorem demandRank_lt {demanded : Finset (Ty Nat)} {S T : Ty Nat}
    (hd : T ∈ demanded) (hlt : typeDepth S < typeDepth T) :
    demandRank demanded S < demandRank demanded T := by
  apply Finset.card_lt_card
  have hsub : demanded.filter (fun U => typeDepth U ≤ typeDepth S) ⊆
      demanded.filter (fun U => typeDepth U ≤ typeDepth T) := fun U hU =>
    let ⟨hmem, hle⟩ := Finset.mem_filter.mp hU
    Finset.mem_filter.mpr ⟨hmem, hle.trans hlt.le⟩
  refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨T, Finset.mem_filter.mpr ⟨hd, le_rfl⟩, ?_⟩
  exact fun hT => Nat.not_le_of_gt hlt (Finset.mem_filter.mp hT).2

private theorem compress_depth (demanded : Finset (Ty Nat)) (T : Ty Nat) :
    typeDepth (compress demanded T) ≤ demandRank demanded T := by
  induction T with
  | base b => simp [compress, typeDepth]
  | arrow A B ihA ihB =>
      by_cases h : Ty.arrow A B ∈ demanded
      · simp only [compress, h, ite_true, typeDepth]
        have ha := demandRank_lt (S := A) h (by simp [typeDepth])
        have hb := demandRank_lt (S := B) h (by simp [typeDepth])
        omega
      · simp [compress, h, typeDepth]

private theorem compressed_search (ht : HasType Γ term T) :
    ∃ f : Ty Nat → Ty Unit, (∀ A, f A ∈ typeChoices (arrowCount term)) ∧
      ∀ accept, accept (f T) = true →
        searchTypes (typeChoices (arrowCount term)) (Γ.map f) term accept = true := by
  obtain ⟨demanded, hcard, hf⟩ := searchTypes_demands ht
  have hchoices : ∀ A, compress demanded A ∈ typeChoices (arrowCount term) := fun A =>
    (mem_typeChoices_iff _ _).mpr ((compress_depth demanded A).trans
      ((Finset.card_filter_le _ _).trans hcard))
  exact ⟨compress demanded, hchoices, fun accept ht =>
    hf _ _ accept hchoices (fun A B h => by simp [compress, h]) ht⟩

private theorem bounded_context_search (h : Typable Nat term) :
    let choices := typeChoices (arrowCount term)
    ∃ (Δ : List (Ty Unit)) (T : Ty Unit), Δ.length = contextSize term ∧
      (∀ A ∈ Δ, A ∈ choices) ∧ T ∈ choices ∧
      ∀ accept, accept T = true → searchTypes choices Δ term accept = true := by
  obtain ⟨Γ, T, ht⟩ := h
  have hscope := (contextSize_le_iff term (contextSize term)).mp le_rfl
  have hlen := (contextSize_le_iff term Γ.length).mpr (hasType_wellScoped ht)
  obtain ⟨f, choices, found⟩ := compressed_search (hasType_take ht hscope)
  refine ⟨(Γ.take (contextSize term)).map f, f T, by simp [Nat.min_eq_left hlen],
    ?_, choices T, found⟩
  intro S hS
  obtain ⟨A, _, rfl⟩ := List.mem_map.mp hS
  exact choices A

private def restore : Ty Unit → Ty Nat
  | .base _ => .base 0
  | .arrow A B => .arrow (restore A) (restore B)

private theorem restore_typing {Γ : List (Ty Unit)} {T : Ty Unit} (h : HasType Γ term T) :
    HasType (Γ.map restore) term (restore T) := by
  induction h with
  | var lookup => exact .var (by simp [List.getElem?_map, lookup])
  | lam _ ih => exact .lam ih
  | app _ _ ihFn ihArg => exact .app ihFn ihArg

theorem typable_iff_bounded (term : Term) :
    Typable Nat term ↔ ∃ (Δ : List (Ty Unit)) (T : Ty Unit),
      Δ.length = contextSize term ∧ (∀ A ∈ Δ, typeDepth A ≤ arrowCount term) ∧
      typeDepth T ≤ arrowCount term ∧ HasType Δ term T := by
  constructor
  · intro h
    obtain ⟨Δ, T, hlen, hctx, hT, hfound⟩ := bounded_context_search h
    obtain ⟨S, hs, eq⟩ := searchTypes_sound (hfound (fun S => decide (S = T)) (by simp))
    cases of_decide_eq_true eq
    exact ⟨Δ, T, hlen, fun A hA => (mem_typeChoices_iff _ _).mp (hctx A hA),
      (mem_typeChoices_iff _ _).mp hT, hs⟩
  · rintro ⟨Δ, T, _, _, _, ht⟩
    exact ⟨Δ.map restore, restore T, restore_typing ht⟩

theorem isTypable_iff (term : Term) : isTypable term = true ↔ Typable Nat term := by
  simp only [isTypable, searchContexts_iff]
  constructor
  · rintro ⟨Γ, _, _, h⟩
    obtain ⟨T, ht, _⟩ := searchTypes_sound h
    exact ⟨_, _, restore_typing ht⟩
  · intro h
    obtain ⟨Δ, _, hlen, hctx, _, found⟩ := bounded_context_search h
    exact ⟨Δ, hlen, hctx, found _ rfl⟩

theorem isClosedTypable_iff (term : Term) :
    isClosedTypable term = true ↔ ClosedTypable Nat term := by
  simp only [isClosedTypable, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨T, ht, _⟩ := searchTypes_sound h
    exact ⟨_, restore_typing ht⟩
  · rintro ⟨T, ht⟩
    obtain ⟨_, _, found⟩ := compressed_search ht
    have hsize : contextSize term ≤ 0 := (contextSize_le_iff term 0).mpr (hasType_closed ht)
    exact ⟨Nat.eq_zero_of_le_zero hsize, found _ rfl⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs
