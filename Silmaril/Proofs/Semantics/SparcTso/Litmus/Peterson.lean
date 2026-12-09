module

public import Silmaril.Semantics.SparcTso.Litmus.Defs
public import Silmaril.Semantics.SparcTso.FootprintChain.Thms
public import Silmaril.Proofs.Semantics.SparcTso.Litmus.Order
public import Mathlib.Tactic.FinCases

/-!
# Proofs: the Peterson pomset of §3.4 is not executable

Take `Λ ∈ Lin(P)`. Either `x:=1` or `x:=2` comes later in `Λ`; say thread `t`'s
global write is the later one. Prop. 3.8 (`pomsetFp_par`) splits off thread `t`,
whose environment is then `E₀;{x̄:=a};E₁;{x:=a};{x=b}`: the other thread's only
global write lies before `x:=a`. Cor. 3.7 (`FP.chain_inv`) turns its footsteps into
`⟦E₀⟧* ◁ ⟦x̄:=a⟧ ◁ ⟦E₁⟧* ◁ ⟦x:=a⟧ ◁ ⟦x=b⟧`, which `peterson_chain` shows is empty
on empty-buffer requirements.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Execution ExecutionExamples L4

/-! ## List lemmas -/

section Lists

variable {α γ δ : Type*}

theorem filterMap_singleton {g : α → Option γ} {l : List α} (hnd : l.Nodup) {c : α}
    (hc : c ∈ l) {v : γ} (hgc : g c = some v) (hother : ∀ e ∈ l, e ≠ c → g e = none) :
    l.filterMap g = [v] := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hc
  have hA : c ∉ A := fun h => (List.nodup_append.1 hnd).2.2 c h c List.mem_cons_self rfl
  have hB : c ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rw [List.filterMap_append, List.filterMap_cons, hgc,
    List.filterMap_eq_nil_iff.2 fun e he => hother e (by simp [he]) (fun h => hA (h ▸ he)),
    List.filterMap_eq_nil_iff.2 fun e he => hother e (by simp [he]) (fun h => hB (h ▸ he))]
  rfl

theorem filterMap_inr {g : α → Option (γ ⊕ δ)} :
    ∀ {A : List α}, (∀ e ∈ A, g e = none ∨ ∃ w, g e = some (.inr w)) →
      ∃ E : List δ, A.filterMap g = E.map .inr
  | [], _ => ⟨[], rfl⟩
  | a :: A, h => by
    obtain ⟨E, hE⟩ := filterMap_inr fun e he => h e (List.mem_cons_of_mem _ he)
    rcases h a List.mem_cons_self with ha | ⟨w, ha⟩
    · exact ⟨E, by rw [List.filterMap_cons, ha]; exact hE⟩
    · exact ⟨w :: E, by rw [List.filterMap_cons, ha, hE]; rfl⟩

theorem filterMap_one_inl {g : α → Option (γ ⊕ δ)} {l : List α} (hnd : l.Nodup) {c : α}
    (hc : c ∈ l) {v : γ} (hgc : g c = some (.inl v))
    (hother : ∀ e ∈ l, e ≠ c → g e = none ∨ ∃ w, g e = some (.inr w)) :
    ∃ E₀ E₁ : List δ, l.filterMap g = E₀.map .inr ++ .inl v :: E₁.map .inr := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hc
  have hA : c ∉ A := fun h => (List.nodup_append.1 hnd).2.2 c h c List.mem_cons_self rfl
  have hB : c ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  obtain ⟨E₀, h₀⟩ := filterMap_inr (g := g) (A := A) fun e he =>
    hother e (by simp [he]) (fun h => hA (h ▸ he))
  obtain ⟨E₁, h₁⟩ := filterMap_inr (g := g) (A := B) fun e he =>
    hother e (by simp [he]) (fun h => hB (h ▸ he))
  exact ⟨E₀, E₁, by rw [List.filterMap_append, List.filterMap_cons, hgc, h₀, h₁]⟩

end Lists

/-! ## Peterson -/

namespace Peterson

/-- Events of thread `t`. -/
abbrev D (t : Fin 2) : peterson₂.E → Prop := fun e => e.1 = t

theorem other_ne (t : Fin 2) : t + 1 ≠ t := by fin_cases t <;> decide

theorem isParSplit (t : Fin 2) : IsParSplit peterson₂ (D t) :=
  fun _ _ ha hb => ⟨fun h => hb (h.1.symm.trans ha), fun h => hb (h.1.trans ha)⟩

theorem proper (t : Fin 2) : Proper peterson₂ (D t) :=
  ⟨⟨(t, 0), rfl⟩, ⟨(t + 1, 0), other_ne t⟩⟩

theorem petA_ne (t : Fin 2) : petA t ≠ petA (t + 1) := by fin_cases t <;> decide

/-- `parProj` of an event of the other thread. -/
theorem proj_other {t : Fin 2} {e : peterson₂.E} (h : e.1 ≠ t) :
    Slot.parProj (D t) (.inl e) = if e.2 = 1 then some (.inr (.x, petA e.1)) else none := by
  rw [parProj_neg h]
  obtain ⟨a, i⟩ := e
  fin_cases i <;> rfl

theorem thread (t : Fin 2) (es : List peterson₂.E) (hnd : es.Nodup) (hall : ∀ e, e ∈ es)
    (hpw : es.Pairwise fun a b => ¬ peterson₂.lt b a) (xs ys : List peterson₂.E)
    (hes : es = xs ++ (t, 1) :: ys) (hy : (t + 1, 1) ∉ ys) {s : Footstep L4 ℕ}
    (hs : FP peterson₂ (es.map .inl) s) : False := by
  have hp : s ∈ pomsetFp peterson₂ (es.map .inl) := hs
  rw [pomsetFp_par peterson₂ (D t) (isParSplit t) (proper t)] at hp
  obtain ⟨s₁, h₁, -, -, z₁, -, -, -, -, -, -⟩ := hp
  -- order facts
  rw [hes, List.pairwise_append] at hpw
  have hxs : ∀ a ∈ xs, ¬ peterson₂.lt (t, 1) a := fun a ha => hpw.2.2 a ha _ List.mem_cons_self
  have hys : ∀ b ∈ ys, ¬ peterson₂.lt b (t, 1) := (List.pairwise_cons.1 hpw.2.1).1
  rw [hes] at hnd
  have hdisj := (List.nodup_append.1 hnd).2.2
  have hnys : (t, 1) ∉ ys := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hnxs : (t, 1) ∉ xs := fun h => hdisj _ h _ List.mem_cons_self rfl
  have hmem : ∀ e, e ∈ xs ∨ e = (t, 1) ∨ e ∈ ys := fun e => by
    have := hall e; rw [hes] at this; simpa using this
  have h0 : ((t, 0) : peterson₂.E) ∈ xs := by
    rcases hmem (t, 0) with h | h | h
    · exact h
    · cases congrArg Prod.snd h
    · exact absurd ⟨rfl, show (0 : Fin 3) < 1 by decide⟩ (hys _ h)
  have h2 : ((t, 2) : peterson₂.E) ∈ ys := by
    rcases hmem (t, 2) with h | h | h
    · exact absurd ⟨rfl, show (1 : Fin 3) < 2 by decide⟩ (hxs _ h)
    · cases congrArg Prod.snd h
    · exact h
  -- the projection onto thread `t`
  set g : peterson₂.E → Option (Slot (peterson₂.induced (D t))) :=
    fun e => Slot.parProj (D t) (.inl e) with hg
  have hproj : (es.map .inl).filterMap (Slot.parProj (D t)) = es.filterMap g := by
    rw [List.filterMap_map]; rfl
  have hys' : ys.filterMap g = [.inl ⟨(t, 2), rfl⟩] := by
    refine filterMap_singleton (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2 h2
      (parProj_pos (D := D t) (e := (t, 2)) rfl) fun e he hne => ?_
    obtain ⟨a, i⟩ := e
    by_cases ha : a = t
    · subst ha
      fin_cases i
      · exact absurd ⟨rfl, show (0 : Fin 3) < 1 by decide⟩ (hys _ he)
      · exact absurd he hnys
      · exact absurd rfl hne
    · rw [hg]; simp only; rw [proj_other ha]
      split_ifs with hi
      · obtain rfl : a = t + 1 := by fin_cases a <;> fin_cases t <;> simp_all
        simp only at hi; subst hi; exact absurd he hy
      · rfl
  obtain ⟨E₀, E₁, hxs'⟩ : ∃ E₀ E₁ : List (L4 × ℕ),
      xs.filterMap g = E₀.map .inr ++ .inl ⟨(t, 0), rfl⟩ :: E₁.map .inr := by
    refine filterMap_one_inl (List.nodup_append.1 hnd).1 h0
      (parProj_pos (D := D t) (e := (t, 0)) rfl)
      fun e he hne => ?_
    obtain ⟨a, i⟩ := e
    by_cases ha : a = t
    · subst ha
      fin_cases i
      · exact absurd rfl hne
      · exact absurd he hnxs
      · exact absurd ⟨rfl, show (1 : Fin 3) < 2 by decide⟩ (hxs _ he)
    · rw [hg]; simp only; rw [proj_other ha]
      split_ifs
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
  have hΛ : (es.map .inl).filterMap (Slot.parProj (D t)) =
      chainEnv (P := peterson₂.induced (D t)) E₀
        [(⟨(t, 0), rfl⟩, E₁), (⟨(t, 1), rfl⟩, []), (⟨(t, 2), rfl⟩, [])] := by
    rw [hproj, hes, List.filterMap_append, List.filterMap_cons, hxs', hys']
    rw [show g (t, 1) = some (.inl ⟨(t, 1), rfl⟩) from parProj_pos (D := D t) (e := (t, 1)) rfl]
    simp [chainEnv]
  rw [hΛ] at h₁
  have hc := FP.chain_inv (P := peterson₂.induced (D t))
    [(⟨(t, 0), rfl⟩, E₁), (⟨(t, 1), rfl⟩, []), (⟨(t, 2), rfl⟩, [])] (by simp)
    (by
      simp only [List.map_cons, List.map_nil]
      refine List.pairwise_cons.2 ⟨fun b hb => ?_, List.pairwise_cons.2 ⟨fun b hb => ?_,
        List.pairwise_singleton _ _⟩⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨rfl, show (0 : Fin 3) < 1 by decide⟩
        · rcases List.mem_singleton.1 hb with rfl
          exact ⟨rfl, show (0 : Fin 3) < 2 by decide⟩
      · rcases List.mem_singleton.1 hb with rfl
        exact ⟨rfl, show (1 : Fin 3) < 2 by decide⟩) (fun e => by
      obtain ⟨⟨a, i⟩, h⟩ := e
      obtain rfl : a = t := h
      simp only [List.map_cons, List.map_nil]
      fin_cases i
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) E₀ h₁
  exact peterson_chain .x (petA_ne t) E₀ E₁ [] hc z₁

theorem not_executable : ¬ Executable peterson₂ := by
  rintro ⟨⟨σ, σ'⟩, -, Λ, hΛ, s, ⟨hs, -, -⟩, -⟩
  have hΛe := lin_eq_map hΛ
  obtain ⟨hnd, hall, hpw⟩ := (lin_iff_pairwise (events Λ)).1 (hΛe ▸ hΛ)
  rw [hΛe] at hs
  obtain ⟨xs, ys, hes⟩ := List.append_of_mem (hall (1, 1))
  by_cases h : ((0, 1) : peterson₂.E) ∈ ys
  · obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem h
    have hes' : events Λ = (xs ++ (1, 1) :: ys₁) ++ (0, 1) :: ys₂ := by simp [hes]
    have hnd' := hnd
    rw [hes'] at hnd'
    have hy : ((0 + 1, 1) : peterson₂.E) ∉ ys₂ := fun h' =>
      (List.nodup_append.1 hnd').2.2 (1, 1) (by simp) (1, 1) (List.mem_cons_of_mem _ h') rfl
    exact thread 0 _ hnd hall hpw _ _ hes' hy hs
  · exact thread 1 _ hnd hall hpw _ _ hes h hs

end Peterson

end Silmaril.Proofs.Semantics.SparcTso.Litmus
