module

public import Silmaril.Semantics.SparcTso.Execution.Defs
public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Basic

/-!
# Proofs: footsteps of chains (a construction helper)

A sufficient condition for membership in `⟦P⟧_Λ` when `P` is a chain
`λ₁ < ⋯ < λₙ` and `Λ = E₀;{λ₁};E₁;⋯;{λₙ};Eₙ` with foreign writes `Eᵢ`: every
footstep of `⟦E₀⟧* ◁ ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*` is in `⟦P⟧_Λ`, by repeated
`Seq` splits off the first event.

This is only the `⊇` half of Cor. 3.7. It is restated publicly as `FP.of_chain` in
`Execution.Thms` for downstream bridges. The corollary itself (both inclusions)
belongs to the footprint development and should supersede it.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Execution

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

omit [DecidableEq Loc] in
theorem mem_seqFp {A B : Set (Footstep Loc Val)} {s₁ s₂ : Footstep Loc Val} (h₁ : s₁ ∈ A)
    (h₂ : s₂ ∈ B) (ok : SeqOk s₁ s₂) : s₁.seq s₂ ∈ seqFp A B :=
  ⟨s₁, h₁, s₂, h₂, ok, rfl⟩

theorem chain_mem_aux (n : ℕ) : ∀ (P : Pomset.{u} (Act Loc Val))
    (segs : List (P.E × List (Loc × Val))), segs.length = n →
    segs ≠ [] → (segs.map Prod.fst).Pairwise P.lt → (∀ e, e ∈ segs.map Prod.fst) →
    ∀ (E₀ : List (Loc × Val)) (s : Footstep Loc Val),
    s ∈ seqFp (envFp E₀) (chainFp (segs.map fun p => (P.label p.1, p.2))) →
    FP P (chainEnv E₀ segs) s := by
  induction n with
  | zero => intro P segs hl hne; exact absurd (List.length_eq_zero_iff.1 hl) hne
  | succ n ih =>
  intro P segs hl hne hpw hall E₀ s hs
  match segs, hl with
  | p :: rest, hl =>
    obtain ⟨e, E⟩ := p
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hpw
    rcases rest with _ | ⟨q, rest'⟩
    · have he : ∀ e', e' = e := fun e' => by simpa using hall e'
      have hs' : s ∈ seqFp (seqFp (envFp E₀) (P.label e).footprint) (envFp E) := by
        simpa [chainFp, seqFp_unitFp, seqFp_assoc] using hs
      simpa [chainEnv] using FP.act P e he E₀ E s hs'
    · set rest := q :: rest' with hrest
      have hlt : ∀ b ∈ rest, P.lt e b.1 := fun b hb => hpw.1 b.1 ⟨b, hb, rfl⟩
      have hne' : ∀ b ∈ rest, b.1 ≠ e := fun b hb h => P.lt_irrefl e (h ▸ hlt b hb)
      let D : P.E → Prop := (· = e)
      let segs' : List ((P.induced fun a => ¬ D a).E × List (Loc × Val)) :=
        rest.pmap (fun b hb => (⟨b.1, hb⟩, b.2)) hne'
      have hmap : segs'.map (fun b => ((b.1.1 : P.E), b.2)) = rest := by
        simp only [segs', List.map_pmap]; exact List.pmap_eq_self.2 fun _ _ => rfl
      simp only [List.map_cons, chainFp] at hs
      rw [← seqFp_assoc, ← seqFp_assoc (envFp E₀)] at hs
      obtain ⟨s₁, h₁, s₂, h₂, ok, rfl⟩ := hs
      have hD : ∀ a b, D a → ¬ D b → P.lt a b := by
        intro a b ha hb
        obtain rfl : a = e := ha
        obtain ⟨b', hb', rfl⟩ : ∃ b' ∈ rest, b'.1 = b := by
          have := hall b
          simp only [List.map_cons, List.mem_cons, List.mem_map] at this
          rcases this with h | h
          · exact absurd h hb
          · simpa using h
        exact hlt b' hb'
      have f₁ : FP (P.induced D) (E₀.map .inr ++ .inl ⟨e, rfl⟩ :: E.map .inr) s₁ :=
        FP.act (P.induced D) ⟨e, rfl⟩ (fun a => Subtype.ext a.2) E₀ E s₁ h₁
      have f₂ : FP (P.induced fun a => ¬ D a) (chainEnv [] segs') s₂ := by
        refine ih _ segs' (by simpa [segs'] using hl) (by simp [segs', rest]) ?_ ?_ [] s₂ ?_
        · simp only [segs', List.map_pmap]
          exact (List.pairwise_pmap _).2 ((List.pairwise_map.1 hpw.2).imp fun h _ _ => h)
        · intro b
          obtain ⟨b', hb', hbb⟩ : ∃ b' ∈ rest, b'.1 = b.1 := by
            have := hall b.1
            simp only [List.map_cons, List.mem_cons, List.mem_map] at this
            rcases this with h | h
            · exact absurd h b.2
            · simpa using h
          rw [← hmap] at hb'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb'
          exact List.mem_map.2 ⟨c, hc, Subtype.ext hbb⟩
        · change s₂ ∈ seqFp unitFp _
          rw [unitFp_seqFp]
          have : (segs'.map fun p => ((P.induced fun a => ¬ D a).label p.1, p.2)) =
              rest.map fun p => (P.label p.1, p.2) := by
            rw [← hmap, List.map_map]; rfl
          rw [this]; exact h₂
      have := FP.seq P D hD _ _ s₁ s₂ f₁ f₂ ok
      convert this using 1
      simp only [chainEnv, List.map_append, List.map_map, List.flatMap_cons, List.map_cons,
        List.map_nil, List.nil_append, List.append_assoc, List.cons_append]
      have hl₁ : ∀ (Q : P.E → Prop), (Slot.lift Q ∘ Sum.inr : Loc × Val → Slot P) = Sum.inr :=
        fun _ => funext fun _ => rfl
      rw [hl₁, List.map_flatMap, ← hmap, List.flatMap_map]
      refine congrArg (_ ++ ·) (congrArg (Sum.inl e :: ·) (congrArg (_ ++ ·)
        (congrArg (List.flatMap · segs') (funext fun b => ?_))))
      simp only [List.map_cons, List.map_map, hl₁]
      rfl

theorem chain_mem {P : Pomset.{u} (Act Loc Val)} (segs : List (P.E × List (Loc × Val)))
    (hne : segs ≠ []) (hpw : (segs.map Prod.fst).Pairwise P.lt)
    (hall : ∀ e, e ∈ segs.map Prod.fst) (E₀ : List (Loc × Val)) (s : Footstep Loc Val)
    (hs : s ∈ seqFp (envFp E₀) (chainFp (segs.map fun p => (P.label p.1, p.2)))) :
    FP P (chainEnv E₀ segs) s :=
  chain_mem_aux _ P segs rfl hne hpw hall E₀ s hs

end Silmaril.Proofs.Semantics.SparcTso.Execution
