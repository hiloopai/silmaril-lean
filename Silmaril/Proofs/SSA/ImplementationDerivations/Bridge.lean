module

public import Silmaril.SSA.ImplementationDerivations.Bridge.Defs

/-! Share sequential bodies with the threaded calculus of Neel Krishnaswami. -/

public section

namespace SSA.Ref.ImplementationDerivations.Proofs

open Nom Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I)

variable {Γ Δ : Ctx S} {l : S.LTy} {p : S.CTy} (u : RTm I Γ l p)

theorem seq_subst (s : Sequential u) (σ : Subst Γ Δ) : Sequential (u.subst σ) := by
  induction u generalizing Δ <;> simp only [RTm.subst, Sequential] at * <;> tauto

theorem embed_subst (s : Sequential u) (σ : Subst Γ Δ) :
    embed T (u.subst σ) (seq_subst u s σ) = (embed T u s).subst σ := by
  revert Δ
  induction u <;> intro Δ σ <;> first
    | exact False.elim s
    | try first
        | rename_i ih ih'; specialize @ih s.1; specialize @ih' s.2
        | rename_i ih; specialize @ih s
      simp only [embed, RTm.subst, CTm.subst, *]

theorem embed_local (s : Sequential u) : (embed T u s).Local ↔ NoInhale u := by
  induction u <;> first
    | exact False.elim s
    | try first
        | rename_i ih ih'; specialize ih s.1; specialize ih' s.2
        | rename_i ih; specialize ih s
      simp only [embed, CTm.Local, NoInhale, *]

variable (A : ImplementationMaps.Syntax I) (keep : A.body I.sched.ch.kind = none)
  (seq : ∀ f c, A.body f = some c → Sequential c)

theorem seq_represent (s : Sequential u) : Sequential (ImplementationMaps.represent A keep u) := by
  induction u <;> simp only [Sequential, ImplementationMaps.represent] at * <;> tauto

include seq in
theorem seq_term (s : Sequential u) : Sequential (A.term u) := by
  induction u
  case op f v r ih =>
    unfold ImplementationMaps.Syntax.term
    cases hb : A.body f with
    | none => exact ih s
    | some c => exact ⟨ih s, seq_subst c (seq f c hb) _⟩
  all_goals simp only [ImplementationMaps.Syntax.term, Sequential] at *
  all_goals tauto

private theorem embed_call {f : S.EOp} (c : Option (ImplementationMaps.Body I f))
    (sc : ∀ t, c = some t → Sequential t) (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) (sr : Sequential r)
    (h : Sequential (ImplementationMaps.call c v r)) :
    embed T (ImplementationMaps.call c v r) h = call (c.pmap (embed T) sc) v (embed T r sr) := by
  cases c with
  | none => rfl
  | some t => simp only [ImplementationMaps.call, call, Option.pmap, embed, embed_subst T t (sc t rfl)]

theorem fromReduct_term (s : Sequential u) :
    (fromReduct T A keep seq).term
      (embed ((Runtime.atomic A keep).threads T) (ImplementationMaps.represent A keep u)
        (seq_represent u A keep s)) =
      embed T (A.term u) (seq_term u A seq s) := by
  induction u
  case op f v r ih =>
    simp only [embed, ImplementationMaps.represent, Translation.term, ImplementationMaps.Syntax.term]
    rw [ih s, embed_call T (A.body f) (seq f) _ _ (seq_term r A seq s)]
    rfl
  all_goals first
    | exact False.elim s
    | try first
        | rename_i ih ih'; specialize ih s.1; specialize ih' s.2
        | rename_i ih; specialize ih s
      simp only [embed, ImplementationMaps.represent, Translation.term,
        ImplementationMaps.Syntax.term, *]
  all_goals rfl

theorem fromReduct_local (no : ∀ f c, A.body f = some c → NoInhale c) :
    ∀ f c, (fromReduct T A keep seq).body f = some c → c.Local := by
  intro f c hc
  simp only [fromReduct, Option.pmap_eq_some_iff] at hc
  obtain ⟨t, _, h, rfl⟩ := hc
  exact (embed_local T t _).mpr (no f t h)

end SSA.Ref.ImplementationDerivations.Proofs
