module

public import Silmaril.SSA.CASStage.Defs
import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Cases.Thms

public section
namespace SSA.CASStage.Proofs

open Nom SepAlg RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel OpSpec CAssn)
open scoped Pointwise ProdAlg

variable {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {N : sig.ThrDes} {T : ThrModel (interp A Fam) N} {Γ : Ctx sig}

variable {app : Fam → Val A → T.Fml}
    {ha : ∀ (π : FinPerm A) (Q : Fam) (y : Val A), app (π • Q) (π • y) = π • app Q y}
    (a : (casSpec T app ha).AnnIn Γ) (v : Tm sig .pure Γ (src .cas))
    (e : Tm sig .pure Γ .unit) (F G : CAssn T Γ)

theorem exchange_iff : OpSpec.Exch a v e F (rest F G) ↔ Transfer a v e F G := by
  constructor
  · exact fun h γ => h (γ, Sum.inr PUnit.unit)
  · rintro h ⟨γ, x | ⟨⟩⟩
    · rintro p ⟨b, u, hb, hu, j⟩
      exact ⟨u, b, hu, hb, join_comm j⟩
    · exact h γ

theorem hit_iff (γ : (interp A Fam).env Γ) (p : LPart A (StW A Fam) T.Fml) :
    p ∈ ((OpSpec.postAt a v e).star (rest F G)).sat (γ, Sum.inr PUnit.unit) ↔
      p ∈ ((OpSpec.preAt a v e).star G).sat γ := by
  let arg := (interp A Fam).val v γ
  have post := casSpec_post_success_iff (T := T) ha (a.at γ) arg.1 arg.2.1 arg.2.2
  constructor
  · rintro ⟨b, f, hb, hf, j⟩
    exact ⟨b, f, (post b).1 hb, hf, j⟩
  · rintro ⟨b, f, hb, hf, j⟩
    exact ⟨b, f, (post b).2 hb, hf, j⟩

theorem miss_iff (γ : (interp A Fam).env Γ) (x : Val A) (p : LPart A (StW A Fam) T.Fml) :
    p ∈ ((OpSpec.postAt a v e).star (rest F G)).sat (γ, Sum.inl x) ↔
      p ∈ ((OpSpec.preAt a v e).star F).sat γ ∧ x ≠ ((interp A Fam).val v γ).2.1 ∧
        (T.sem (app (a.at γ).fam x)).Nonempty := by
  let arg := (interp A Fam).val v γ
  have post := casSpec_post_failure_iff (T := T) ha (a.at γ) arg.1 arg.2.1 arg.2.2
  constructor
  · rintro ⟨b, f, hb, hf, j⟩
    obtain ⟨token, ne, sat⟩ := (post b x).1 hb
    exact ⟨⟨b, f, token, hf, j⟩, ne, sat⟩
  · rintro ⟨⟨b, f, token, hf, j⟩, ne, sat⟩
    exact ⟨b, f, (post b x).2 ⟨token, ne, sat⟩, hf, j⟩

theorem branches_iff (B : CAssn T (trg .cas :: Γ)) :
    ((OpSpec.postAt a v e).star (rest F G)).Entails B ↔ Branches a v e F G B := by
  constructor
  · intro h
    exact ⟨fun γ x ne sat p hp => h (γ, .inl x) ((miss_iff a v e F G γ x p).2 ⟨hp, ne, sat⟩),
      fun γ p hp => h (γ, .inr .unit) ((hit_iff a v e F G γ p).2 hp)⟩
  · rintro ⟨left, right⟩ ⟨γ, x | ⟨⟩⟩ p hp
    · obtain ⟨hf, ne, sat⟩ := (miss_iff a v e F G γ x p).1 hp
      exact left γ x ne sat hf
    · exact right γ ((hit_iff a v e F G γ p).1 hp)

theorem learn_iff : Transfer a v e F (learn a v e G) ↔ Transfer a v e F G := by
  constructor
  · intro h γ p hp
    obtain ⟨u, g, hu, ⟨hg, _⟩, j⟩ := h γ hp
    exact ⟨u, g, hu, hg, j⟩
  · intro h γ p hp
    obtain ⟨u, g, hu, hg, j⟩ := h γ hp
    obtain ⟨_, q, _, hq, _⟩ := hp
    exact ⟨u, g, hu, ⟨hg, q, hq⟩, j⟩

theorem readback_iff (γ : (interp A Fam).env Γ) (x : Val A ⊕ PUnit.{1})
    (p : LPart A (StW A Fam) T.Fml) :
    p ∈ (readback a v e F G).sat (γ, x) ↔
      p ∈ ((OpSpec.postAt a v e).star (rest F G)).sat (γ, x) ∧
        (T.sem (app (a.at γ).fam (observed ((interp A Fam).val v γ).2.1 x))).Nonempty := by
  cases x with
  | inl y =>
    exact ⟨fun h => ⟨h, ((miss_iff a v e F G γ y p).1 h).2.2⟩, fun h => h.1⟩
  | inr u =>
    constructor
    · rintro ⟨b, g, hb, ⟨hg, q, hq⟩, j⟩
      exact ⟨⟨b, g, hb, hg, j⟩, q.1, hq.1⟩
    · rintro ⟨⟨b, g, hb, hg, j⟩, q, hq⟩
      exact ⟨b, g, hb, ⟨hg, (q, Obs.none), hq, rfl⟩, j⟩

end SSA.CASStage.Proofs
