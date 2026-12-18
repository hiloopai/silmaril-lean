module

public import Silmaril.SSA.StagePrefix.Gate.Defs

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

namespace Proofs

variable {H : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A)} {ok : H.Q → Prop}
  {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × H.Q} {b acc : Bool}

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Surviving feedback keys characterize the labels allowed at a shut gate with no exception. -/
theorem keeps_iff {σ ρ : Cfg 𝔸 S W Fml (Y ⊕ A)} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A)} (h : Move sem σ g l ρ g') :
    KeepsFeedback σ ρ ↔ ∀ t a p tk, l ≠ .cont t (.inr a) p tk := by
  cases h with
  | quiet | node =>
    exact ⟨fun _ _ _ _ _ e => (nomatch e), fun _ _ _ _ hv => FMap.mem_dom_iff.mpr ⟨_, hv⟩⟩
  | cont hv _ _ =>
    constructor
    · rintro keep t a p tk e
      cases e
      exact Finset.notMem_erase _ _ (keep _ _ _ hv)
    · intro no t a p hx
      apply Finset.mem_erase.mpr
      refine ⟨fun eq => ?_, FMap.mem_dom_iff.mpr ⟨_, hx⟩⟩
      subst t
      cases Option.some.inj (hv.symm.trans hx)
      exact no _ _ _ _ rfl

/-- The gate tests the old flag. Even a marked collection of feedback
cannot set its own permission. Exits do not need permission. -/
theorem gate_move_iff :
    (sys M sem (H.gate ok)).move (flagged u b) acc (flagged v (b || acc)) ↔
    (sys M sem H).move u acc v ∧ (b = true ∨ ok u.2.2 ∨ KeepsFeedback u.2.1 v.2.1) := by
  rcases u with ⟨D, σ, q⟩
  rcases v with ⟨D', ρ, q'⟩
  constructor
  · intro m
    cases m with
    | mk fit act mv post fresh =>
      refine ⟨EMove.mk fit act.1 mv post fresh, ?_⟩
      by_cases hb : b = true
      · exact .inl hb
      by_cases ho : ok q
      · exact .inr (.inl ho)
      right; right
      refine (keeps_iff mv).mpr (fun t a p tk eq => ?_)
      exact (act.2.2 t a p tk eq).elim hb ho
  · rintro ⟨m, cond⟩
    cases m with
    | mk fit act mv post fresh =>
      refine EMove.mk fit ⟨act, rfl, ?_⟩ mv post fresh
      intro t a p tk eq
      rcases cond with hb | ho | keep
      · exact .inl hb
      · exact .inr ho
      · exact ((keeps_iff mv).mp keep t a p tk eq).elim

private theorem pending {t z p} (m : (sys M sem H).move u acc v)
    (hv : v.2.1.out.val t = some (z, p)) : u.2.1.out.val t = some (z, p) := by
  cases m with
  | mk _ _ h _ _ =>
    cases h with
    | quiet | node => exact hv
    | cont =>
      have ne := (Finset.mem_erase.mp (FMap.mem_dom_iff.mpr ⟨_, hv⟩)).1
      exact (FMap.val_erase_of_ne _ ne).symm.trans hv

private theorem keys (h : Relation.ReflTransGen (fun x y => (sys M sem H).move x false y) u v) :
    v.2.1.out.dom ⊆ u.2.1.out.dom := by
  induction h with
  | refl => exact subset_rfl
  | tail _ m ih =>
    cases m with
    | mk _ _ mv _ _ => exact mv.ids.2.trans ih

private theorem tail_gate
    (h : Relation.ReflTransGen (fun x y => (sys M sem H).move x false y) u v)
    (allow : b = true ∨ KeepsFeedback u.2.1 v.2.1) :
    Relation.ReflTransGen (fun x y => (sys M sem (H.gate ok)).move x false y)
      (flagged u b) (flagged v b) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a c m rest ih =>
    have first := allow.imp_right fun keep => show KeepsFeedback a.2.1 c.2.1 from
      fun t z p hv => keys rest (keep t z p hv)
    have next := allow.imp_right fun keep => show KeepsFeedback c.2.1 v.2.1 from
      fun t z p hv => keep t z p (pending m hv)
    have one := (gate_move_iff (ok := ok)).mpr ⟨m, first.imp_right Or.inr⟩
    rw [Bool.or_false] at one
    exact (ih next).head one

/-- A matched move and its entire unmarked tail pass the gate if it
was open or no pending feedback key is lost over the block. -/
theorem gate_block (m : (sys M sem H).move u acc v)
    (rest : Relation.ReflTransGen (fun x y => (sys M sem H).move x false y) v w)
    (allow : b = true ∨ KeepsFeedback u.2.1 w.2.1) :
    (sys M sem (H.gate ok)).move (flagged u b) acc (flagged v (b || acc)) ∧
    Relation.ReflTransGen (fun x y => (sys M sem (H.gate ok)).move x false y)
      (flagged v (b || acc)) (flagged w (b || acc)) := by
  constructor
  · apply gate_move_iff.mpr
    refine ⟨m, allow.imp_right fun keep => .inr ?_⟩
    exact fun t a p hv => keys rest (keep t a p hv)
  · apply tail_gate rest
    rcases allow with rfl | keep
    · exact .inl rfl
    · exact .inr (fun t a p hv => keep t a p (pending m hv))

end Proofs

end SSA.Pool.StagePrefix
