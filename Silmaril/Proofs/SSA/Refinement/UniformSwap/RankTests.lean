module

public import Silmaril.SSA.Refinement.UniformSwap.Rank.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Thms

/-!
# Combining missed demands after a common mark

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

namespace Proofs

variable {U : Sys Z} {V : Sys Z'} {s t : Z}

theorem pre (k : Test.{u}) (r : U.Reach s t) (h : Pass U k t) : Pass U k s := by
  induction k with
  | more =>
    obtain ⟨v, w, r', m, h⟩ := h
    exact ⟨v, w, r.trans r', m, h⟩
  | all _ _ ih => exact fun i => ih i (h i)

theorem inf_iff : U.Inf s ↔ ∀ k : Test.{u}, Pass U k s := by
  constructor
  · intro h k
    induction k generalizing s with
    | all _ _ ih => exact fun i => ih i h
    | more _ ih =>
      obtain ⟨v, w, r, m, h⟩ := h.unfold
      exact ⟨v, w, r, m, ih h⟩
  · intro h
    let P := fun z => ∀ k : Test.{u}, Pass U k z
    refine ⟨P, h, fun z ok => ?_⟩
    -- For each state that misses a test, choose one it misses.
    -- Require all these tests after one and the same first mark.
    have bad : ∀ i : {x // ¬ P x}, ∃ k : Test.{u}, ¬ Pass U k i.val := fun i => Classical.not_forall.mp i.property
    let f i := (bad i).choose
    have hf i := (bad i).choose_spec
    obtain ⟨v, w, r, m, h⟩ := ok (.more (.all _ f))
    refine ⟨v, w, r, m, ?_⟩
    refine Classical.byContradiction fun hw => ?_
    exact hf ⟨w, hw⟩ (h ⟨w, hw⟩)

theorem of_paths {R : Z → Z' → Prop}
    (walk : ∀ {s t v}, R s t → U.Reach s v → ∃ w, V.Reach t w ∧ R v w)
    (mark : ∀ {s t v}, R s t → U.move s true v → ∃ w, V.move t true w ∧ R v w)
    {x y} (h : R x y) : Below U x V y := by
  intro k ok
  induction k generalizing x y with
  | all _ _ ih => exact fun i => ih i h (ok i)
  | more _ ih =>
    obtain ⟨v, w, r, m, yes⟩ := ok
    obtain ⟨v', r', rv⟩ := walk h r
    obtain ⟨w', m', rw'⟩ := mark rv m
    exact ⟨v', w', r', m', ih rw' yes⟩

theorem of_sim {R : Z → Z' → Prop} (h : U.Sim V R) {x y} (hr : R x y) : Below U x V y :=
  of_paths (fun r p => h.reach r p) (fun r m => by
    obtain ⟨b, w, e, yes, r⟩ := h.move _ _ _ _ r m
    exact ⟨w, yes rfl ▸ e, r⟩) hr

theorem of_wsim {R : Z → Z' → Prop} {μ : Z → Nat} (h : U.WSim V R μ)
    {x y} (hr : R x y) : Below U x V y :=
  of_paths (fun r p => h.reach r p) (fun r m => by
    obtain ⟨b, w, e, yes, r⟩ := h.move _ _ _ _ r m
    exact ⟨w, yes rfl ▸ e, r⟩) hr

/-- An induction hypothesis available for every demand within this one. -/
@[expose] def Within (P : Test.{u} → Prop) : Test → Prop
  | .more k => P (.more k) ∧ Within P k
  | .all I ks => P (.all I ks) ∧ ∀ i, Within P (ks i)

theorem within_self {P : Test.{u} → Prop} {k : Test} (h : Within P k) : P k := by
  cases k <;> exact h.1

/-- Stop following two runs at the first resumption. At this point
the postcondition has to preserve only the demand still outstanding. -/
theorem of_handoff {R : Z → Z' → Prop} {P : Test.{u} → Prop}
    (edge : ∀ {s t v}, R s t → U.tr s v → (∃ w, V.Reach t w ∧ R v w) ∨
      ∀ k, P k → Pass U k v → Pass V k t)
    (mark : ∀ {s t v}, R s t → U.move s true v → ∃ w, V.move t true w ∧ R v w)
    (k : Test) (hk : Within P k) {x y} (h : R x y) (ok : Pass U k x) : Pass V k y := by
  induction k generalizing x y with
  | all _ _ ih => exact fun i => ih i (hk.2 i) h (ok i)
  | more k ih =>
    obtain ⟨v, w, r, m, ok⟩ := ok
    induction r using Relation.ReflTransGen.head_induction_on generalizing y with
    | refl =>
      obtain ⟨w', mv, h'⟩ := mark h m
      exact ⟨y, w', .refl _, mv, ih hk.2 h' ok⟩
    | head e r follow =>
      rcases edge h e with ⟨t, path, h'⟩ | done
      · exact pre _ path (follow h')
      · exact done _ hk.1 ⟨v, w, r, m, ok⟩

theorem apart {W : Sys3 Z} (k : Test.{u}) :
    Pass W.joined k s ↔ Pass (W.apart fun _ => False) k s := by
  induction k generalizing s with
  | all _ _ ih => exact forall_congr' fun i => ih i
  | more _ ih =>
    constructor
    · rintro ⟨v, w, r, m, ok⟩
      exact ⟨v, w, Sys3.reach_apart_iff.mpr r, .inr m, ih.mp ok⟩
    · rintro ⟨v, w, r, m, ok⟩
      exact ⟨v, w, Sys3.reach_apart_iff.mp r, m.resolve_left (fun no => no.2 rfl), ih.mpr ok⟩

theorem within_of_all {P : Test.{u} → Prop} (h : ∀ k, P k) (k : Test) : Within P k := by
  induction k with
  | more _ ih => exact ⟨h _, ih⟩
  | all _ _ ih => exact ⟨h _, ih⟩

theorem within_mono {P Q : Test.{u} → Prop} (h : ∀ k, P k → Q k)
    (k : Test) (p : Within P k) : Within Q k := by
  induction k with
  | more _ ih => exact ⟨h _ p.1, ih p.2⟩
  | all _ _ ih => exact ⟨h _ p.1, fun i => ih i (p.2 i)⟩

end Proofs

end SSA.Sys.MarkRank
