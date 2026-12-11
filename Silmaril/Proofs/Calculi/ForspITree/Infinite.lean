module

public import Silmaril.Proofs.Calculi.ForspITree.Normalize

/-! # Divergence on a single path, including infinite silent suffixes -/

public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot
open ForspTyped.Partial (result)

universe u

private def Infinite {X : Type u} (R : X → X → Prop) (x : X) : Prop :=
  ∃ path : Nat → X, path 0 = x ∧ ∀ n, R (path n) (path (n + 1))

private theorem next {X : Type u} {R : X → X → Prop} {x : X} (h : Infinite R x) :
    ∃ y, R x y ∧ Infinite R y := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p 1, hp 0, fun n => p (n + 1), rfl, fun n => hp (n + 1)⟩

private theorem pathOfInvariant {X : Type u} {R : X → X → Prop} {I : X → Prop} {x : X}
    (hi : I x) (progress : ∀ a, I a → ∃ b, R a b ∧ I b) : Infinite R x := by
  have pick (a : Subtype I) : ∃ b : Subtype I, R a.val b.val := by
    obtain ⟨b, hab, hb⟩ := progress a.val a.property
    exact ⟨⟨b, hb⟩, hab⟩
  let path : Nat → Subtype I := Nat.rec ⟨x, hi⟩ (fun _ a => (pick a).choose)
  exact ⟨fun i => (path i).val, rfl, fun i => (pick (path i)).choose_spec⟩

variable {S D P W : Type} {spec : PrimSpec S D P W}

private def edge (spec : PrimSpec S D P W) (t u : Tree S D P W) : Prop :=
  Responds spec t u ∨ (t = ITree.diverge ∧ u = ITree.diverge)

private theorem noInfiniteRet {v : Outcome S D P W} (h : MayDiverge spec (ITree.ret v)) :
    False := by
  obtain ⟨_, he, _⟩ := next (R := edge spec) h
  rcases he with he | ⟨he, _⟩
  · exact noRespondRet he
  · exact ITree.ret_ne_diverge _ he

variable [DecidableEq S] {g : Rules S W} {c d : ListConfig S D P W}

private theorem opNext (h : Diverges g spec c) :
    ∃ d, Step g spec c (.more d) ∧ Diverges g spec d :=
  next (R := fun a b => Step g spec a (.more b)) h

/-- Local delays are forced on every operational path. -/
private theorem afterSilent (h : Silent g c d) (hi : Diverges g spec c) :
    Diverges g spec d := by
  induction h with
  | refl => exact hi
  | tail _ h ih =>
    obtain ⟨e, he, ht⟩ := opNext ih
    cases Result.more.inj ((h.2 spec _).mp he)
    exact ht

private theorem compress (h : Diverges g spec c) : MayDiverge spec (denote g c) := by
  let I (t : Tree S D P W) := ∃ d, denote g d = t ∧ Diverges g spec d
  apply pathOfInvariant (R := edge spec) (I := I) ⟨c, rfl, h⟩
  rintro _ ⟨d, rfl, hd⟩
  by_cases hb : denote g d = ITree.diverge
  · exact ⟨_, .inr ⟨hb, hb⟩, d, rfl, hd⟩
  obtain ⟨e, path, ready⟩ := front hb
  obtain ⟨f, hs, hf⟩ := opNext (afterSilent path hd)
  rcases ready with ⟨v, hv⟩ | ⟨p, k, hk⟩
  · have he := (hv.2 spec _).mp hs
    cases v <;> contradiction
  · obtain ⟨a, ha, he⟩ := (hk.2 spec _).mp hs
    refine ⟨denote g f, .inl ?_, f, rfl, hf⟩
    rw [path.tree, hk.tree, respondsVis]
    exact ⟨a, ha, congrArg (residual g) he⟩

private theorem expand (h : MayDiverge spec (denote g c)) : Diverges g spec c := by
  apply pathOfInvariant (R := fun a b => Step g spec a (.more b))
    (I := fun d => MayDiverge spec (denote g d)) h
  intro d hd
  rcases layer g d with ⟨r, hr⟩ | ⟨p, k, hk⟩
  · rw [hr.tree] at hd
    cases r with
    | done | error => exact (noInfiniteRet hd).elim
    | more e => exact ⟨e, (hr.2 spec _).mpr rfl, hd⟩
  · obtain ⟨t, he, ht⟩ := next (R := edge spec) hd
    rw [hk.tree] at he
    rcases he with he | ⟨hb, _⟩
    · obtain ⟨a, ha, rfl⟩ := respondsVis.mp he
      change MayDiverge spec (residual g (k a)) at ht
      cases hv : k a with
      | done | error => rw [hv] at ht; exact (noInfiniteRet ht).elim
      | more e => exact ⟨e, (hk.2 spec _).mpr ⟨a, ha, hv⟩, by rw [hv] at ht; exact ht⟩
    · exact (ITree.vis_ne_diverge _ _ hb).elim

theorem divergesIff : MayDiverge spec (denote g c) ↔ Diverges g spec c :=
  ⟨expand, compress⟩

theorem bottomIff :
    denote g c = ITree.diverge ↔ Diverges g (fun _ _ _ => False) c := by
  rw [← divergesIff]
  constructor
  · intro h
    exact ⟨fun _ => ITree.diverge, h.symm, fun _ => .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨path, h, he⟩
    rcases he 0 with ⟨_, _, _, _, _, hn, _⟩ | ⟨hb, _⟩
    · exact hn.elim
    · exact h.symm.trans hb

end Silmaril.Calculi.ForspITree.Proofs
