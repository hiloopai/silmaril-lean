module

public import Silmaril.Proofs.Calculi.Forth.Denotation.Paths.Normalize

/-! # Infinite paths in the machine and in the weak tree -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs
open Effects Elgot

universe u

private def Infinite {X : Type u} (R : X → X → Prop) (x : X) : Prop :=
  ∃ path : Nat → X, path 0 = x ∧ ∀ n, R (path n) (path (n + 1))

private theorem next {X : Type u} {R : X → X → Prop} {x : X} (h : Infinite R x) :
    ∃ y, R x y ∧ Infinite R y := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p 1, hp 0, fun n => p (n + 1), rfl, fun n => hp (n + 1)⟩

private theorem infiniteOfProgress {X : Type u} {R : X → X → Prop} {I : X → Prop} {x : X}
    (hx : I x) (progress : ∀ a, I a → ∃ b, R a b ∧ I b) : Infinite R x := by
  have pick (a : Subtype I) : ∃ b : Subtype I, R a.val b.val := by
    obtain ⟨b, hab, hb⟩ := progress a.val a.property
    exact ⟨⟨b, hb⟩, hab⟩
  let path : Nat → Subtype I := Nat.rec ⟨x, hx⟩ (fun _ a => (pick a).choose)
  exact ⟨fun n => (path n).val, rfl, fun n => (pick (path n)).choose_spec⟩

variable {A N P W B : Type} {spec : PrimSpec A P W}

private def edge (spec : PrimSpec A P W) (t u : ITree.Tree (Event A P W) B) : Prop :=
  Responds spec t u ∨ (t = ITree.diverge ∧ u = ITree.diverge)

private theorem noInfiniteRet {v : B} (h : MayDiverge spec (ITree.ret v)) : False := by
  obtain ⟨_, he, _⟩ := next (R := edge spec) h
  rcases he with he | ⟨he, _⟩
  · exact noResponse he
  · exact ITree.ret_ne_diverge _ he

variable {rules : Rules A N P} {c d : Config A N P W}

private theorem opNext (h : Diverges rules spec c) :
    ∃ d, Step rules spec c (.inr d) ∧ Diverges rules spec d :=
  next (R := fun c d => Step rules spec c (.inr d)) h

/-- Each silent step is forced, even when the relation branches at requests. -/
private theorem Silent.diverges (h : Silent rules c d) (hc : Diverges rules spec c) :
    Diverges rules spec d := by
  induction h with
  | refl => exact hc
  | tail _ hd ih =>
    obtain ⟨e, he, ht⟩ := opNext ih
    cases Sum.inr.inj ((allows hd).mp he)
    exact ht

/-- Skip a finite silent prefix at each visible root. A silent tail stays at bottom. -/
private theorem compress (h : Diverges rules spec c) : MayDiverge spec (tree rules c) := by
  let I t := ∃ d, tree rules d = t ∧ Diverges rules spec d
  apply infiniteOfProgress (R := edge spec) (I := I) ⟨c, rfl, h⟩
  rintro _ ⟨d, rfl, hd⟩
  by_cases hb : tree rules d = ITree.diverge
  · exact ⟨_, .inr ⟨hb, hb⟩, d, rfl, hd⟩
  obtain ⟨e, path, hv⟩ := front hb
  obtain ⟨f, hs, hf⟩ := opNext (path.diverges hd)
  rcases hv with ⟨v, he⟩ | ⟨p, rest, he⟩
  · cases (allows he).mp hs
  · obtain ⟨a, ha, hr⟩ := (allows he).mp hs
    refine ⟨tree rules f, .inl ?_, f, rfl, hf⟩
    rw [path.tree, tree_request he, respondsVis]
    exact ⟨a, ha, congrArg (residual rules) hr⟩

/-- Restore one machine step while preserving the existence of an infinite tree path. -/
private theorem expand (h : MayDiverge spec (tree rules c)) : Diverges rules spec c := by
  apply infiniteOfProgress (R := fun c d => Step rules spec c (.inr d))
    (I := fun c => MayDiverge spec (tree rules c)) h
  intro d h
  cases hd : dispatch rules d with
  | step r =>
    rw [tree_step hd] at h
    cases r with
    | inl v => exact (noInfiniteRet h).elim
    | inr e => exact ⟨e, (allows hd).mpr rfl, h⟩
  | request p rest =>
    obtain ⟨t, he, ht⟩ := next (R := edge spec) h
    rw [tree_request hd] at he
    rcases he with he | ⟨hb, _⟩
    · obtain ⟨a, ha, rfl⟩ := respondsVis.mp he
      change MayDiverge spec (residual rules (resume rest a)) at ht
      cases hr : resume rest a with
      | inl v => rw [hr] at ht; exact (noInfiniteRet ht).elim
      | inr e =>
        rw [hr] at ht
        exact ⟨e, (allows hd).mpr ⟨a, ha, hr⟩, ht⟩
    · exact (ITree.vis_ne_diverge _ _ hb).elim

theorem divergesIff : MayDiverge spec (tree rules c) ↔ Diverges rules spec c :=
  ⟨expand, compress⟩

theorem bottomIff : tree rules c = ITree.diverge ↔ Diverges rules (fun _ _ _ => False) c := by
  rw [← divergesIff]
  constructor
  · intro h
    exact ⟨fun _ => ITree.diverge, h.symm, fun _ => .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨path, h, he⟩
    rcases he 0 with ⟨_, _, _, _, _, hn, _⟩ | ⟨hb, _⟩
    · exact hn.elim
    · exact h.symm.trans hb

end Silmaril.Calculi.Forth.Denotation.Proofs
