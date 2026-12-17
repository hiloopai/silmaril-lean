module

import Silmaril.SSA.KrishnaswamiUnifPrefix.Thms

/-! Clients of Neel Krishnaswami’s L2 at dc3d3179.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-unif-prefix.md`. -/

universe u

namespace SSA.SC.Pool.UnifPrefixTests

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg A W] {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {E : SSA.Pool.Env A W F Y} [MulAction (FinPerm A) E.Q] {G : Finset A}
  {Rs : Z → Part A W F → Tree (thrSigF A F S).R Y → Prop}

/-- The stage in the note suppresses marks from threads of the rest. The liberal
observer can still carry marks. Its state and the outside reply can have different types. -/
theorem named_over_liberal {F₀ : E.Q → Prop}
    (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (hs : ∀ π : FinPerm A, (∀ a ∈ G, π a = a) → ∀ z r v, Rs z r v → Rs (π • z) (π • r) (π • v))
    (hN : E.Named G) (hF : ∀ π : FinPerm A, (∀ a ∈ G, π a = a) → ∀ q, F₀ q → F₀ (π • q)) :
    (Env.lazy M sem (Env.liberal M sem E F₀) G Rs (fun _ => False)).Named G :=
  Env.Named.lazy hW hM hE hI hf hs (Env.Named.liberal hW hM hE hI hf hN hF)
    (fun _ _ _ h => h)

variable {mark : E.Q → Prop}

/-- Waiting set in the ordinary state or stored successor of a middle state. -/
def waiting : (Env.lazy M sem E G Rs mark).Q → Finset A :=
  Sum.elim LzSt.wait fun x => x.1.wait

/-- No observer move from a middle state can itself be marked or change the saved successor. -/
theorem middle_exit (x : LzSt A S W F Y E.Q) (p : Part A W F)
    (q : (Env.lazy M sem E G Rs mark).Q) (B N : Finset A)
    (l : MvLbl A W F Z) (acc : Bool) :
    (Env.lazy M sem E G Rs mark).move (.inr (x, p)) B N l acc q ↔
      q = .inl x ∧ B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ acc = false := by
  cases q with
  | inr y => exact ⟨False.elim, fun h => nomatch h.1⟩
  | inl y => exact ⟨fun h => ⟨congrArg Sum.inl h.1, h.2⟩, fun h => ⟨Sum.inl.inj h.1, h.2⟩⟩

/-- Even an otherwise admissible outward contact is disallowed if it names a stand-in. -/
theorem refuses_waiting {x y : (Env.lazy M sem E G Rs mark).Q}
    {l : MvLbl A W F Z} {B N : Finset A} {acc : Bool} {w : A}
    (hw : w ∈ waiting x) (hl : w ∈ l.names) :
    ¬ (Env.lazy M sem E G Rs mark).move x B N l acc y := fun h =>
  Finset.disjoint_left.mp (Env.Conf.lazy.lbl _ _ _ _ _ _ h).1 hl hw

/-- To exclude disclosures even by a *native* move, start with a known, sound pool and
a reserved support disjoint from the waiting set. No condition on the proposed observer
part or on the existence of a matching lazy move is required here. -/
theorem native_exclusion (hW : NomSepAlg.W1 A W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {u v : Finset A × Cfg A S W F Z × (Env.lazy M sem E G Rs mark).Q}
    (run : (sys M sem (Env.lazy M sem E G Rs mark)).Reach u v)
    (known : Known (Env.lazy M sem E G Rs mark) u.1 u.2.1 u.2.2)
    (sound : Sound M sem (Env.lazy M sem E G Rs mark) u)
    (reserved : waiting u.2.2 ⊆ u.1) {s : Finset A} (sub : s ⊆ u.1)
    (support : Supports (↑s : Set A) u.2.1) (apart : Disjoint s (waiting u.2.2))
    {g g' : Part A W F} {l : MvLbl A W F Z} {σ' : Cfg A S W F Z}
    (mv : Move sem v.2.1 g l σ' g') :
    waiting v.2.2 ⊆ v.1 ∧ Disjoint l.given (waiting v.2.2) :=
  ⟨(reach_conf hW hI hM Env.Conf.lazy run known sound reserved sub support apart).1,
    reach_conf_given hW hI hM Env.Conf.lazy run known sound reserved sub support apart mv⟩

end SSA.SC.Pool.UnifPrefixTests
