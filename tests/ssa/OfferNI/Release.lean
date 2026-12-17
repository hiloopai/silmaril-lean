module

import Silmaril.SSA.OfferNI.Thms

/-! One simultaneous renaming test at any cut just after a send.
Use the full round assumption, without a table or contact restriction. -/

open SSA SSA.Pool SSA.Nom SSA.Pool.RoundDisclosure SSA.Pool.OfferNI
open scoped Pointwise ProdAlg

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {sc D U : Finset A} {Q : Set (Y × Resource A)} {J : Set (X × Resource A)} {J' : Set (Z × Resource A)}
  {body : X → Code A (Y ⊕ X)} {target : Z → Code A (Y ⊕ Z)} {τ : X → Z} {x : X}
  {H : Env A (Heap A) (Std.Fml A) (Y ⊕ Z)} [MulAction (FinPerm A) H.Q] {q : H.Q}
  {T : Tbl A (Heap A) (Std.Fml A)} {t : A} {p : Resource A} {o : Option (Std.Fml A)}
  {word : List (PoolTraces.History.Event H)} {vs : List (Visit A (sig A) (Y ⊕ Z))}
  {last : Visit A (sig A) (Y ⊕ Z)} {y : PoolScripts.Whole (sig A) H} {K : Set (Slot A)}
  {π ρ : FinPerm A}

private theorem at_release
    (h : Square sc Q J J' body target τ) (sub : sc ⊆ D)
    (state : Supports (↑D : Set A) (Tree.ret x : Code A X)) (part : (x, p) ∈ Machine.namesPost J D)
    (lost : U ⊆ D) (off : Disjoint U (insert t (sc ∪ supp (τ x) ∪ supp p)))
    (token : ∀ R, o = some R → Disjoint U (supp R))
    (start : Start H D T t p o q) (fit : Fits Std.Fml.sem (Cfg.one T t (mapped body τ x) p o) (H.part q))
    (path : Trail (machine A) H word (vs ++ [last]) (D, Cfg.one T t (mapped body τ x) p o, q) y K)
    (send : last.turn.learnt ⊆ last.turn.made)
    (agree : ∀ w ∈ y.1, (w ∉ U ∨ (∃ s ∈ vs, s.input w) ∨ w ∈ supp (H.part y.2.2).2) → π w = ρ w) :
    (∀ i r, Takes Std.Fml.sem y.2.1.toTbl (H.part y.2.2) i r → i ∈ K → π • r = ρ • r) ∧
    (∀ a b r u σ g, Move Std.Fml.sem y.2.1 (H.part y.2.2) (.cont a b r u) σ g →
      Fits Std.Fml.sem σ g → π • MvLbl.cont a b r u = ρ • MvLbl.cont a b r u) := by
  have classify : ∀ w ∈ U, (∃ s ∈ vs, s.input w) ∨ Protected w K y.2.1 (H.part y.2.2) := by
    intro w hw
    have decision := round_protected h sub state part (lost hw) (Finset.disjoint_left.mp off hw)
      (fun R eq => Finset.disjoint_left.mp (token R eq) hw) start fit path
    exact decision.imp_left (fun input => before_send input send)
  have known := start.known (h.round D x p sub state part).2.2.1.valid.sup
  have k := Known.reach Heap.w1 (PoolTraces.History.reach_iff.mpr ⟨_, path.logged.along⟩) known
  exact ⟨fun _ _ read own => payload_agree k.pool classify agree read own,
    fun _ _ _ _ _ _ read fit' => result_agree k.pool classify
      (fun w hw h => agree w hw (h.imp_right Or.inl)) read fit'⟩
