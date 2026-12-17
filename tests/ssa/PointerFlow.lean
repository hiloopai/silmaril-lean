module

import Silmaril.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Thms

/-! Public clients for projected ghost data in Neel Krishnaswami's base calculus. -/

open SSA SSA.Std SSA.Ref SSA.Nom SSA.BasePreservation Escape PointerFlow

-- At any old location x the second address may equal the added location.
example (x extra : ℕ) :
    SepAlg.emp ∈ (Example.offer ℕ []).sat (((), x), (x, extra)) :=
  (Example.offered ℕ [] _ _ _).mpr ⟨rfl, rfl⟩

example :
    let p := Example.code ℕ
    ProducerTest.Escaping p ∧ IsolatedCell.Remaining p ∧
      ¬ ObservationRelay.Ready p (ObservationRelay.relay true p.c) ∧ Proven (ProducerTest.fresh p) :=
  ⟨Example.escaping ℕ, Example.remaining ℕ, Example.outside_relay ℕ (.same _) true,
    PointerFlow.fresh (Example.checked ℕ []) (fun γ _ => Visibility.Example.visible ℕ γ) (Example.trial ℕ)⟩

-- An observation may offer any keys and any number of self-pointers.
-- It need not end in a direct jump.
example {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy} (P : Assn (model ℕ) (A :: Γ))
    (self : ∀ δ w, w ∈ P.sat δ → ∀ k v, w.val k = some (.name v) → k = v)
    {r : RTm (model ℕ) (A :: Γ) l .reg} (hr : Checked r) :
    Checked (.observe A P r) :=
  .observe (.inl (Agrees.of_links (fun δ w h k v e => .inl (self δ w h k v e)))) hr

-- Apply the new test at replacement. No code condition on the caller.
example (s : Site ℕ) (A : sig.Ty) (h : Checked s.c)
    (ok : ∀ γ, (s.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden s.Q γ)
    (c : WithSites s.produce) (d : WithSites s.left) (e : WithSites s.right) :
    Proven (BaseStructure.wk A s.equation) :=
  WithSites.weaken (.replace s ⟨ok, .inl h⟩ c d e) A

example {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model ℕ) Γ l}
    {u v : RTm (model ℕ) Γ l (.lab k)} {X Y : LTyR (model ℕ) Γ k}
    {Z : LTyR (model ℕ) (Addr :: Γ) k} (a : WithSites (.eqLab L u v X))
    (b : WithSites (.eqLab L u v Y)) (c : WithSites (.eqLab L.wk u.wk v.wk Z)) :
    Proven (.eqLab L u v (X.meet Y)) ∧ Proven (.eqLab L u v Z.ex) :=
  ⟨PointerFlow.meet a b, PointerFlow.ex c⟩

#check PointerFlow.typed
#check PointerFlow.compare
#print axioms SSA.BasePreservation.PointerFlow.Example.comparison
