module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune

/-! # Proofs for repeating a lookup at an internal node -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open AdaptiveAlias.Example
open SumTree.Example
open TreeRepeat.Example (leafCtx)
open TreeRepeatProofs TreePruneProofs

theorem nodesPure : tree.NodesPure false := ⟨rfl, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, trivial⟩

/-- The inner `find(x)` is the weakened outer key. -/
theorem not_keysOK : ¬ tree.KeysOK false .root := fun h =>
  h.2.2.1.2.1 (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)))

theorem leafOK (j : Fin 4) (hj : (leafCtx.snoc (.base ())).get j = .base ())
    (dead : LeafFill FindOp (innerCtx.snoc .unit) .unit)
    (hd : (∀ i, IsPure false (dead.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty Unit) (dead.q i).op)) ∧
      ProdCalls (α := Unit) false dead.body) : tree.LeafOK false (fill j hj dead) :=
  ⟨⟨⟨⟨fun i => i.elim0, ⟨fun _ => trivial, trivial⟩⟩, ⟨fun i => i.elim0, trivial⟩⟩, hd⟩,
    ⟨fun i => i.elim0, trivial⟩⟩

/-- The known key along the outer left branch. -/
abbrev known₁ : List (Query FindOp innerCtx × Tm Empty FindOp 2) :=
  liftK (.base ()) [] ++
    [(branchKey FindOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) (.base ()), .inl (.bv 0))]

/-- The known keys at the deeper node. -/
abbrev known₂ : List (Query FindOp leafCtx × Tm Empty FindOp 3) :=
  liftK (.base ()) known₁ ++
    [(branchKey FindOp.find (.var 1 () rfl : Symbol innerCtx (.base ())) (.base ()), .inl (.bv 0))]

theorem known₂_typed : TypedK known₂ :=
  known_left_typed find_trg (.var 1 () rfl : Symbol innerCtx (.base ()))
    (known_left_typed (Kn := []) find_trg (.var 0 () rfl : Symbol oneAtom (.base ()))
      (fun _ h => by cases h))

/-- Along the outer left branch, the inner scrutinee is the payload `inl a`. -/
theorem inner_known :
    scrut known₁ (⟨.find, .var 1 () rfl⟩ : Query FindOp innerCtx) = .inl (.bv 0) := by
  change (lookupK known₁ (⟨.find, .var 1 () rfl⟩ : Query FindOp innerCtx)).getD _ = _
  rw [show lookupK known₁ (⟨.find, .var 1 () rfl⟩ : Query FindOp innerCtx) = some (.inl (.bv 0))
    from lookupK_cons_eq rfl]
  rfl

/-- Each fill is natively its scrutinee-read form. -/
theorem read (F : tree.Fill .unit) :
    Equiv false Γ₀ oneAtom (tree.term F) (termQ tree F []) .unit := by
  have E := termP_termQ tree F (Kn := []) (fun _ h => by cases h) nodesPure
  rw [termP_nil] at E
  exact E

theorem te : HasType FindOp Γ₀ oneAtom (.op .find (.bv 0)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := FindOp) (Δ := oneAtom) 0 rfl)).toHasType

theorem ta : HasType FindOp Γ₀ innerCtx (.bv 0) (.base ()) := .bv

/-- A case on the known `inl a` is its left branch at `a`. -/
theorem known_beta {L : Tm Empty FindOp 3} {R : Tm Empty FindOp 3}
    (tL : HasType FindOp Γ₀ leafCtx L .unit) (tR : HasType FindOp Γ₀ (innerCtx.snoc .unit) R .unit) :
    Equiv false Γ₀ innerCtx (.case (.inl (.bv 0)) L R) (Tm.instantiate L (.bv 0)) .unit :=
  (Equiv.caseBetaL ta tL tR).trans (Equiv.letBeta .bv ta tL)

/-- Both programs read the same inner known case, up to its branches. -/
theorem outer_case (F F' : tree.Fill .unit)
    (inner : Equiv false Γ₀ innerCtx
      (.case (.inl (.bv 0)) (termQ deep F.1.1 known₂) (bindQueries F.1.2.q F.1.2.body))
      (.case (.inl (.bv 0)) (termQ deep F'.1.1 known₂) (bindQueries F'.1.2.q F'.1.2.body)) .unit)
    (h4 : F.2 = F'.2) :
    Equiv false Γ₀ oneAtom (tree.term F) (tree.term F') .unit := by
  refine ((read F).trans ?_).trans (read F').symm
  change Equiv false Γ₀ oneAtom (.case (.op .find (.bv 0)) (.case (scrut known₁ ⟨.find, .var 1 () rfl⟩)
      (termQ deep F.1.1 known₂) (bindQueries F.1.2.q F.1.2.body)) (bindQueries F.2.q F.2.body))
    (.case (.op .find (.bv 0)) (.case (scrut known₁ ⟨.find, .var 1 () rfl⟩)
      (termQ deep F'.1.1 known₂) (bindQueries F'.1.2.q F'.1.2.body)) (bindQueries F'.2.q F'.2.body)) _
  rw [inner_known, h4]
  exact Equiv.case (.refl te) inner (.refl (leaf_typed F'.2))

/-- **The unreachable branch is irrelevant.** -/
theorem dead_irrelevant (j : Fin 4) (hj : (leafCtx.snoc (.base ())).get j = .base ()) :
    Equiv false Γ₀ oneAtom (tree.term (fill j hj deadSend)) (tree.term (fill j hj deadUnit))
      .unit := by
  refine outer_case _ _ ?_ rfl
  have tL := termQ_typed deep (fill j hj deadSend).1.1 known₂_typed
  exact (known_beta tL (leaf_typed deadSend)).trans (known_beta tL (leaf_typed deadUnit)).symm

/-- **The repeated payload is the outer payload.** Sending `a'` at `leaf₁`
is natively sending `a`. -/
theorem payload_reused (dead : LeafFill FindOp (innerCtx.snoc .unit) .unit) :
    Equiv false Γ₀ oneAtom (tree.term (fill 1 rfl dead)) (tree.term (fill 2 rfl dead)) .unit := by
  refine outer_case _ _ ?_ rfl
  have t1 := termQ_typed deep (fill 1 rfl dead).1.1 known₂_typed
  have t2 := termQ_typed deep (fill 2 rfl dead).1.1 known₂_typed
  have same : Tm.instantiate (termQ deep (fill 1 rfl dead).1.1 known₂) (.bv 0) =
      Tm.instantiate (termQ deep (fill 2 rfl dead).1.1 known₂) (.bv 0) := rfl
  exact (known_beta t1 (leaf_typed dead)).trans
    (same ▸ (known_beta t2 (leaf_typed dead)).symm)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example.ExampleProofs
