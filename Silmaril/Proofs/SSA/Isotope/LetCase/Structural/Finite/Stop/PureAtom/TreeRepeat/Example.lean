module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat

/-! # Proofs for repeating both ancestor lookups in a leaf -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open AdaptiveAlias.Example
open SumTree.Example
open TreeRepeatProofs

theorem mixed_find : ∀ i, (mixed i).op = FindOp.find :=
  Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))

theorem leafOK (j : Fin 6) (hj : (answerCtx leafCtx mixed).get j = ansTy) :
    tree.LeafOK false (mixedAt j hj) :=
  ⟨⟨⟨fun i => show IsPure false (mixed i).op ∧ ¬ ProdTy (instrTrg (τ := Ty Unit) (mixed i).op) by
        rw [mixed_find i]; exact ⟨rfl, fun h => h⟩,
      ⟨trivial, ⟨fun _ => trivial, trivial⟩, trivial⟩⟩, ⟨fun i => i.elim0, trivial⟩⟩,
    ⟨fun i => i.elim0, trivial⟩⟩

/-- `find(x)` at `leaf₁` is the weakened outer key. -/
theorem outer_repeat : mixed 0 ∈
    ((TreePath.root.left FindOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg).left
      FindOp.find (.var 0 () rfl : Symbol innerCtx (.base ())) find_trg).keys :=
  List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨_, List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)), rfl⟩))

/-- `tree_iff` does not apply: the leaf list repeats an ancestor key. -/
theorem not_fillOK (j : Fin 6) (hj : (answerCtx leafCtx mixed).get j = ansTy) :
    ¬ tree.FillOK false .root (mixedAt j hj) := fun h =>
  (h.1.1.1 (0 : Fin 3)).1 outer_repeat

theorem nodesPure : tree.NodesPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩

/-- The known keys at `leaf₁`: `find(x)` is `inl a` and `find(a)` is `inl b`. -/
abbrev known : List (Query FindOp leafCtx × Tm Empty FindOp 3) :=
  liftK (.base ()) (liftK (.base ()) [] ++
    [(branchKey FindOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) (.base ()), .inl (.bv 0))]) ++
    [(branchKey FindOp.find (.var 0 () rfl : Symbol innerCtx (.base ())) (.base ()), .inl (.bv 0))]

theorem known_outer : knownSubst known mixed 2 = .inl (.bv 1) := by
  change (lookupK known (mixed 0)).getD _ = _
  rw [show lookupK known (mixed 0) = some (.inl (.bv 1)) from lookupK_cons_eq rfl]
  rfl

theorem known_inner : knownSubst known mixed 0 = .inl (.bv 0) := by
  change (lookupK known (mixed 2)).getD _ = _
  have ne : (mixed 0) ≠ mixed 2 := fun h => by
    have terms := congrArg (fun q : Query FindOp leafCtx => (q.arg.term : Tm Empty FindOp 3)) h
    exact absurd (Tm.bv.inj terms) (by decide)
  rw [show lookupK known (mixed 2) = some (.inl (.bv 0)) from
    (lookupK_cons_ne ne).trans (lookupK_cons_eq rfl)]
  rfl

/-- The leaf with answer slot `j` read as the injection `.inl (.bv i)`. -/
theorem leaf_beta (j : Fin 6) (i : Fin 3) (hi : leafCtx.get i = .base ())
    (hσ : knownSubst known mixed j = .inl (.bv i)) :
    Equiv false Γ₀ leafCtx ((sendAnswer j).bsubst (knownSubst known mixed)) (.op .send (.bv i))
      .unit := by
  change Equiv false Γ₀ leafCtx (.case (knownSubst known mixed j) (.op .send (.bv 0)) .unit) _ _
  rw [hσ]
  have tslot : HasType FindOp Γ₀ leafCtx (.bv i) (.base ()) := by rw [← hi]; exact .bv
  have tsend : HasType FindOp Γ₀ (leafCtx.snoc (.base ())) (.op .send (.bv 0)) .unit :=
    (SumTree.Example.sendDerivation (Δ := leafCtx.snoc (.base ())) 0 rfl).toHasType
  exact (Equiv.caseBetaL (pureEff := false) tslot tsend
    (.unit : HasType FindOp Γ₀ (leafCtx.snoc .unit) .unit .unit)).trans
    (Equiv.letBeta .bv tslot tsend)

/-- Native equality with a fill of the same tree whose leaf is `leaf`. -/
theorem reuse (j : Fin 6) (hj : (answerCtx leafCtx mixed).get j = ansTy) (k : Fin 3)
    (hk : leafCtx.get k = .base ())
    (leaf : Equiv false Γ₀ leafCtx ((sendAnswer j).bsubst (knownSubst known mixed))
      (.op .send (.bv k)) .unit) :
    Equiv false Γ₀ oneAtom (tree.term (mixedAt j hj)) (tree.term (sendAt k hk)) .unit := by
  have E := (term_termR tree (mixedAt j hj) (leafOK j hj)).trans
    (termR_termN tree (mixedAt j hj) (fun _ h => by cases h) nodesPure)
  have te : HasType FindOp Γ₀ oneAtom (.op .find (.bv 0)) ansTy :=
    (opDerivation find_trg (varDerivation (Φ := FindOp) (Δ := oneAtom) 0 rfl)).toHasType
  have te' : HasType FindOp Γ₀ innerCtx (.op .find (.bv 0)) ansTy :=
    (opDerivation find_trg (varDerivation (Φ := FindOp) (Δ := innerCtx) 0 rfl)).toHasType
  exact E.trans (Equiv.case (.refl te) (Equiv.case (.refl te') leaf (.refl .unit)) (.refl .unit))

/-- The repeated outer lookup reuses the outer payload `a`. -/
theorem outer_reused :
    Equiv false Γ₀ oneAtom (tree.term repeatOuter) (tree.term (sendAt 1 rfl)) .unit :=
  reuse 2 rfl 1 rfl (leaf_beta 2 1 rfl known_outer)

/-- The repeated inner lookup reuses the inner payload `b`. -/
theorem inner_reused :
    Equiv false Γ₀ oneAtom (tree.term repeatInner) (tree.term (sendAt 0 rfl)) .unit :=
  reuse 0 rfl 0 rfl (leaf_beta 0 0 rfl known_inner)

/-- The two reused answers stay separated. -/
theorem inner_ne_outer :
    ¬ ValidAt false (tree.derivation repeatInner) (tree.derivation repeatOuter) := fun h =>
  SumTree.Example.inner_ne_outer (Bool.BoolProofs.validAt_trans
    (Bool.BoolProofs.validAt_trans
      (validAt_of_abortEquiv _ (tree.derivation repeatInner) (.equiv inner_reused.symm)) h)
    (validAt_of_abortEquiv _ _ (.equiv outer_reused)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example.ExampleProofs
