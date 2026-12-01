module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis

/-! # Two segments of fixed pure tests around a request

- **First segment.** Both programs' first segments are replayed into one
  common basis (`TestBasisProofs.basis_replay`) with arbitrary residuals.
  The residuals are request leaves, carried through every renaming
  (`BodyLike`, `ReqLeaf.rename`).
- **Each basis leaf** (`req_leaf_reflect`). Under the path premise, take a
  compatible model at a separated environment.
  - Compare the pending request heads, and recover the symbolic argument by
    separated key injectivity.
  - Cancel at the child's own reply, extending the path by an unpinned
    step.
  - A leaf without environment collapses natively.
- **Second segment** (`basis_path_reflect`). The child's two test trees are
  replayed into a common basis on the child context; queries are never
  hoisted through the request. Its keys mention the reply, so they avoid
  every pin carried across the reply binder, and the shared basis tree
  reflects under the extended path (`ControlSpineProofs.spine_reflect`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSegProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumTreeProofs (tail compat Distinct build separated_tail)
open TestBasisProofs (symbol_rename_comp symbol_rename_congr query_rename_comp)
open TreeRepeatProofs (liftK lookupK)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Top

omit [HasEff Φ ε] in
theorem not_usesTop_succ {n : Nat} {Γ : BoundCtx (Ty α) n} (R : Ty α) {A : Ty α} (s : Symbol Γ A) :
    ¬ symUsesTop (s.rename (BoundCtx.Renaming.succ Γ R)) := by
  induction s with
  | var i => exact Fin.succ_ne_zero i
  | unit => exact id
  | pair a b iha ihb => exact fun h => h.elim iha ihb
  | inl a ih => exact ih
  | inr b ih => exact ih

omit [HasEff Φ ε] in
theorem usesTop_up {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (X : BoundCtx.Renaming Γ Γ') (R : Ty α) {A : Ty α} (s : Symbol (Γ.snoc R) A) :
    symUsesTop s → symUsesTop (s.rename (X.up R)) := by
  induction s with
  | var i =>
    intro h
    change i = 0 at h
    subst h
    rfl
  | unit => exact id
  | pair a b iha ihb => exact fun h => h.elim (fun h => .inl (iha h)) (fun h => .inr (ihb h))
  | inl a ih => exact ih
  | inr b ih => exact ih

omit [HasEff Φ ε] in
/-- A reply-keyed query avoids every pin carried across the reply binder. -/
theorem usesTop_avoids {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) (R : Ty α)
    {q : Query Φ (Γ.snoc R)} (hq : q.UsesTop) : q ∉ (P.req R).keys := by
  intro hm
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  exact not_usesTop_succ R k.arg hq

end Top

section Map

variable {d e : Nat} {Δ : BoundCtx (Ty α) d} {Δ' : BoundCtx (Ty α) e}

/-- A test tree with its keys renamed. -/
@[expose] def mapKeys (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    TestTree Φ Δ Γ₁ → {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ' Γ
  | _, _, .leaf, _, _ => .leaf
  | _, _, .node k htrg l r, _, _ => .node (k.rename U) htrg (mapKeys U l) (mapKeys U r)

/-- Its spine leaves, renamed by `V`. -/
@[expose] noncomputable def mapF (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} →
    {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    BoundCtx.Renaming Γ₁ Γ → {C : Ty α} → T.SFill C → (mapKeys U T (Γ := Γ)).SFill C
  | _, _, .leaf, _, _, V, _, L => L.rename V
  | _, _, .node _ (A := A) (B := B) _ l r, _, _, V, _, F =>
      (mapF U l (V.up A) F.1, mapF U r (V.up B) F.2)

omit [HasEff Φ ε] in
theorem mapKeys_term (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → (W : BoundCtx.Renaming Δ Γ₁) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (W' : BoundCtx.Renaming Δ' Γ) → (V : BoundCtx.Renaming Γ₁ Γ) →
    (∀ i, W'.toFun (U.toFun i) = V.toFun (W.toFun i)) → {C : Ty α} → (F : T.SFill C) →
      (mapKeys U T).term W' ((mapKeys U T).toFill (mapF U T V F)) =
        (T.term W (T.toFill F)).rename V.toFun
  | _, _, .leaf, _, _, _, _, V, _, _, L => TestCommuteProofs.SpineLeaf.rename_term V L
  | _, Γ₁, .node k (A := A) (B := B) _ l r, W, _, Γ, W', V, hW, _, F => by
    have hs : (((k.rename U).arg.rename W').term : Tm Empty Φ _) =
        ((k.arg.rename W).term).rename V.toFun := by
      change ((k.arg.rename U).rename W').term = _
      rw [symbol_rename_comp, Symbol.rename_term, Symbol.rename_term, Tm.rename_comp]
      exact Tm.rename_congr (fun i => hW i) _
    change Tm.case (.op k.op (((k.rename U).arg.rename W').term))
        ((mapKeys U l).term _ ((mapKeys U l).toFill (mapF U l (V.up A) F.1)))
        ((mapKeys U r).term _ ((mapKeys U r).toFill (mapF U r (V.up B) F.2))) =
      Tm.case (.op k.op (((k.arg.rename W).term).rename V.toFun))
        ((l.term (W.comp (BoundCtx.Renaming.succ Γ₁ A)) (l.toFill F.1)).rename (V.up A).toFun)
        ((r.term (W.comp (BoundCtx.Renaming.succ Γ₁ B)) (r.toFill F.2)).rename (V.up B).toFun)
    rw [hs, mapKeys_term U l (W.comp (BoundCtx.Renaming.succ Γ₁ A))
        (W'.comp (BoundCtx.Renaming.succ Γ A)) (V.up A) (fun i => congrArg Fin.succ (hW i)) F.1,
      mapKeys_term U r (W.comp (BoundCtx.Renaming.succ Γ₁ B))
        (W'.comp (BoundCtx.Renaming.succ Γ B)) (V.up B) (fun i => congrArg Fin.succ (hW i)) F.2]

omit [HasEff Φ ε] in
theorem mapKeys_keys (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (mapKeys U T (Γ := Γ)).keys = T.keys.map (Query.rename U)
  | _, _, .leaf, _, _ => rfl
  | _, _, .node _ _ l r, _, _ => by
    change _ :: ((mapKeys U l).keys ++ (mapKeys U r).keys) = _ :: (l.keys ++ r.keys).map _
    rw [mapKeys_keys U l, mapKeys_keys U r, List.map_append]

theorem mapKeys_pure (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → T.TestsPure pe →
      (mapKeys U T (Γ := Γ)).TestsPure pe
  | _, _, .leaf, _, _, _ => trivial
  | _, _, .node _ _ l r, _, _, h => ⟨h.1, mapKeys_pure U l h.2.1, mapKeys_pure U r h.2.2⟩

theorem mapF_ok (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → (V : BoundCtx.Renaming Γ₁ Γ) →
    {C : Ty α} → (F : T.SFill C) → T.SpineOK pe F → (mapKeys U T).SpineOK pe (mapF U T V F)
  | _, _, .leaf, _, _, V, _, _, h => TestCommuteProofs.SpineLeaf.ok_rename V h
  | _, _, .node _ _ l r, _, _, _, _, F, h => ⟨mapF_ok U l _ F.1 h.1, mapF_ok U r _ F.2 h.2⟩

end Map

section Req

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m} {C : Ty α}

/-- A request leaf over a renamed context. -/
@[expose] noncomputable def reqRename (X : BoundCtx.Renaming Γ Γ') (L : ReqLeaf Φ Γ C) :
    ReqLeaf Φ Γ' C :=
  ⟨L.g, L.a.rename X, mapKeys (X.up _) L.next, mapF (X.up _) L.next (X.up _) L.fill⟩

omit [HasEff Φ ε] in
theorem reqRename_term (X : BoundCtx.Renaming Γ Γ') (L : ReqLeaf Φ Γ C) :
    (reqRename X L).term = L.term.rename X.toFun := by
  let R := instrTrg (τ := Ty α) L.g
  change Tm.let₁ (.op L.g ((L.a.rename X).term))
      ((mapKeys (X.up R) L.next).term (.id _)
        ((mapKeys (X.up R) L.next).toFill (mapF (X.up R) L.next (X.up R) L.fill))) =
    Tm.let₁ (.op L.g (L.a.term.rename X.toFun))
      ((L.next.term (.id _) (L.next.toFill L.fill)).rename (X.up R).toFun)
  rw [Symbol.rename_term, mapKeys_term (X.up R) L.next (.id _) (.id _) (X.up R) (fun _ => rfl)]

theorem reqRename_ok (X : BoundCtx.Renaming Γ Γ') {L : ReqLeaf Φ Γ C} (h : L.OK pe) :
    (reqRename X L).OK pe := by
  refine ⟨h.1, mapKeys_pure _ L.next h.2.1, fun k hk => ?_, mapF_ok _ L.next _ L.fill h.2.2.2⟩
  change k ∈ (mapKeys (X.up _) L.next).keys at hk
  rw [mapKeys_keys] at hk
  obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
  exact usesTop_up X _ k₀.arg (h.2.2.1 k₀ hk₀)

end Req

section Like

open ControlNormalProofs (treeRename fillRename rnd rndF nodeStep fillStep)
open TreePruneProofs (asInj)
open TestBasisProofs (toCtl toCtlF expand expandF)

/-- Every leaf runs some `OK` request leaf. -/
@[expose] def ReqLike (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → Prop
  | _, Γ, .leaf, C, F => ∃ L : ReqLeaf Φ Γ C, L.OK pe ∧ bindQueries F.q F.body = L.term
  | _, _, .node _ _ _ l r, _, F => ReqLike pe l F.1 ∧ ReqLike pe r F.2
  | _, _, .req _ _ t, _, F => ReqLike pe t F
  | _, _, .pair _ _ _ t, _, F => ReqLike pe t F
  | _, _, .sum _ _ _ l r, _, F => ReqLike pe l F.1 ∧ ReqLike pe r F.2

theorem reqLike_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} → (F : T.Fill C) →
      ReqLike pe T F → ReqLike pe (treeRename T W) (fillRename T W F)
  | _, _, _, _, .leaf, W, _, F, h => by
    obtain ⟨L, hL, he⟩ := h
    refine ⟨reqRename W L, reqRename_ok W hL, ?_⟩
    change bindQueries (fun i => (F.q i).rename W)
      (F.body.rename (TreePruneProofs.upR W F.q).toFun) = _
    rw [← TreePruneProofs.bind_rename, he, reqRename_term]
  | _, _, _, _, .node _ _ _ l r, _, _, F, h =>
    ⟨reqLike_rename l _ F.1 h.1, reqLike_rename r _ F.2 h.2⟩
  | _, _, _, _, .req _ _ t, _, _, F, h => reqLike_rename t _ F h
  | _, _, _, _, .pair _ _ _ t, _, _, F, h => reqLike_rename t _ F h
  | _, _, _, _, .sum _ _ _ l r, _, _, F, h =>
    ⟨reqLike_rename l _ F.1 h.1, reqLike_rename r _ F.2 h.2⟩

theorem reqLike_rnd : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → {C : Ty α} → (F : T.Fill C) →
      ReqLike pe T F → ReqLike pe (rnd T Kn) (rndF T Kn F)
  | _, _, .leaf, _, _, _, h => h
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn, _, F, h => by
    have il := reqLike_rnd l
      (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1 h.1
    have ir := reqLike_rnd r
      (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2 h.2
    change ReqLike pe (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _)
      (fillStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _ _ _)
    generalize asInj A B (lookupK Kn ⟨f, arg⟩) = o
    rcases o with _ | ⟨_ | _, j, hj⟩
    · exact ⟨il, ir⟩
    · exact reqLike_rename _ _ _ ir
    · exact reqLike_rename _ _ _ il
  | _, _, .req g _ t, Kn, _, F, h => reqLike_rnd t (liftK (instrTrg (τ := Ty α) g) Kn) F h
  | _, _, .pair _ _ (A := A) (B := B) _ t, Kn, _, F, h => reqLike_rnd t (liftK B (liftK A Kn)) F h
  | _, _, .sum _ _ (A := A) (B := B) _ l r, Kn, _, F, h =>
    ⟨reqLike_rnd l (liftK A Kn) F.1 h.1, reqLike_rnd r (liftK B Kn) F.2 h.2⟩

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

theorem reqLike_toCtl : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
    (V : BoundCtx.Renaming Γ₁ Γ) → {C : Ty α} → (F : T.RFill C) → T.ReqOK pe F →
      ReqLike pe (toCtl T W) (toCtlF T W V (T.toFillR F))
  | _, _, .leaf, _, _, _, V, _, L, hL => ⟨reqRename V L, reqRename_ok V hL, (reqRename_term V L).symm⟩
  | _, _, .node _ _ l r, _, _, _, _, _, F, hF =>
    ⟨reqLike_toCtl l _ _ F.1 hF.1, reqLike_toCtl r _ _ F.2 hF.2⟩

theorem reqLike_expand (T : TestTree Φ Δ Δ) {C : Ty α} (F : T.RFill C) (hF : T.ReqOK pe F) :
    (ks : List (TKey Φ Δ)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (W : BoundCtx.Renaming Δ Γ) → ReqLike pe (expand T ks W) (expandF T (T.toFillR F) ks W)
  | [], _, _, W => reqLike_toCtl T W W F hF
  | _ :: ks, _, _, _ => ⟨reqLike_expand T F hF ks _, reqLike_expand T F hF ks _⟩

theorem reqLike_cast {n : Nat} {Γ : BoundCtx (Ty α) n} {T₁ T₂ : ControlTree Φ Γ}
    (h : T₁ = T₂) {C : Ty α} {F : T₁.Fill C} (hF : ReqLike pe T₁ F) : ReqLike pe T₂ (h ▸ F) := by
  subst h
  exact hF

end Like

section Fill

/-- One request leaf for every leaf of a control tree. -/
@[expose] def ReqFill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → ControlTree Φ Γ → Ty α → Type
  | _, Γ, .leaf, C => ReqLeaf Φ Γ C
  | _, _, .node _ _ _ l r, C => ReqFill l C × ReqFill r C
  | _, _, .req _ _ t, C => ReqFill t C
  | _, _, .pair _ _ _ t, C => ReqFill t C
  | _, _, .sum _ _ _ l r, C => ReqFill l C × ReqFill r C

@[expose] def reqTerm : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    ReqFill T C → Tm Empty Φ n
  | _, _, .leaf, _, L => L.term
  | _, _, .node f arg _ l r, _, F => .case (.op f arg.term) (reqTerm l F.1) (reqTerm r F.2)
  | _, _, .req g a t, _, F => .let₁ (.op g a.term) (reqTerm t F)
  | _, _, .pair g a _ t, _, F => .let₂ (.op g a.term) (reqTerm t F)
  | _, _, .sum g a _ l r, _, F => .case (.op g a.term) (reqTerm l F.1) (reqTerm r F.2)

@[expose] def reqDerivation : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → (F : ReqFill T C) → Derivation Φ Γ₀ Γ (reqTerm T F) C
  | _, _, .leaf, _, L => L.derivation
  | _, _, .node _ arg htrg l r, _, F =>
      .case (opDerivation htrg arg.derivation) (reqDerivation l F.1) (reqDerivation r F.2)
  | _, _, .req g a t, _, F => .let₁ (.op (f := g) a.derivation) (reqDerivation t F)
  | _, _, .pair _ a htrg t, _, F => .let₂ (opDerivation htrg a.derivation) (reqDerivation t F)
  | _, _, .sum _ a htrg l r, _, F =>
      .case (opDerivation htrg a.derivation) (reqDerivation l F.1) (reqDerivation r F.2)

@[expose] def ReqFillOK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → ReqFill T C → Prop
  | _, _, .leaf, _, L => L.OK pe
  | _, _, .node _ _ _ l r, _, F => ReqFillOK pe l F.1 ∧ ReqFillOK pe r F.2
  | _, _, .req _ _ t, _, F => ReqFillOK pe t F
  | _, _, .pair _ _ _ t, _, F => ReqFillOK pe t F
  | _, _, .sum _ _ _ l r, _, F => ReqFillOK pe l F.1 ∧ ReqFillOK pe r F.2

@[expose] noncomputable def ofReqLike : {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (T : ControlTree Φ Γ) → {C : Ty α} → (F : T.Fill C) → ReqLike pe T F → ReqFill T C
  | _, _, .leaf, _, _, h => h.choose
  | _, _, .node _ _ _ l r, _, F, h => (ofReqLike l F.1 h.1, ofReqLike r F.2 h.2)
  | _, _, .req _ _ t, _, F, h => ofReqLike t F h
  | _, _, .pair _ _ _ t, _, F, h => ofReqLike t F h
  | _, _, .sum _ _ _ l r, _, F, h => (ofReqLike l F.1 h.1, ofReqLike r F.2 h.2)

theorem ofReqLike_term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → (F : T.Fill C) → (h : ReqLike pe T F) → reqTerm T (ofReqLike T F h) = T.term F
  | _, _, .leaf, _, _, h => h.choose_spec.2.symm
  | _, _, .node f arg _ l r, _, F, h => by
    change Tm.case _ (reqTerm l (ofReqLike l F.1 h.1)) (reqTerm r (ofReqLike r F.2 h.2)) = _
    rw [ofReqLike_term l F.1 h.1, ofReqLike_term r F.2 h.2]
    rfl
  | _, _, .req g a t, _, F, h => by
    change Tm.let₁ _ (reqTerm t (ofReqLike t F h)) = _
    rw [ofReqLike_term t F h]
    rfl
  | _, _, .pair g a _ t, _, F, h => by
    change Tm.let₂ _ (reqTerm t (ofReqLike t F h)) = _
    rw [ofReqLike_term t F h]
    rfl
  | _, _, .sum g a _ l r, _, F, h => by
    change Tm.case _ (reqTerm l (ofReqLike l F.1 h.1)) (reqTerm r (ofReqLike r F.2 h.2)) = _
    rw [ofReqLike_term l F.1 h.1, ofReqLike_term r F.2 h.2]
    rfl

theorem ofReqLike_ok : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → (F : T.Fill C) → (h : ReqLike pe T F) → ReqFillOK pe T (ofReqLike T F h)
  | _, _, .leaf, _, _, h => h.choose_spec.1
  | _, _, .node _ _ _ l r, _, F, h => ⟨ofReqLike_ok l F.1 h.1, ofReqLike_ok r F.2 h.2⟩
  | _, _, .req _ _ t, _, F, h => ofReqLike_ok t F h
  | _, _, .pair _ _ _ t, _, F, h => ofReqLike_ok t F h
  | _, _, .sum _ _ _ l r, _, F, h => ⟨ofReqLike_ok l F.1 h.1, ofReqLike_ok r F.2 h.2⟩

end Fill

section Reflect

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

omit [HasEff Φ ε] in
theorem symbol_rename_id {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (s : Symbol Γ A) :
    s.rename (BoundCtx.Renaming.id Γ) = s := by
  induction s with
  | var => rfl
  | unit => rfl
  | pair a b iha ihb => simp only [Symbol.rename, iha, ihb]
  | inl a ih => simp only [Symbol.rename, ih]
  | inr a ih => simp only [Symbol.rename, ih]

omit [HasEff Φ ε] in
theorem query_rename_id {n : Nat} {Γ : BoundCtx (Ty α) n} (q : Query Φ Γ) :
    q.rename (BoundCtx.Renaming.id Γ) = q := by
  obtain ⟨f, a⟩ := q
  change (⟨f, a.rename (BoundCtx.Renaming.id Γ)⟩ : Query Φ Γ) = ⟨f, a⟩
  rw [symbol_rename_id]

/-- **Path-compatible common-basis reflection.** Below any path, two test trees
over the current context whose keys avoid the path keys, with spine residuals,
reflect from equal runs in every compatible admissible model. -/
theorem basis_path_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : TreePath Φ Γ) (hd : Distinct P) (T T' : TestTree Φ Γ Γ) {C : Ty α} (F : T.SFill C)
    (F' : T'.SFill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.SpineOK pe F)
    (hF' : T'.SpineOK pe F') (hA : ∀ k ∈ T.keys, k ∉ P.keys) (hA' : ∀ k ∈ T'.keys, k ∉ P.keys)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (T.derivation (.id Γ) (T.toFill F)) ρ =
          mrun (choiceModel pe ch) (T'.derivation (.id Γ) (T'.toFill F')) ρ) :
    AbortEquiv pe Γ₀ Γ (T.term (.id Γ) (T.toFill F)) (T'.term (.id Γ) (T'.toFill F')) C := by
  let B := TestBasisProofs.unionBasis T T'
  have hnd := TestBasisProofs.unionBasis_nodup T T'
  have hpure := TestBasisProofs.unionBasis_pure T T' hP hP'
  obtain ⟨hcov, hcov'⟩ := TestBasisProofs.unionBasis_cover T T'
  obtain ⟨G, hG, E⟩ := TestBasisProofs.basis_replay_spine T B hnd hpure hP hcov F hF
  obtain ⟨G', hG', E'⟩ := TestBasisProofs.basis_replay_spine T' B hnd hpure hP' hcov' F' hF'
  have fresh : ∀ k ∈ B, k.key ∉ P.keys := fun k hk => by
    rcases TestBasisProofs.unionBasis_mem.mp hk with h | h
    · exact hA _ (by rw [TestBasisProofs.keys_tkeys]; exact List.mem_map_of_mem h)
    · exact hA' _ (by rw [TestBasisProofs.keys_tkeys]; exact List.mem_map_of_mem h)
  have hk : (basisTree B (BoundCtx.Renaming.id Γ)).KeysOK pe P :=
    TestBasisProofs.keysOK_basis B _ (fun _ _ h => h) P.keys P
      (by rw [List.map_congr_left (fun q _ => query_rename_id q)]; simp) hnd fresh hpure
  have R := ReplyQueryProofs.choiceRuns_of_abortEquiv (T.derivation (.id Γ) (T.toFill F))
    ((basisTree B (BoundCtx.Renaming.id Γ)).spineDerivation G) (.equiv E)
  have R' := ReplyQueryProofs.choiceRuns_of_abortEquiv (T'.derivation (.id Γ) (T'.toFill F'))
    ((basisTree B (BoundCtx.Renaming.id Γ)).spineDerivation G') (.equiv E')
  have core := ControlSpineProofs.spine_reflect hps P _ G G' hd hk hG hG'
    (fun ch htot ρ sep hc => (R ch htot ρ sep).symm.trans ((h ch htot ρ sep hc).trans (R' ch htot ρ sep)))
  have N : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

/-- **A request between two segments, under the path premise.** -/
theorem req_leaf_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : TreePath Φ Γ) (hd : Distinct P) {C : Ty α} (L L' : ReqLeaf Φ Γ C) (hL : L.OK pe)
    (hL' : L'.OK pe)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) L.derivation ρ = mrun (choiceModel pe ch) L'.derivation ρ) :
    AbortEquiv pe Γ₀ Γ L.term L'.term C := by
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
  · obtain ⟨g, a, next, fill⟩ := L
    obtain ⟨g', a', next', fill'⟩ := L'
    have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
      fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
    obtain ⟨ch', htot', hc, -⟩ := build P hd _ htot0 ρ sep
    have run := h ch' htot' ρ sep hc
    change mrun _ (.let₁ (.op (f := g) a.derivation) (next.derivation _ _)) ρ =
      mrun _ (.let₁ (.op (f := g') a'.derivation) (next'.derivation _ _)) ρ at run
    rw [ReplyQueryProofs.mrun_request hL.1, ReplyQueryProofs.mrun_request hL'.1] at run
    -- Compare the pending heads and recover the symbolic argument.
    have mine := (MixedProofs.request_log_one (f := g)
      (x := (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ)
      (k := fun y => mrun (choiceModel pe ch') (next.derivation (.id _) (next.toFill fill)) (ρ.snoc y))
      (r := .error ⟨g, (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ⟩)).mpr rfl
    rw [run, MixedProofs.request_log_one] at mine
    obtain ⟨hg, hx⟩ := CCall.mk.inj (Except.error.inj mine)
    subst hg
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
    subst ha
    -- Cancel at the child's own reply, extending the path by an unpinned step.
    have child := basis_path_reflect hps (P.req _)
      (show Distinct (P.req (instrTrg (τ := Ty α) g)) from hd) next next' fill fill' hL.2.1 hL'.2.1
      hL.2.2.2 hL'.2.2.2 (fun k hk => usesTop_avoids P _ (hL.2.2.1 k hk))
      (fun k hk => usesTop_avoids P _ (hL'.2.2.1 k hk)) (by
        intro ch htot ρ' sep' hc'
        have run' := h ch htot (tail ρ') (separated_tail sep') hc'
        change mrun _ (.let₁ (.op (f := g) a.derivation) (next.derivation _ _)) (tail ρ') =
          mrun _ (.let₁ (.op (f := g) a.derivation) (next'.derivation _ _)) (tail ρ') at run'
        rw [ReplyQueryProofs.mrun_request hL.1, ReplyQueryProofs.mrun_request hL.1] at run'
        rw [env_snoc_eta ρ']
        exact ReplyQueryProofs.pending_cancel run' (ρ' 0))
    exact ReplyQueryProofs.request_congr a child
  · exact DeadReplyProofs.dead_collapse hdead L.derivation L'.derivation

/-- **Control-tree reflection with request leaves.** -/
theorem req_reflect (hps : PureSum (α := α) (Φ := Φ) pe) : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F F' : ReqFill T C) → Distinct P → T.KeysOK pe P → ReqFillOK pe T F → ReqFillOK pe T F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (reqDerivation T F) ρ =
          mrun (choiceModel pe ch) (reqDerivation T F') ρ) →
    AbortEquiv pe Γ₀ Γ (reqTerm T F) (reqTerm T F') C
  | _, _, P, .leaf, _, F, F', hd, _, hF, hF', h => req_leaf_reflect hps P hd F F' hF hF' h
  | _, _, P, .node f arg htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    obtain ⟨hFl, hFr⟩ := hF
    obtain ⟨hFl', hFr'⟩ := hF'
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := req_reflect hps (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (reqDerivation l F.1)
        (reqDerivation r F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (reqDerivation l F'.1)
          (reqDerivation r F'.2) (tail ρ) pinned)))
    have right := req_reflect hps (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hFr hFr' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (reqDerivation l F.1)
        (reqDerivation r F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (reqDerivation l F'.1)
          (reqDerivation r F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right
  | _, _, P, .req g a t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := req_reflect hps (P.req _) t F F' hd hkt hF hF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (reqDerivation t F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (reqDerivation t F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child
  | _, _, P, .pair g a htrg t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := req_reflect hps ((P.req _).req _) t F F' hd hkt hF hF' (fun ch htot ρ sep hc =>
      ControlTreeProofs.pair_child hg a htrg _ _ ρ
        (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact ControlTreeProofs.pair_congr a htrg child
  | _, _, P, .sum g a htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkl, hkr⟩ := hk
    have left := req_reflect hps (P.req _) l F.1 F'.1 hd hkl hF.1 hF'.1
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_left hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    have right := req_reflect hps (P.req _) r F.2 F'.2 hd hkr hF.2 hF'.2
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_right hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    exact ControlTreeProofs.sum_congr a htrg left right

end Reflect

section Main

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- The first segment replayed into the common basis, with request leaves. -/
theorem first_replay (T : TestTree Φ Δ Δ) (B : List (TKey Φ Δ)) (hnd : (B.map TKey.key).Nodup)
    (hpure : ∀ k ∈ B, IsPure pe k.key.op) (hT : T.TestsPure pe)
    (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key) {C : Ty α} (F : T.RFill C) (hF : T.ReqOK pe F) :
    ∃ G : ReqFill (basisTree B (BoundCtx.Renaming.id Δ)) C,
      ReqFillOK pe (basisTree B (BoundCtx.Renaming.id Δ)) G ∧
      Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillR F))
        (reqTerm (basisTree B (BoundCtx.Renaming.id Δ)) G) C := by
  have hs := reqLike_cast (TestBasisProofs.basis_shape T B hnd hcov)
    (reqLike_rnd _ [] _ (reqLike_expand T F hF B (BoundCtx.Renaming.id Δ)))
  refine ⟨ofReqLike _ _ hs, ofReqLike_ok _ _ hs, ?_⟩
  rw [ofReqLike_term]
  exact TestBasisProofs.basis_replay T B hnd hpure hT hcov (T.toFillR F)

/-- **Completeness for two test segments around a request.** -/
theorem twoseg_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ) {C : Ty α}
    (F : T.RFill C) (F' : T'.RFill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.ReqOK pe F) (hF' : T'.ReqOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillR F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillR F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillR F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillR F')) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  let B := TestBasisProofs.unionBasis T T'
  have hnd := TestBasisProofs.unionBasis_nodup T T'
  have hpure := TestBasisProofs.unionBasis_pure T T' hP hP'
  obtain ⟨hcov, hcov'⟩ := TestBasisProofs.unionBasis_cover T T'
  obtain ⟨G, hG, E⟩ := first_replay T B hnd hpure hP hcov F hF
  obtain ⟨G', hG', E'⟩ := first_replay T' B hnd hpure hP' hcov' F' hF'
  have valid : ValidAt pe (reqDerivation (basisTree B (BoundCtx.Renaming.id Δ)) G)
      (reqDerivation (basisTree B (BoundCtx.Renaming.id Δ)) G') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans
        (validAt_of_abortEquiv _ (T.derivation _ (T.toFillR F)) (.equiv E.symm)) h)
      (validAt_of_abortEquiv _ _ (.equiv E'))
  have core := req_reflect hps .root _ G G' trivial (TestBasisProofs.keysOK_basis B _
    (fun _ _ h => h) [] .root rfl hnd (fun _ _ h => by cases h) hpure) hG hG'
    (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) valid ρ)
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

end Main

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSegProofs
