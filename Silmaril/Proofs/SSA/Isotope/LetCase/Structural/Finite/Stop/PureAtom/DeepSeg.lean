module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg

/-! # Test segments around requests, to any finite depth

The proof is generic over a residual kit `K`, under two properties:
- **`Lawful K`**: renaming commutes with the term and preserves `ok`.
- **`Reflects K`**: below any path, two `ok` residuals with equal runs in
  every compatible admissible model, at every separated environment, are
  natively equal.

Two facts make these properties lift.
- **Common-basis replay preserves residuals.** A segment's leaves are
  carried through basis insertion, contraction and pruning, as residuals of
  the same kit (`GLike`). So two test segments with residuals of a
  reflecting kit reflect below any path whose keys they avoid
  (`basis_path_reflect`).
- **Request steps reflect** (`reflects_req`). At a reachable leaf, compare
  the two pending request heads in one compatible model and recover the
  symbolic argument. Cancel in that same choice across the reply. Then
  compare the next segments at the child context. A leaf without
  environment collapses natively.

By induction on the depth, `segKit pe k` is lawful and reflecting.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSegProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumTreeProofs (tail compat Distinct build separated_tail)
open TestBasisProofs (symbol_rename_comp toCtl toCtlF expand expandF)
open TreeRepeatProofs (liftK lookupK)
open ControlNormalProofs (treeRename fillRename rnd rndF nodeStep fillStep)
open TreePruneProofs (asInj)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Lawful

variable {C : Ty α}

/-- Renaming commutes with the term and preserves `ok`. -/
@[expose] def Lawful (K : LeafKit Φ C) : Prop :=
  (∀ {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
    (x : K.Leaf Γ), K.term (K.rename W x) = (K.term x).rename W.toFun) ∧
  (∀ {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
    (x : K.Leaf Γ), K.ok x → K.ok (K.rename W x))

variable {d e : Nat} {Δ : BoundCtx (Ty α) d} {Δ' : BoundCtx (Ty α) e}

omit [HasEff Φ ε] in
theorem mapLF_term (K : LeafKit Φ C) (hK : Lawful K) (U : BoundCtx.Renaming Δ Δ') :
    {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    (W : BoundCtx.Renaming Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (W' : BoundCtx.Renaming Δ' Γ) → (V : BoundCtx.Renaming Γ₁ Γ) →
    (∀ i, W'.toFun (U.toFun i) = V.toFun (W.toFun i)) → (F : T.LFill K) →
      (T.mapKeys U).term W' ((T.mapKeys U).toFillL K (T.mapLF K U V F)) =
        (T.term W (T.toFillL K F)).rename V.toFun
  | _, _, .leaf, _, _, _, _, V, _, x => hK.1 V x
  | _, Γ₁, .node k (A := A) (B := B) _ l r, W, _, Γ, W', V, hW, F => by
    have hs : (((k.rename U).arg.rename W').term : Tm Empty Φ _) =
        ((k.arg.rename W).term).rename V.toFun := by
      change ((k.arg.rename U).rename W').term = _
      rw [symbol_rename_comp, Symbol.rename_term, Symbol.rename_term, Tm.rename_comp]
      exact Tm.rename_congr (fun i => hW i) _
    change Tm.case (.op k.op (((k.rename U).arg.rename W').term))
        ((l.mapKeys U).term _ ((l.mapKeys U).toFillL K (l.mapLF K U (V.up A) F.1)))
        ((r.mapKeys U).term _ ((r.mapKeys U).toFillL K (r.mapLF K U (V.up B) F.2))) =
      Tm.case (.op k.op (((k.arg.rename W).term).rename V.toFun))
        ((l.term (W.comp (BoundCtx.Renaming.succ Γ₁ A)) (l.toFillL K F.1)).rename (V.up A).toFun)
        ((r.term (W.comp (BoundCtx.Renaming.succ Γ₁ B)) (r.toFillL K F.2)).rename (V.up B).toFun)
    rw [hs, mapLF_term K hK U l (W.comp (BoundCtx.Renaming.succ Γ₁ A))
        (W'.comp (BoundCtx.Renaming.succ Γ A)) (V.up A) (fun i => congrArg Fin.succ (hW i)) F.1,
      mapLF_term K hK U r (W.comp (BoundCtx.Renaming.succ Γ₁ B))
        (W'.comp (BoundCtx.Renaming.succ Γ B)) (V.up B) (fun i => congrArg Fin.succ (hW i)) F.2]

omit [HasEff Φ ε] in
theorem mapKeys_keys (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (T.mapKeys U (Γ := Γ)).keys = T.keys.map (Query.rename U)
  | _, _, .leaf, _, _ => rfl
  | _, _, .node _ _ l r, _, _ => by
    change _ :: ((l.mapKeys U).keys ++ (r.mapKeys U).keys) = _ :: (l.keys ++ r.keys).map _
    rw [mapKeys_keys U l, mapKeys_keys U r, List.map_append]

theorem mapKeys_pure (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → T.TestsPure pe →
      (T.mapKeys U (Γ := Γ)).TestsPure pe
  | _, _, .leaf, _, _, _ => trivial
  | _, _, .node _ _ l r, _, _, h => ⟨h.1, mapKeys_pure U l h.2.1, mapKeys_pure U r h.2.2⟩

omit [HasEff Φ ε] in
theorem mapLF_ok (K : LeafKit Φ C) (hK : Lawful K) (U : BoundCtx.Renaming Δ Δ') :
    {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (V : BoundCtx.Renaming Γ₁ Γ) → (F : T.LFill K) → T.LOK K F →
      (T.mapKeys U).LOK K (T.mapLF K U V F)
  | _, _, .leaf, _, _, V, x, h => hK.2 V x h
  | _, _, .node _ _ l r, _, _, _, F, h => ⟨mapLF_ok K hK U l _ F.1 h.1, mapLF_ok K hK U r _ F.2 h.2⟩

theorem lawful_spine : Lawful (spineKit (Φ := Φ) (C := C) pe) :=
  ⟨fun W x => TestCommuteProofs.SpineLeaf.rename_term W x,
    fun W _ h => TestCommuteProofs.SpineLeaf.ok_rename W h⟩

theorem lawful_req {K : LeafKit Φ C} (hK : Lawful K) : Lawful (reqKit pe K) := by
  refine ⟨fun {n m Γ Γ'} X L => ?_, fun {n m Γ Γ'} X L h => ?_⟩
  · let R := instrTrg (τ := Ty α) L.g
    change Tm.let₁ (.op L.g ((L.a.rename X).term))
        ((L.next.mapKeys (X.up R)).term (.id _)
          ((L.next.mapKeys (X.up R)).toFillL K (L.next.mapLF K (X.up R) (X.up R) L.fill))) =
      Tm.let₁ (.op L.g (L.a.term.rename X.toFun))
        ((L.next.term (.id _) (L.next.toFillL K L.fill)).rename (X.up R).toFun)
    rw [Symbol.rename_term, mapLF_term K hK (X.up R) L.next (.id _) (.id _) (X.up R) (fun _ => rfl)]
  · refine ⟨h.1, mapKeys_pure _ L.next h.2.1, fun k hk => ?_, mapLF_ok K hK _ L.next _ L.fill h.2.2.2⟩
    change k ∈ (L.next.mapKeys (X.up _)).keys at hk
    rw [mapKeys_keys] at hk
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
    exact TwoSegProofs.usesTop_up X _ k₀.arg (h.2.2.1 k₀ hk₀)

theorem lawful_seg : (k : Nat) → Lawful (segKit (Φ := Φ) (C := C) pe k)
  | 0 => lawful_spine
  | k + 1 => lawful_req (lawful_seg k)

end Lawful

section Like

variable {C : Ty α} (K : LeafKit Φ C)

/-- Every leaf runs some `ok` residual of the kit. -/
@[expose] def GLike : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → T.Fill C → Prop
  | _, Γ, .leaf, F => ∃ x : K.Leaf Γ, K.ok x ∧ bindQueries F.q F.body = K.term x
  | _, _, .node _ _ _ l r, F => GLike l F.1 ∧ GLike r F.2
  | _, _, .req _ _ t, F => GLike t F
  | _, _, .pair _ _ _ t, F => GLike t F
  | _, _, .sum _ _ _ l r, F => GLike l F.1 ∧ GLike r F.2

variable {K}

omit [HasEff Φ ε] in
theorem gLike_rename (hK : Lawful K) : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Γ' : BoundCtx (Ty α) m} → (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') →
    (F : T.Fill C) → GLike K T F → GLike K (treeRename T W) (fillRename T W F)
  | _, _, _, _, .leaf, W, F, h => by
    obtain ⟨x, hx, he⟩ := h
    refine ⟨K.rename W x, hK.2 W x hx, ?_⟩
    change bindQueries (fun i => (F.q i).rename W)
      (F.body.rename (TreePruneProofs.upR W F.q).toFun) = _
    rw [← TreePruneProofs.bind_rename, he, hK.1]
  | _, _, _, _, .node _ _ _ l r, _, F, h => ⟨gLike_rename hK l _ F.1 h.1, gLike_rename hK r _ F.2 h.2⟩
  | _, _, _, _, .req _ _ t, _, F, h => gLike_rename hK t _ F h
  | _, _, _, _, .pair _ _ _ t, _, F, h => gLike_rename hK t _ F h
  | _, _, _, _, .sum _ _ _ l r, _, F, h => ⟨gLike_rename hK l _ F.1 h.1, gLike_rename hK r _ F.2 h.2⟩

omit [HasEff Φ ε] in
theorem gLike_rnd (hK : Lawful K) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (F : T.Fill C) →
      GLike K T F → GLike K (rnd T Kn) (rndF T Kn F)
  | _, _, .leaf, _, _, h => h
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn, F, h => by
    have il := gLike_rnd hK l
      (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1 h.1
    have ir := gLike_rnd hK r
      (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2 h.2
    change GLike K (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _)
      (fillStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _ _ _)
    generalize asInj A B (lookupK Kn ⟨f, arg⟩) = o
    rcases o with _ | ⟨_ | _, j, hj⟩
    · exact ⟨il, ir⟩
    · exact gLike_rename hK _ _ _ ir
    · exact gLike_rename hK _ _ _ il
  | _, _, .req g _ t, Kn, F, h => gLike_rnd hK t (liftK (instrTrg (τ := Ty α) g) Kn) F h
  | _, _, .pair _ _ (A := A) (B := B) _ t, Kn, F, h => gLike_rnd hK t (liftK B (liftK A Kn)) F h
  | _, _, .sum _ _ (A := A) (B := B) _ l r, Kn, F, h =>
    ⟨gLike_rnd hK l (liftK A Kn) F.1 h.1, gLike_rnd hK r (liftK B Kn) F.2 h.2⟩

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

omit [HasEff Φ ε] in
theorem gLike_toCtl (hK : Lawful K) : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
    (V : BoundCtx.Renaming Γ₁ Γ) → (F : T.LFill K) → T.LOK K F →
      GLike K (toCtl T W) (toCtlF T W V (T.toFillL K F))
  | _, _, .leaf, _, _, _, V, x, hx => ⟨K.rename V x, hK.2 V x hx, (hK.1 V x).symm⟩
  | _, _, .node _ _ l r, _, _, _, _, F, hF =>
    ⟨gLike_toCtl hK l _ _ F.1 hF.1, gLike_toCtl hK r _ _ F.2 hF.2⟩

omit [HasEff Φ ε] in
theorem gLike_expand (hK : Lawful K) (T : TestTree Φ Δ Δ) (F : T.LFill K) (hF : T.LOK K F) :
    (ks : List (TKey Φ Δ)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (W : BoundCtx.Renaming Δ Γ) → GLike K (expand T ks W) (expandF T (T.toFillL K F) ks W)
  | [], _, _, W => gLike_toCtl hK T W W F hF
  | _ :: ks, _, _, _ => ⟨gLike_expand hK T F hF ks _, gLike_expand hK T F hF ks _⟩

omit [HasEff Φ ε] in
theorem gLike_cast {n : Nat} {Γ : BoundCtx (Ty α) n} {T₁ T₂ : ControlTree Φ Γ}
    (h : T₁ = T₂) {F : T₁.Fill C} (hF : GLike K T₁ F) : GLike K T₂ (h ▸ F) := by
  subst h
  exact hF

end Like

section GFill

variable {C : Ty α} (K : LeafKit Φ C)

/-- One residual of kit `K` for every leaf of a control tree. -/
@[expose] def GFill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → ControlTree Φ Γ → Type
  | _, Γ, .leaf => K.Leaf Γ
  | _, _, .node _ _ _ l r => GFill l × GFill r
  | _, _, .req _ _ t => GFill t
  | _, _, .pair _ _ _ t => GFill t
  | _, _, .sum _ _ _ l r => GFill l × GFill r

@[expose] def gTerm : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → GFill K T →
    Tm Empty Φ n
  | _, _, .leaf, x => K.term x
  | _, _, .node f arg _ l r, F => .case (.op f arg.term) (gTerm l F.1) (gTerm r F.2)
  | _, _, .req g a t, F => .let₁ (.op g a.term) (gTerm t F)
  | _, _, .pair g a _ t, F => .let₂ (.op g a.term) (gTerm t F)
  | _, _, .sum g a _ l r, F => .case (.op g a.term) (gTerm l F.1) (gTerm r F.2)

@[expose] def gDeriv : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (F : GFill K T) → Derivation Φ Γ₀ Γ (gTerm K T F) C
  | _, _, .leaf, x => K.deriv x
  | _, _, .node _ arg htrg l r, F =>
      .case (opDerivation htrg arg.derivation) (gDeriv l F.1) (gDeriv r F.2)
  | _, _, .req g a t, F => .let₁ (.op (f := g) a.derivation) (gDeriv t F)
  | _, _, .pair _ a htrg t, F => .let₂ (opDerivation htrg a.derivation) (gDeriv t F)
  | _, _, .sum _ a htrg l r, F =>
      .case (opDerivation htrg a.derivation) (gDeriv l F.1) (gDeriv r F.2)

@[expose] def GOK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → GFill K T → Prop
  | _, _, .leaf, x => K.ok x
  | _, _, .node _ _ _ l r, F => GOK l F.1 ∧ GOK r F.2
  | _, _, .req _ _ t, F => GOK t F
  | _, _, .pair _ _ _ t, F => GOK t F
  | _, _, .sum _ _ _ l r, F => GOK l F.1 ∧ GOK r F.2

@[expose] noncomputable def ofGLike : {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (T : ControlTree Φ Γ) → (F : T.Fill C) → GLike K T F → GFill K T
  | _, _, .leaf, _, h => h.choose
  | _, _, .node _ _ _ l r, F, h => (ofGLike l F.1 h.1, ofGLike r F.2 h.2)
  | _, _, .req _ _ t, F, h => ofGLike t F h
  | _, _, .pair _ _ _ t, F, h => ofGLike t F h
  | _, _, .sum _ _ _ l r, F, h => (ofGLike l F.1 h.1, ofGLike r F.2 h.2)

omit [HasEff Φ ε] in
theorem ofGLike_term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (F : T.Fill C) → (h : GLike K T F) → gTerm K T (ofGLike K T F h) = T.term F
  | _, _, .leaf, _, h => h.choose_spec.2.symm
  | _, _, .node f arg _ l r, F, h => by
    change Tm.case _ (gTerm K l (ofGLike K l F.1 h.1)) (gTerm K r (ofGLike K r F.2 h.2)) = _
    rw [ofGLike_term l F.1 h.1, ofGLike_term r F.2 h.2]
    rfl
  | _, _, .req g a t, F, h => by
    change Tm.let₁ _ (gTerm K t (ofGLike K t F h)) = _
    rw [ofGLike_term t F h]
    rfl
  | _, _, .pair g a _ t, F, h => by
    change Tm.let₂ _ (gTerm K t (ofGLike K t F h)) = _
    rw [ofGLike_term t F h]
    rfl
  | _, _, .sum g a _ l r, F, h => by
    change Tm.case _ (gTerm K l (ofGLike K l F.1 h.1)) (gTerm K r (ofGLike K r F.2 h.2)) = _
    rw [ofGLike_term l F.1 h.1, ofGLike_term r F.2 h.2]
    rfl

omit [HasEff Φ ε] in
theorem ofGLike_ok : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (F : T.Fill C) → (h : GLike K T F) → GOK K T (ofGLike K T F h)
  | _, _, .leaf, _, h => h.choose_spec.1
  | _, _, .node _ _ _ l r, F, h => ⟨ofGLike_ok l F.1 h.1, ofGLike_ok r F.2 h.2⟩
  | _, _, .req _ _ t, F, h => ofGLike_ok t F h
  | _, _, .pair _ _ _ t, F, h => ofGLike_ok t F h
  | _, _, .sum _ _ _ l r, F, h => ⟨ofGLike_ok l F.1 h.1, ofGLike_ok r F.2 h.2⟩

end GFill

section Reflect

variable {C : Ty α}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- Path-compatible reflection of two `ok` residuals. -/
@[expose] def Reflects (pe : ε) (K : LeafKit Φ C) : Prop :=
  ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ), Distinct P → ∀ x y : K.Leaf Γ,
    K.ok x → K.ok y →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (K.deriv x) ρ = mrun (choiceModel pe ch) (K.deriv y) ρ) →
    AbortEquiv pe Γ₀ Γ (K.term x) (K.term y) C

/-- **Control-tree reflection with residuals of a reflecting kit.** -/
theorem g_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {K : LeafKit Φ C} (hR : Reflects pe K) :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) →
    (F F' : GFill K T) → Distinct P → T.KeysOK pe P → GOK K T F → GOK K T F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (gDeriv K T F) ρ = mrun (choiceModel pe ch) (gDeriv K T F') ρ) →
    AbortEquiv pe Γ₀ Γ (gTerm K T F) (gTerm K T F') C
  | _, _, P, .leaf, F, F', hd, _, hF, hF', h => hR P hd F F' hF hF' h
  | _, _, P, .node f arg htrg l r, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    obtain ⟨hFl, hFr⟩ := hF
    obtain ⟨hFl', hFr'⟩ := hF'
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := g_reflect hps hR (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (gDeriv K l F.1) (gDeriv K r F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (gDeriv K l F'.1)
          (gDeriv K r F'.2) (tail ρ) pinned)))
    have right := g_reflect hps hR (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hFr hFr' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (gDeriv K l F.1) (gDeriv K r F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (gDeriv K l F'.1)
          (gDeriv K r F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right
  | _, _, P, .req g a t, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := g_reflect hps hR (P.req _) t F F' hd hkt hF hF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (gDeriv K t F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (gDeriv K t F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child
  | _, _, P, .pair g a htrg t, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := g_reflect hps hR ((P.req _).req _) t F F' hd hkt hF hF' (fun ch htot ρ sep hc =>
      ControlTreeProofs.pair_child hg a htrg _ _ ρ
        (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact ControlTreeProofs.pair_congr a htrg child
  | _, _, P, .sum g a htrg l r, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkl, hkr⟩ := hk
    have left := g_reflect hps hR (P.req _) l F.1 F'.1 hd hkl hF.1 hF'.1
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_left hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    have right := g_reflect hps hR (P.req _) r F.2 F'.2 hd hkr hF.2 hF'.2
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_right hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    exact ControlTreeProofs.sum_congr a htrg left right

/-- **Replay of a segment into a common basis, keeping its residuals.** -/
theorem replay_kit {K : LeafKit Φ C} (hK : Lawful K) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (T : TestTree Φ Γ Γ) (B : List (TKey Φ Γ)) (hnd : (B.map TKey.key).Nodup)
    (hpure : ∀ k ∈ B, IsPure pe k.key.op) (hT : T.TestsPure pe)
    (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key) (F : T.LFill K) (hF : T.LOK K F) :
    ∃ G : GFill K (basisTree B (BoundCtx.Renaming.id Γ)),
      GOK K _ G ∧ Equiv pe Γ₀ Γ (T.term (.id Γ) (T.toFillL K F)) (gTerm K _ G) C := by
  have hs := gLike_cast (TestBasisProofs.basis_shape T B hnd hcov)
    (gLike_rnd hK _ [] _ (gLike_expand hK T F hF B (BoundCtx.Renaming.id Γ)))
  refine ⟨ofGLike K _ _ hs, ofGLike_ok K _ _ hs, ?_⟩
  rw [ofGLike_term]
  exact TestBasisProofs.basis_replay T B hnd hpure hT hcov (T.toFillL K F)

/-- **Two segments with reflecting residuals, below any path.** -/
theorem basis_path_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {K : LeafKit Φ C} (hK : Lawful K)
    (hR : Reflects pe K) {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) (hd : Distinct P)
    (T T' : TestTree Φ Γ Γ) (F : T.LFill K) (F' : T'.LFill K) (hP : T.TestsPure pe)
    (hP' : T'.TestsPure pe) (hF : T.LOK K F) (hF' : T'.LOK K F')
    (hA : ∀ k ∈ T.keys, k ∉ P.keys) (hA' : ∀ k ∈ T'.keys, k ∉ P.keys)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (T.derivation (.id Γ) (T.toFillL K F)) ρ =
          mrun (choiceModel pe ch) (T'.derivation (.id Γ) (T'.toFillL K F')) ρ) :
    AbortEquiv pe Γ₀ Γ (T.term (.id Γ) (T.toFillL K F)) (T'.term (.id Γ) (T'.toFillL K F')) C := by
  let B := TestBasisProofs.unionBasis T T'
  have hnd := TestBasisProofs.unionBasis_nodup T T'
  have hpure := TestBasisProofs.unionBasis_pure T T' hP hP'
  obtain ⟨hcov, hcov'⟩ := TestBasisProofs.unionBasis_cover T T'
  obtain ⟨G, hG, E⟩ := replay_kit hK T B hnd hpure hP hcov F hF
  obtain ⟨G', hG', E'⟩ := replay_kit hK T' B hnd hpure hP' hcov' F' hF'
  have fresh : ∀ k ∈ B, k.key ∉ P.keys := fun k hk => by
    rcases TestBasisProofs.unionBasis_mem.mp hk with h | h
    · exact hA _ (by rw [TestBasisProofs.keys_tkeys]; exact List.mem_map_of_mem h)
    · exact hA' _ (by rw [TestBasisProofs.keys_tkeys]; exact List.mem_map_of_mem h)
  have hk : (basisTree B (BoundCtx.Renaming.id Γ)).KeysOK pe P :=
    TestBasisProofs.keysOK_basis B _ (fun _ _ h => h) P.keys P
      (by rw [List.map_congr_left (fun q _ => TwoSegProofs.query_rename_id q)]; simp) hnd fresh hpure
  have R := ReplyQueryProofs.choiceRuns_of_abortEquiv (T.derivation (.id Γ) (T.toFillL K F))
    (gDeriv K _ G) (.equiv E)
  have R' := ReplyQueryProofs.choiceRuns_of_abortEquiv (T'.derivation (.id Γ) (T'.toFillL K F'))
    (gDeriv K _ G') (.equiv E')
  have core := g_reflect hps hR P _ G G' hd hk hG hG'
    (fun ch htot ρ sep hc => (R ch htot ρ sep).symm.trans ((h ch htot ρ sep hc).trans (R' ch htot ρ sep)))
  have N : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

theorem reflects_spine (hps : PureSum (α := α) (Φ := Φ) pe) :
    Reflects pe (spineKit (Φ := Φ) (C := C) pe) :=
  fun P hd x y hx hy h => ControlSpineProofs.leaf_reflect hps P hd x y hx hy h

/-- **Request steps reflect.** -/
theorem reflects_req (hps : PureSum (α := α) (Φ := Φ) pe) {K : LeafKit Φ C} (hK : Lawful K)
    (hR : Reflects pe K) : Reflects pe (reqKit pe K) := by
  intro n Γ P hd L L' hL hL' h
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
    have mine := (MixedProofs.request_log_one (f := g)
      (x := (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ)
      (k := fun y => mrun (choiceModel pe ch') (next.derivation (.id _) (next.toFillL K fill))
        (ρ.snoc y))
      (r := .error ⟨g, (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ⟩)).mpr rfl
    rw [run, MixedProofs.request_log_one] at mine
    obtain ⟨hg, hx⟩ := CCall.mk.inj (Except.error.inj mine)
    subst hg
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
    subst ha
    have child := basis_path_reflect hps hK hR (P.req _)
      (show Distinct (P.req (instrTrg (τ := Ty α) g)) from hd) next next' fill fill' hL.2.1 hL'.2.1
      hL.2.2.2 hL'.2.2.2 (fun k hk => TwoSegProofs.usesTop_avoids P _ (hL.2.2.1 k hk))
      (fun k hk => TwoSegProofs.usesTop_avoids P _ (hL'.2.2.1 k hk)) (by
        intro ch htot ρ' sep' hc'
        have run' := h ch htot (tail ρ') (separated_tail sep') hc'
        change mrun _ (.let₁ (.op (f := g) a.derivation) (next.derivation _ _)) (tail ρ') =
          mrun _ (.let₁ (.op (f := g) a.derivation) (next'.derivation _ _)) (tail ρ') at run'
        rw [ReplyQueryProofs.mrun_request hL.1, ReplyQueryProofs.mrun_request hL.1] at run'
        rw [env_snoc_eta ρ']
        exact ReplyQueryProofs.pending_cancel run' (ρ' 0))
    exact ReplyQueryProofs.request_congr a child
  · exact DeadReplyProofs.dead_collapse hdead ((reqKit pe K).deriv L) ((reqKit pe K).deriv L')

theorem reflects_seg (hps : PureSum (α := α) (Φ := Φ) pe) :
    (k : Nat) → Reflects pe (segKit (Φ := Φ) (C := C) pe k)
  | 0 => reflects_spine hps
  | k + 1 => reflects_req hps (lawful_seg k) (reflects_seg hps k)

/-- **Completeness for test segments around requests, at any finite
depth.** -/
theorem deep_iff (hps : PureSum (α := α) (Φ := Φ) pe) (k : Nat) {d : Nat} {Δ : BoundCtx (Ty α) d}
    (T T' : TestTree Φ Δ Δ) (F : T.LFill (segKit (C := C) pe k)) (F' : T'.LFill (segKit (C := C) pe k))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL _ F)) (T'.term (.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL _ F))
        (T'.derivation (.id Δ) (T'.toFillL _ F')) :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h =>
    basis_path_reflect hps (lawful_seg k) (reflects_seg hps k) .root
      (show Distinct (TreePath.root (Φ := Φ) (Δ := Δ)) from trivial) T T' F F' hP hP' hF hF'
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Reflect

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSegProofs
