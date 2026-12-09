module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Defs

/-! # Specializing later test segments at earlier pins

`spec K T W V Kn F` specializes a later fixed test tree `T`, with keys over
its entry context placed by `W`, at the known keys `Kn`. Its residuals are
renamed by `V`.
- A node whose placed key is known as `inl j` or `inr j` is replaced by
  its kept subtree. That subtree is reindexed (`mapKeys id`) and its
  residuals are renamed by the typed contraction onto `j` (`mapLF`).
- An unknown node is kept, and its key becomes known below it.
This mirrors one `ControlNormal` pruning round on `toCtl T W` node for node.

- `spec_term`: the two terms are equal, for lawful residuals. So the native
  equality comes from whole-tree pruning (`round_equiv`) of the enclosing
  program; no open leaf is claimed equal.
- `spec_avoid`: every surviving key, placed by `W`, avoids every known key.
- `spec_ok`: pure tests and `ok` residuals are preserved.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpecProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open TreeRepeatProofs (liftK lookupK lookupK_none lookupK_mem liftK_keys)
open TreePruneProofs (asInj contract shape_left shape_right asInj_known ShapeK)
open ControlNormalProofs (treeRename fillRename rnd rndF nodeStep fillStep term_rename shape_lift)
open TestBasisProofs (toCtl toCtlF toCtl_term toCtl_opsOK query_rename_comp)
open DeepSegProofs (Lawful GFill gTerm gDeriv GOK)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {C : Ty α}
set_option backward.isDefEq.respectTransparency false

section Spec

variable (K : LeafKit Φ C) {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- One specialization step, driven by the known value of the node key. -/
@[expose] noncomputable def specStep {n : Nat} {Γ : BoundCtx (Ty α) n} (k : Query Φ Δ) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) k.op = .coprod A B) :
    Option (Σ' (b : Bool) (j : Fin n), Γ.get j = cond b A B) →
    (Σ T' : TestTree Φ Δ (Γ.snoc A), T'.LFill K) → (Σ T' : TestTree Φ Δ (Γ.snoc B), T'.LFill K) →
      Σ T' : TestTree Φ Δ Γ, T'.LFill K
  | some ⟨true, j, h⟩, L, _ =>
      ⟨L.1.mapKeys (BoundCtx.Renaming.id Δ), L.1.mapLF K (BoundCtx.Renaming.id Δ) (contract j h) L.2⟩
  | some ⟨false, j, h⟩, _, R =>
      ⟨R.1.mapKeys (BoundCtx.Renaming.id Δ), R.1.mapLF K (BoundCtx.Renaming.id Δ) (contract j h) R.2⟩
  | none, L, R => ⟨.node k htrg L.1 R.1, (L.2, R.2)⟩

/-- **The specialization pass.** -/
@[expose] noncomputable def spec : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → BoundCtx.Renaming Δ Γ → BoundCtx.Renaming Γ₁ Γ →
    List (Query Φ Γ × Tm Empty Φ n) → T.LFill K → Σ T' : TestTree Φ Δ Γ, T'.LFill K
  | _, _, .leaf, _, _, _, V, _, x => ⟨.leaf, K.rename V x⟩
  | _, _, .node k (A := A) (B := B) htrg l r, _, Γ, W, V, Kn, F =>
      specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩))
        (spec l (W.comp (BoundCtx.Renaming.succ Γ A)) (V.up A)
          (liftK A Kn ++ [(branchKey k.op (k.arg.rename W) A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1)
        (spec r (W.comp (BoundCtx.Renaming.succ Γ B)) (V.up B)
          (liftK B Kn ++ [(branchKey k.op (k.arg.rename W) B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2)

variable {K}

omit [HasEff Φ ε] in
/-- **Readback.** The specialized tree's term is the term of one pruning
round of the embedded tree. -/
theorem spec_term (hK : Lawful K) : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
    (V : BoundCtx.Renaming Γ₁ Γ) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (F : T.LFill K) →
      (rnd (toCtl T W) Kn).term (rndF (toCtl T W) Kn (toCtlF T W V (T.toFillL K F))) =
        (spec K T W V Kn F).1.term W ((spec K T W V Kn F).1.toFillL K (spec K T W V Kn F).2)
  | _, _, .leaf, _, _, _, V, _, x => (hK.1 V x).symm
  | _, _, .node k (A := A) (B := B) htrg l r, _, Γ, W, V, Kn, F => by
    have il := spec_term hK l (W.comp (BoundCtx.Renaming.succ Γ A)) (V.up A)
      (liftK A Kn ++ [(branchKey k.op (k.arg.rename W) A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1
    have ir := spec_term hK r (W.comp (BoundCtx.Renaming.succ Γ B)) (V.up B)
      (liftK B Kn ++ [(branchKey k.op (k.arg.rename W) B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2
    change (nodeStep k.op (k.arg.rename W) htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩))
        (rnd (toCtl l _) _) (rnd (toCtl r _) _)).term
      (fillStep k.op (k.arg.rename W) htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩)) _ _
        (rndF (toCtl l _) _ (toCtlF l _ (V.up A) (l.toFillL K F.1)))
        (rndF (toCtl r _) _ (toCtlF r _ (V.up B) (r.toFillL K F.2)))) =
      (specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩)) (spec K l _ (V.up A) _ F.1)
        (spec K r _ (V.up B) _ F.2)).1.term W
        ((specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩)) (spec K l _ (V.up A) _ F.1)
          (spec K r _ (V.up B) _ F.2)).1.toFillL K
          (specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩)) (spec K l _ (V.up A) _ F.1)
            (spec K r _ (V.up B) _ F.2)).2)
    generalize asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩) = o
    rcases o with _ | ⟨_ | _, j, hj⟩
    · change Tm.case (.op k.op ((k.arg.rename W).term))
          ((rnd (toCtl l _) _).term (rndF (toCtl l _) _ (toCtlF l _ (V.up A) (l.toFillL K F.1))))
          ((rnd (toCtl r _) _).term (rndF (toCtl r _) _ (toCtlF r _ (V.up B) (r.toFillL K F.2)))) =
        Tm.case (.op k.op ((k.arg.rename W).term))
          ((spec K l _ (V.up A) _ F.1).1.term _
            ((spec K l _ (V.up A) _ F.1).1.toFillL K (spec K l _ (V.up A) _ F.1).2))
          ((spec K r _ (V.up B) _ F.2).1.term _
            ((spec K r _ (V.up B) _ F.2).1.toFillL K (spec K r _ (V.up B) _ F.2).2))
      rw [il, ir]
    · change ((treeRename _ (contract j hj)).term (fillRename _ (contract j hj) _)) =
        ((spec K r _ _ _ F.2).1.mapKeys (BoundCtx.Renaming.id Δ)).term W
          (((spec K r _ _ _ F.2).1.mapKeys (BoundCtx.Renaming.id Δ)).toFillL K
            ((spec K r _ _ _ F.2).1.mapLF K (BoundCtx.Renaming.id Δ) (contract j hj) (spec K r _ _ _ F.2).2))
      rw [term_rename, ir, DeepSegProofs.mapLF_term K hK (BoundCtx.Renaming.id Δ) _
        (W.comp (BoundCtx.Renaming.succ Γ B)) W (contract j hj) (fun _ => rfl)]
    · change ((treeRename _ (contract j hj)).term (fillRename _ (contract j hj) _)) =
        ((spec K l _ _ _ F.1).1.mapKeys (BoundCtx.Renaming.id Δ)).term W
          (((spec K l _ _ _ F.1).1.mapKeys (BoundCtx.Renaming.id Δ)).toFillL K
            ((spec K l _ _ _ F.1).1.mapLF K (BoundCtx.Renaming.id Δ) (contract j hj) (spec K l _ _ _ F.1).2))
      rw [term_rename, il, DeepSegProofs.mapLF_term K hK (BoundCtx.Renaming.id Δ) _
        (W.comp (BoundCtx.Renaming.succ Γ A)) W (contract j hj) (fun _ => rfl)]

omit [HasEff Φ ε] in
private theorem not_mem_lift {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    {W : BoundCtx.Renaming Δ Γ} {Kn : List (Query Φ Γ × Tm Empty Φ n)}
    {extra : List (Query Φ (Γ.snoc X) × Tm Empty Φ (n + 1))} {q : Query Φ Δ}
    (h : q.rename (W.comp (BoundCtx.Renaming.succ Γ X)) ∉ (liftK X Kn ++ extra).map Prod.fst) :
    q.rename W ∉ Kn.map Prod.fst := fun hm => h (by
  rw [List.map_append, liftK_keys, ← query_rename_comp]
  exact List.mem_append_left _ (List.mem_map_of_mem hm))

omit [HasEff Φ ε] in
/-- **Surviving keys avoid every known key.** -/
theorem spec_avoid : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
    (V : BoundCtx.Renaming Γ₁ Γ) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (F : T.LFill K) →
      ShapeK Kn → ∀ q ∈ (spec K T W V Kn F).1.keys, q.rename W ∉ Kn.map Prod.fst
  | _, _, .leaf, _, _, _, _, _, _, _ => fun _ h => by cases h
  | _, _, .node k (A := A) (B := B) htrg l r, _, Γ, W, V, Kn, F, hS => by
    have il := spec_avoid l (W.comp (BoundCtx.Renaming.succ Γ A)) (V.up A)
      (liftK A Kn ++ [(branchKey k.op (k.arg.rename W) A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1
      (shape_left htrg (k.arg.rename W) hS)
    have ir := spec_avoid r (W.comp (BoundCtx.Renaming.succ Γ B)) (V.up B)
      (liftK B Kn ++ [(branchKey k.op (k.arg.rename W) B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2
      (shape_right htrg (k.arg.rename W) hS)
    change ∀ q ∈ (specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩))
      (spec K l _ (V.up A) _ F.1) (spec K r _ (V.up B) _ F.2)).1.keys, q.rename W ∉ Kn.map Prod.fst
    rcases hlk : lookupK Kn ⟨k.op, k.arg.rename W⟩ with _ | v
    · intro q hq
      change q ∈ k :: ((spec K l _ (V.up A) _ F.1).1.keys ++ (spec K r _ (V.up B) _ F.2).1.keys) at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lookupK_none hlk
      rcases List.mem_append.mp hq with hq | hq
      · exact not_mem_lift (il q hq)
      · exact not_mem_lift (ir q hq)
    · obtain ⟨b, j, hj, hasInj, _⟩ := asInj_known htrg (k.arg.rename W) hS hlk
      rw [hasInj]
      cases b with
      | true =>
        intro q hq
        change q ∈ ((spec K l _ (V.up A) _ F.1).1.mapKeys (BoundCtx.Renaming.id Δ)).keys at hq
        rw [DeepSegProofs.mapKeys_keys] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        rw [TwoSegProofs.query_rename_id]
        exact not_mem_lift (il q₀ hq₀)
      | false =>
        intro q hq
        change q ∈ ((spec K r _ (V.up B) _ F.2).1.mapKeys (BoundCtx.Renaming.id Δ)).keys at hq
        rw [DeepSegProofs.mapKeys_keys] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        rw [TwoSegProofs.query_rename_id]
        exact not_mem_lift (ir q₀ hq₀)

/-- Specialization keeps pure tests and `ok` residuals. -/
theorem spec_ok (hK : Lawful K) : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
    (V : BoundCtx.Renaming Γ₁ Γ) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (F : T.LFill K) →
      T.TestsPure pe → T.LOK K F →
        (spec K T W V Kn F).1.TestsPure pe ∧ (spec K T W V Kn F).1.LOK K (spec K T W V Kn F).2
  | _, _, .leaf, _, _, _, V, _, x, _, hx => ⟨trivial, hK.2 V x hx⟩
  | _, _, .node k (A := A) (B := B) htrg l r, _, Γ, W, V, Kn, F, hP, hF => by
    have il := spec_ok hK l (W.comp (BoundCtx.Renaming.succ Γ A)) (V.up A)
      (liftK A Kn ++ [(branchKey k.op (k.arg.rename W) A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1 hP.2.1 hF.1
    have ir := spec_ok hK r (W.comp (BoundCtx.Renaming.succ Γ B)) (V.up B)
      (liftK B Kn ++ [(branchKey k.op (k.arg.rename W) B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2 hP.2.2 hF.2
    change (specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩))
        (spec K l _ (V.up A) _ F.1) (spec K r _ (V.up B) _ F.2)).1.TestsPure pe ∧
      (specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩))
        (spec K l _ (V.up A) _ F.1) (spec K r _ (V.up B) _ F.2)).1.LOK K
      (specStep K k htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩))
        (spec K l _ (V.up A) _ F.1) (spec K r _ (V.up B) _ F.2)).2
    generalize asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩) = o
    rcases o with _ | ⟨_ | _, j, hj⟩
    · exact ⟨⟨hP.1, il.1, ir.1⟩, ⟨il.2, ir.2⟩⟩
    · exact ⟨DeepSegProofs.mapKeys_pure _ _ ir.1, DeepSegProofs.mapLF_ok K hK _ _ _ _ ir.2⟩
    · exact ⟨DeepSegProofs.mapKeys_pure _ _ il.1, DeepSegProofs.mapLF_ok K hK _ _ _ _ il.2⟩

end Spec


section Program

variable (K0 : LeafKit Φ C)

/-- A request step's next segment specialized at the known keys, weakened
across its reply. -/
@[expose] noncomputable def specLeaf (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) : (oneKit K0 pe).Leaf Γ → (oneKit K0 pe).Leaf Γ
  | .inl b => .inl b
  | .inr L => .inr (⟨L.g, L.a,
      (spec K0 L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) L.fill).1,
      (spec K0 L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) L.fill).2⟩ :
        ReqStep K0 Γ)

/-- A leaf as a control tree: a return, or its request over its next segment. -/
@[expose] noncomputable def leafT (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n} :
    (oneKit K0 pe).Leaf Γ → ControlTree Φ Γ
  | .inl _ => .leaf
  | .inr L => .req L.g L.a (toCtl L.next (BoundCtx.Renaming.id _))

@[expose] noncomputable def leafF (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n} :
    (x : (oneKit K0 pe).Leaf Γ) → (leafT K0 pe x).Fill C
  | .inl b => (⟨0, Fin.elim0, b.body, b.deriv⟩ : LeafFill Φ _ C)
  | .inr L =>
      toCtlF L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (L.next.toFillL K0 L.fill)

/-- The whole program as one control tree: requests and their next
segments grafted below the leaves. -/
@[expose] noncomputable def graftT (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (T : ControlTree Φ Γ) → GFill (oneKit K0 pe) T → ControlTree Φ Γ
  | _, _, .leaf, x => leafT K0 pe x
  | _, _, .node f arg htrg l r, G => .node f arg htrg (graftT pe l G.1) (graftT pe r G.2)
  | _, _, .req g a t, G => .req g a (graftT pe t G)
  | _, _, .pair g a htrg t, G => .pair g a htrg (graftT pe t G)
  | _, _, .sum g a htrg l r, G => .sum g a htrg (graftT pe l G.1) (graftT pe r G.2)

@[expose] noncomputable def graftF (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (T : ControlTree Φ Γ) → (G : GFill (oneKit K0 pe) T) → (graftT K0 pe T G).Fill C
  | _, _, .leaf, x => leafF K0 pe x
  | _, _, .node _ _ _ l r, G => (graftF pe l G.1, graftF pe r G.2)
  | _, _, .req _ _ t, G => graftF pe t G
  | _, _, .pair _ _ _ t, G => graftF pe t G
  | _, _, .sum _ _ _ l r, G => (graftF pe l G.1, graftF pe r G.2)

/-- `gspec` specializes every leaf of a basis tree at its path's pins. -/
@[expose] noncomputable def gspec (pe : ε) {e : Nat} {Δ₀ : BoundCtx (Ty α) e} :
    (ks : List (TKey Φ Δ₀)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ₀ Γ) →
    List (Query Φ Γ × Tm Empty Φ n) → GFill (oneKit K0 pe) (basisTree ks W) →
      GFill (oneKit K0 pe) (basisTree ks W)
  | [], _, _, _, Kn, x => specLeaf K0 pe Kn x
  | k :: ks, _, Γ, W, Kn, G =>
      (gspec pe ks (W.comp (BoundCtx.Renaming.succ Γ k.A))
          (liftK k.A Kn ++ [(branchKey k.key.op (k.key.arg.rename W) k.A, (.inl (.bv 0) : Tm Empty Φ _))])
          G.1,
        gspec pe ks (W.comp (BoundCtx.Renaming.succ Γ k.B))
          (liftK k.B Kn ++ [(branchKey k.key.op (k.key.arg.rename W) k.B, (.inr (.bv 0) : Tm Empty Φ _))])
          G.2)

/-- A request leaf whose next segment avoids every pin of the path. -/
@[expose] def AvoidP (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) :
    (oneKit K0 pe).Leaf Γ → Prop
  | .inl _ => True
  | .inr L => ∀ q ∈ L.next.keys, q ∉ (P.req (instrTrg (τ := Ty α) L.g)).keys

@[expose] def GAv (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    TreePath Φ Γ → GFill (oneKit K0 pe) T → Prop
  | _, _, .leaf, P, x => AvoidP K0 pe P x
  | _, _, .node f arg htrg l r, P, G => GAv pe l (P.left f arg htrg) G.1 ∧ GAv pe r (P.right f arg htrg) G.2
  | _, _, .req _ _ t, P, G => GAv pe t (P.req _) G
  | _, _, .pair _ _ (A := A) (B := B) _ t, P, G => GAv pe t ((P.req A).req B) G
  | _, _, .sum _ _ (A := A) (B := B) _ l r, P, G => GAv pe l (P.req A) G.1 ∧ GAv pe r (P.req B) G.2

variable {K0}

theorem leaf_term {n : Nat} {Γ : BoundCtx (Ty α) n} :
    (x : (oneKit K0 pe).Leaf Γ) → (leafT K0 pe x).term (leafF K0 pe x) = (oneKit K0 pe).term x
  | .inl _ => rfl
  | .inr L => by
    change Tm.let₁ (.op L.g L.a.term) ((toCtl L.next (BoundCtx.Renaming.id _)).term
        (toCtlF L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (L.next.toFillL K0 L.fill))) =
      Tm.let₁ (.op L.g L.a.term) (L.next.term (BoundCtx.Renaming.id _) (L.next.toFillL K0 L.fill))
    rw [toCtl_term L.next (BoundCtx.Renaming.id _) _ _ (fun _ => rfl)]
    exact congrArg (Tm.let₁ _) (Tm.rename_id _)

theorem leaf_opsOK {n : Nat} {Γ : BoundCtx (Ty α) n} :
    (x : (oneKit K0 pe).Leaf Γ) → (oneKit K0 pe).ok x → (leafT K0 pe x).OpsOK pe
  | .inl _, _ => trivial
  | .inr L, h => ⟨h.1, toCtl_opsOK L.next _ h.2.1⟩

theorem rnd_leaf (hK0 : Lawful K0) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) : (x : (oneKit K0 pe).Leaf Γ) →
      (rnd (leafT K0 pe x) Kn).term (rndF (leafT K0 pe x) Kn (leafF K0 pe x)) =
        (oneKit K0 pe).term (specLeaf K0 pe Kn x)
  | .inl _ => rfl
  | .inr L => by
    change Tm.let₁ (.op L.g L.a.term) ((rnd (toCtl L.next (BoundCtx.Renaming.id _)) (liftK _ Kn)).term
        (rndF (toCtl L.next (BoundCtx.Renaming.id _)) (liftK _ Kn)
          (toCtlF L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (L.next.toFillL K0 L.fill)))) =
      Tm.let₁ (.op L.g L.a.term)
        ((spec K0 L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) L.fill).1.term
          (BoundCtx.Renaming.id _)
          ((spec K0 L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) L.fill).1.toFillL
            K0 (spec K0 L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) L.fill).2))
    rw [spec_term hK0]

theorem specLeaf_ok (hK0 : Lawful K0) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) : (x : (oneKit K0 pe).Leaf Γ) →
      (oneKit K0 pe).ok x → (oneKit K0 pe).ok (specLeaf K0 pe Kn x)
  | .inl _, h => h
  | .inr L, h =>
    ⟨h.1, (spec_ok hK0 L.next _ _ (liftK _ Kn) L.fill h.2.1 h.2.2.2).1, (fun _ _ => trivial),
      (spec_ok hK0 L.next _ _ (liftK _ Kn) L.fill h.2.1 h.2.2.2).2⟩

theorem specLeaf_avoid {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ)
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) (hS : ShapeK Kn) (hP : P.keys = Kn.map Prod.fst) :
    (x : (oneKit K0 pe).Leaf Γ) → AvoidP K0 pe P (specLeaf K0 pe Kn x)
  | .inl _ => trivial
  | .inr L => by
    intro q hq
    have hav := spec_avoid L.next (BoundCtx.Renaming.id _) (BoundCtx.Renaming.id _) (liftK _ Kn) L.fill
      (shape_lift _ hS) q hq
    rw [TwoSegProofs.query_rename_id] at hav
    change q ∉ P.keys.map _
    rw [hP, ← liftK_keys]
    exact hav

theorem graft_term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (G : GFill (oneKit K0 pe) T) → (graftT K0 pe T G).term (graftF K0 pe T G) = gTerm _ T G
  | _, _, .leaf, x => leaf_term x
  | _, _, .node f arg _ l r, G => by
    change Tm.case (.op f arg.term) ((graftT K0 pe l G.1).term (graftF K0 pe l G.1))
        ((graftT K0 pe r G.2).term (graftF K0 pe r G.2)) =
      Tm.case (.op f arg.term) (gTerm _ l G.1) (gTerm _ r G.2)
    rw [graft_term l G.1, graft_term r G.2]
  | _, _, .req g a t, G => by
    change Tm.let₁ (.op g a.term) ((graftT K0 pe t G).term (graftF K0 pe t G)) =
      Tm.let₁ (.op g a.term) (gTerm _ t G)
    rw [graft_term t G]
  | _, _, .pair g a _ t, G => by
    change Tm.let₂ (.op g a.term) ((graftT K0 pe t G).term (graftF K0 pe t G)) =
      Tm.let₂ (.op g a.term) (gTerm _ t G)
    rw [graft_term t G]
  | _, _, .sum g a _ l r, G => by
    change Tm.case (.op g a.term) ((graftT K0 pe l G.1).term (graftF K0 pe l G.1))
        ((graftT K0 pe r G.2).term (graftF K0 pe r G.2)) =
      Tm.case (.op g a.term) (gTerm _ l G.1) (gTerm _ r G.2)
    rw [graft_term l G.1, graft_term r G.2]

theorem graft_opsOK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (G : GFill (oneKit K0 pe) T) → T.OpsOK pe → GOK _ T G → (graftT K0 pe T G).OpsOK pe
  | _, _, .leaf, x, _, h => leaf_opsOK x h
  | _, _, .node _ _ _ l r, G, hT, h => ⟨hT.1, graft_opsOK l G.1 hT.2.1 h.1, graft_opsOK r G.2 hT.2.2 h.2⟩
  | _, _, .req _ _ t, G, hT, h => ⟨hT.1, graft_opsOK t G hT.2 h⟩
  | _, _, .pair _ _ _ t, G, hT, h => ⟨hT.1, graft_opsOK t G hT.2 h⟩
  | _, _, .sum _ _ _ l r, G, hT, h => ⟨hT.1, graft_opsOK l G.1 hT.2.1 h.1, graft_opsOK r G.2 hT.2.2 h.2⟩

/-- **Pruning the grafted basis.** One whole-tree pruning round keeps the
basis cases, keeps every request in place, and specializes every next
segment at the pins of its path. -/
theorem rnd_graft (hK0 : Lawful K0) {e : Nat} {Δ₀ : BoundCtx (Ty α) e} :
    (ks : List (TKey Φ Δ₀)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ₀ Γ) →
    Function.Injective W.toFun → (ps : List (Query Φ Δ₀)) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} →
    Kn.map Prod.fst = ps.map (Query.rename W) → (ks.map TKey.key).Nodup → (∀ k ∈ ks, k.key ∉ ps) →
    (G : GFill (oneKit K0 pe) (basisTree ks W)) →
      (rnd (graftT K0 pe (basisTree ks W) G) Kn).term
          (rndF (graftT K0 pe (basisTree ks W) G) Kn (graftF K0 pe (basisTree ks W) G)) =
        gTerm _ (basisTree ks W) (gspec K0 pe ks W Kn G)
  | [], _, _, _, _, _, Kn, _, _, _, x => rnd_leaf hK0 Kn x
  | k :: ks, _, Γ, W, hW, ps, Kn, hkeys, hnd, hfresh, G => by
    have hW' : ∀ X : Ty α, Function.Injective (W.comp (BoundCtx.Renaming.succ Γ X)).toFun :=
      fun X => (Fin.succ_injective _).comp hW
    have keys' : ∀ (X : Ty α) (z : Tm Empty Φ (_ + 1)),
        (liftK X Kn ++ [(branchKey k.key.op (k.key.arg.rename W) X, z)]).map Prod.fst =
          (ps ++ [k.key]).map (Query.rename (W.comp (BoundCtx.Renaming.succ Γ X))) := by
      intro X z
      rw [List.map_append, liftK_keys, hkeys, List.map_map, List.map_append, List.map_cons,
        List.map_nil]
      congr 1
      · exact List.map_congr_left (fun q _ => query_rename_comp W _ q)
      · exact congrArg (· :: []) (query_rename_comp W (BoundCtx.Renaming.succ Γ X) k.key)
    obtain ⟨hk_ks, hnd'⟩ := List.nodup_cons.mp hnd
    have fresh' : ∀ k' ∈ ks, k'.key ∉ ps ++ [k.key] := fun k' h hmem => by
      rcases List.mem_append.mp hmem with h' | h'
      · exact hfresh k' (List.mem_cons_of_mem _ h) h'
      · rw [List.mem_singleton] at h'
        exact hk_ks (h' ▸ List.mem_map_of_mem h)
    have il := rnd_graft hK0 ks (W.comp (BoundCtx.Renaming.succ Γ k.A)) (hW' _) (ps ++ [k.key])
      (Kn := liftK k.A Kn ++ [(branchKey k.key.op (k.key.arg.rename W) k.A, (.inl (.bv 0) : Tm Empty Φ _))])
      (keys' _ _) hnd' fresh' G.1
    have ir := rnd_graft hK0 ks (W.comp (BoundCtx.Renaming.succ Γ k.B)) (hW' _) (ps ++ [k.key])
      (Kn := liftK k.B Kn ++ [(branchKey k.key.op (k.key.arg.rename W) k.B, (.inr (.bv 0) : Tm Empty Φ _))])
      (keys' _ _) hnd' fresh' G.2
    have hnone : lookupK Kn ⟨k.key.op, k.key.arg.rename W⟩ = none := by
      rcases hlk : lookupK Kn ⟨k.key.op, k.key.arg.rename W⟩ with _ | v
      · rfl
      · exfalso
        have hm := List.mem_map_of_mem (f := Prod.fst) (lookupK_mem hlk)
        rw [hkeys] at hm
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        exact hfresh k List.mem_cons_self
          (TestCommuteProofs.query_rename_injective W hW hpe ▸ hp)
    change (nodeStep k.key.op (k.key.arg.rename W) k.htrg
        (asInj k.A k.B (lookupK Kn ⟨k.key.op, k.key.arg.rename W⟩)) _ _).term
      (fillStep k.key.op (k.key.arg.rename W) k.htrg
        (asInj k.A k.B (lookupK Kn ⟨k.key.op, k.key.arg.rename W⟩)) _ _
        (rndF (graftT K0 pe _ G.1) _ (graftF K0 pe _ G.1))
        (rndF (graftT K0 pe _ G.2) _ (graftF K0 pe _ G.2))) = _
    generalize ho : asInj k.A k.B (lookupK Kn ⟨k.key.op, k.key.arg.rename W⟩) = o
    rcases o with _ | ⟨b, j, hj⟩
    · change Tm.case (.op k.key.op ((k.key.arg.rename W).term))
          ((rnd (graftT K0 pe _ G.1) _).term (rndF (graftT K0 pe _ G.1) _ (graftF K0 pe _ G.1)))
          ((rnd (graftT K0 pe _ G.2) _).term (rndF (graftT K0 pe _ G.2) _ (graftF K0 pe _ G.2))) =
        Tm.case (.op k.key.op ((k.key.arg.rename W).term))
          (gTerm _ _ (gspec K0 pe ks _ _ G.1)) (gTerm _ _ (gspec K0 pe ks _ _ G.2))
      rw [il, ir]
    · rw [hnone] at ho
      cases ho

theorem gok_gspec (hK0 : Lawful K0) {e : Nat} {Δ₀ : BoundCtx (Ty α) e} :
    (ks : List (TKey Φ Δ₀)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ₀ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (G : GFill (oneKit K0 pe) (basisTree ks W)) →
      GOK _ _ G → GOK _ _ (gspec K0 pe ks W Kn G)
  | [], _, _, _, Kn, x, h => specLeaf_ok hK0 Kn x h
  | _ :: ks, _, _, _, _, G, h => ⟨gok_gspec hK0 ks _ _ G.1 h.1, gok_gspec hK0 ks _ _ G.2 h.2⟩

/-- **The specialized leaves avoid every pin of their path**, including
pins of keys that only the other program tested. -/
theorem gav_gspec {e : Nat} {Δ₀ : BoundCtx (Ty α) e} :
    (ks : List (TKey Φ Δ₀)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ₀ Γ) →
    (P : TreePath Φ Γ) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → ShapeK Kn →
    P.keys = Kn.map Prod.fst → (G : GFill (oneKit K0 pe) (basisTree ks W)) →
      GAv K0 pe (basisTree ks W) P (gspec K0 pe ks W Kn G)
  | [], _, _, _, P, Kn, hS, hP, x => specLeaf_avoid P Kn hS hP x
  | k :: ks, _, Γ, W, P, Kn, hS, hP, G =>
    ⟨gav_gspec ks _ (P.left k.key.op (k.key.arg.rename W) k.htrg) _
        (shape_left k.htrg (k.key.arg.rename W) hS)
        (by
          change P.keys.map _ ++ [_] = (liftK k.A Kn ++ [_]).map Prod.fst
          rw [List.map_append, liftK_keys, hP]
          rfl) G.1,
      gav_gspec ks _ (P.right k.key.op (k.key.arg.rename W) k.htrg) _
        (shape_right k.htrg (k.key.arg.rename W) hS)
        (by
          change P.keys.map _ ++ [_] = (liftK k.B Kn ++ [_]).map Prod.fst
          rw [List.map_append, liftK_keys, hP]
          rfl) G.2⟩

end Program

section Reflect

open SumTreeProofs (tail compat Distinct build separated_tail)

variable {K0 : LeafKit Φ C}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Leaf reflection with avoiding next segments.** -/
theorem reflects_av (hps : PureSum (α := α) (Φ := Φ) pe) (hK0 : Lawful K0)
    (hR0 : DeepSegProofs.Reflects pe K0) {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ)
    (hd : Distinct P) (x y : (oneKit K0 pe).Leaf Γ) (hx : (oneKit K0 pe).ok x)
    (hy : (oneKit K0 pe).ok y) (ax : AvoidP K0 pe P x) (ay : AvoidP K0 pe P y)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) ((oneKit K0 pe).deriv x) ρ =
          mrun (choiceModel pe ch) ((oneKit K0 pe).deriv y) ρ) :
    AbortEquiv pe Γ₀ Γ ((oneKit K0 pe).term x) ((oneKit K0 pe).term y) C := by
  match x, y, hx, hy, ax, ay with
  | .inl x, .inl y, hx, hy, _, _ => exact RaggedProofs.reflects_ret hps P hd x y hx hy h
  | .inl x, .inr y, hx, hy, _, _ => exact PhaseProofs.cross_ret_step hps _ K0 P hd x y hx hy h
  | .inr x, .inl y, hx, hy, _, _ =>
    exact AbortEquiv.symm (PhaseProofs.cross_ret_step hps _ K0 P hd y x hy hx
      (fun ch htot ρ sep hcp => (h ch htot ρ sep hcp).symm))
  | .inr L, .inr L', hL, hL', aL, aL' =>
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
        (k := fun y => mrun (choiceModel pe ch') (next.derivation (.id _) (next.toFillL K0 fill))
          (ρ.snoc y))
        (r := .error ⟨g, (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ⟩)).mpr rfl
      rw [run, MixedProofs.request_log_one] at mine
      obtain ⟨hg, hx⟩ := CCall.mk.inj (Except.error.inj mine)
      subst hg
      have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
      subst ha
      have child := DeepSegProofs.basis_path_reflect hps hK0 hR0 (P.req _)
        (show Distinct (P.req (instrTrg (τ := Ty α) g)) from hd) next next' fill fill' hL.2.1 hL'.2.1
        hL.2.2.2 hL'.2.2.2 aL aL' (by
          intro ch htot ρ' sep' hc'
          have run' := h ch htot (tail ρ') (separated_tail sep') hc'
          change mrun _ (.let₁ (.op (f := g) a.derivation) (next.derivation _ _)) (tail ρ') =
            mrun _ (.let₁ (.op (f := g) a.derivation) (next'.derivation _ _)) (tail ρ') at run'
          rw [ReplyQueryProofs.mrun_request hL.1, ReplyQueryProofs.mrun_request hL.1] at run'
          rw [env_snoc_eta ρ']
          exact ReplyQueryProofs.pending_cancel run' (ρ' 0))
      exact ReplyQueryProofs.request_congr a child
    · exact DeadReplyProofs.dead_collapse hdead ((oneKit K0 pe).deriv (.inr L))
        ((oneKit K0 pe).deriv (.inr L'))

/-- **Control-tree reflection with avoiding leaves.** -/
theorem g_reflect_av (hps : PureSum (α := α) (Φ := Φ) pe) (hK0 : Lawful K0)
    (hR0 : DeepSegProofs.Reflects pe K0) :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) →
    (F F' : GFill (oneKit K0 pe) T) → Distinct P → T.KeysOK pe P → GOK _ T F → GOK _ T F' →
    GAv K0 pe T P F → GAv K0 pe T P F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (gDeriv _ T F) ρ = mrun (choiceModel pe ch) (gDeriv _ T F') ρ) →
    AbortEquiv pe Γ₀ Γ (gTerm _ T F) (gTerm _ T F') C
  | _, _, P, .leaf, F, F', hd, _, hF, hF', aF, aF', h => reflects_av hps hK0 hR0 P hd F F' hF hF' aF aF' h
  | _, _, P, .node f arg htrg l r, F, F', hd, hk, hF, hF', aF, aF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := g_reflect_av hps hK0 hR0 (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hF.1 hF'.1
      aF.1 aF'.1 (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (gDeriv _ l F.1) (gDeriv _ r F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (gDeriv _ l F'.1)
          (gDeriv _ r F'.2) (tail ρ) pinned)))
    have right := g_reflect_av hps hK0 hR0 (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hF.2 hF'.2
      aF.2 aF'.2 (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (gDeriv _ l F.1) (gDeriv _ r F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (gDeriv _ l F'.1)
          (gDeriv _ r F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right
  | _, _, P, .req g a t, F, F', hd, hk, hF, hF', aF, aF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := g_reflect_av hps hK0 hR0 (P.req _) t F F' hd hkt hF hF' aF aF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (gDeriv _ t F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (gDeriv _ t F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child
  | _, _, P, .pair g a htrg t, F, F', hd, hk, hF, hF', aF, aF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := g_reflect_av hps hK0 hR0 ((P.req _).req _) t F F' hd hkt hF hF' aF aF'
      (fun ch htot ρ sep hc => ControlTreeProofs.pair_child hg a htrg _ _ ρ
        (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact ControlTreeProofs.pair_congr a htrg child
  | _, _, P, .sum g a htrg l r, F, F', hd, hk, hF, hF', aF, aF', h => by
    obtain ⟨hg, hkl, hkr⟩ := hk
    have left := g_reflect_av hps hK0 hR0 (P.req _) l F.1 F'.1 hd hkl hF.1 hF'.1 aF.1 aF'.1
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_left hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    have right := g_reflect_av hps hK0 hR0 (P.req _) r F.2 F'.2 hd hkr hF.2 hF'.2 aF.2 aF'.2
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_right hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    exact ControlTreeProofs.sum_congr a htrg left right

theorem basis_opsOK {e : Nat} {Δ₀ : BoundCtx (Ty α) e} : (ks : List (TKey Φ Δ₀)) →
    (∀ k ∈ ks, IsPure pe k.key.op) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (W : BoundCtx.Renaming Δ₀ Γ) → (basisTree ks W).OpsOK pe
  | [], _, _, _, _ => trivial
  | k :: ks, h, _, _, _ =>
    ⟨h k List.mem_cons_self, basis_opsOK ks (fun k' hk => h k' (List.mem_cons_of_mem _ hk)) _,
      basis_opsOK ks (fun k' hk => h k' (List.mem_cons_of_mem _ hk)) _⟩

theorem lawful_one (hK0 : Lawful K0) : Lawful (oneKit K0 pe) :=
  RaggedProofs.lawful_or RaggedProofs.lawful_ret (PhaseProofs.lawful_step (fun _ _ _ _ => trivial) hK0)

/-- **Replay and specialization.** A program is natively the basis tree
whose request leaves have next segments specialized at the pins of their
path. -/
theorem replay_spec (hK0 : Lawful K0) {d : Nat} {Δ : BoundCtx (Ty α) d} (T : TestTree Φ Δ Δ)
    (B : List (TKey Φ Δ)) (hnd : (B.map TKey.key).Nodup) (hpure : ∀ k ∈ B, IsPure pe k.key.op)
    (hT : T.TestsPure pe) (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key)
    (F : T.LFill (oneKit K0 pe)) (hF : T.LOK _ F) :
    ∃ G : GFill (oneKit K0 pe) (basisTree B (BoundCtx.Renaming.id Δ)),
      GOK _ _ G ∧ GAv K0 pe _ .root G ∧
        Equiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL _ F)) (gTerm _ _ G) C := by
  obtain ⟨G, hG, E⟩ := DeepSegProofs.replay_kit (lawful_one hK0) T B hnd hpure hT hcov F hF
  have hops : (basisTree B (BoundCtx.Renaming.id Δ)).OpsOK pe :=
    basis_opsOK B hpure _
  have R := ControlNormalProofs.round_equiv (pe := pe) (graftT K0 pe _ G) (graftF K0 pe _ G)
    (graft_opsOK _ G hops hG)
  rw [graft_term, rnd_graft hK0 B _ (fun _ _ h => h) [] (by rfl) hnd (fun _ _ h => by cases h)] at R
  exact ⟨gspec K0 pe B _ [] G, gok_gspec hK0 B _ [] G hG,
    gav_gspec B _ .root [] (fun _ h => by cases h) rfl G, E.trans R⟩

/-- **Rank-free completeness across one request.** -/
theorem seg2_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hK0 : Lawful K0)
    (hR0 : DeepSegProofs.Reflects pe K0) {d : Nat} {Δ : BoundCtx (Ty α) d}
    (T T' : TestTree Φ Δ Δ) (F : T.LFill (oneKit K0 pe)) (F' : T'.LFill (oneKit K0 pe))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL _ F)) (T'.term (.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL _ F)) (T'.derivation (.id Δ) (T'.toFillL _ F')) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  let B := TestBasisProofs.unionBasis T T'
  have hnd := TestBasisProofs.unionBasis_nodup T T'
  have hpure := TestBasisProofs.unionBasis_pure T T' hP hP'
  obtain ⟨hcov, hcov'⟩ := TestBasisProofs.unionBasis_cover T T'
  obtain ⟨G, hG, aG, E⟩ := replay_spec hK0 T B hnd hpure hP hcov F hF
  obtain ⟨G', hG', aG', E'⟩ := replay_spec hK0 T' B hnd hpure hP' hcov' F' hF'
  have hk : (basisTree B (BoundCtx.Renaming.id Δ)).KeysOK pe .root :=
    TestBasisProofs.keysOK_basis B _ (fun _ _ h => h) [] .root rfl hnd (fun _ _ h => by cases h) hpure
  have R := ReplyQueryProofs.choiceRuns_of_abortEquiv (T.derivation (.id Δ) (T.toFillL _ F))
    (gDeriv _ _ G) (.equiv E)
  have R' := ReplyQueryProofs.choiceRuns_of_abortEquiv (T'.derivation (.id Δ) (T'.toFillL _ F'))
    (gDeriv _ _ G') (.equiv E')
  have core := g_reflect_av hps hK0 hR0 .root _ G G' trivial hk hG hG' aG aG'
    (fun ch htot ρ sep _ => (R ch htot ρ sep).symm.trans
      ((SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ).trans
        (R' ch htot ρ sep)))
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

end Reflect

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpecProofs
