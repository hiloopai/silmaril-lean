module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Defs

/-! # Exact ancestor repeats in the leaves of a shared tree

Leaves are first put in substitution form (`bind_beta`, `term_termR`). A
known-key list assigns values to keys; `termR T F Kn` reads every leaf entry
whose key is known as its value.

At a node with key `e`, adding `e`'s weakened key, known as `e` itself,
changes nothing (`termR_self`). The resulting subtree is the instantiation
at `e` of a hole form `termH`, in which repeats of the key point at a hole
slot threaded through every descendant branch (`termH_bsubst`).
`collapse_hole_left` and `collapse_hole_right` (from `case_known`) then
replace the hole by the payload injection, under the node's own case
(`node_left`, `node_right`). Induction gives `termR_termN`: every ancestor
key is known as its payload injection.

Each leaf then drops its known entries (`subK`, `leaf_norm`), and
`tree_normalize` yields a fill satisfying `FillOK`, to which
`SumTreeProofs.tree_iff` applies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeatProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open QueryReplayProofs (querySubst_slot querySubst_weaken querySubst_typed answerCtx_slot)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Known

variable {n : Nat} {Γ : BoundCtx (Ty α) n}

/-- The query term of a key. -/
@[expose] def keyTerm (k : Query Φ Γ) : Tm Empty Φ n := .op k.op k.arg.term

open Classical in
/-- The value of the first matching known key. -/
@[expose] noncomputable def lookupK : List (Query Φ Γ × Tm Empty Φ n) → Query Φ Γ →
    Option (Tm Empty Φ n)
  | [], _ => none
  | p :: rest, q => if p.1 = q then some p.2 else lookupK rest q

/-- Known keys read one binder deeper. -/
@[expose] def liftK (X : Ty α) (Kn : List (Query Φ Γ × Tm Empty Φ n)) :
    List (Query Φ (Γ.snoc X) × Tm Empty Φ (n + 1)) :=
  Kn.map fun p => (p.1.rename (BoundCtx.Renaming.succ Γ X), p.2.rename Fin.succ)

/-- Leaf substitution: known keys to their values, others to their query
terms. -/
@[expose] noncomputable def knownSubst (Kn : List (Query Φ Γ × Tm Empty Φ n)) :
    {k : Nat} → (Fin k → Query Φ Γ) → Fin (n + k) → Tm Empty Φ n
  | 0, _ => Tm.bv
  | k + 1, q => Fin.cases ((lookupK Kn (q (Fin.last k))).getD (keyTerm (q (Fin.last k))))
      (knownSubst Kn (fun i : Fin k => q i.castSucc))

open Classical in
/-- The same over a context with a hole: known keys are renamed into it, and
the hole key points at the hole. -/
@[expose] noncomputable def holeSubst {m : Nat} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') (h : Fin m) (Kn : List (Query Φ Γ × Tm Empty Φ n))
    (kq : Query Φ Γ) : {k : Nat} → (Fin k → Query Φ Γ) → Fin (n + k) → Tm Empty Φ m
  | 0, _ => fun j => .bv (W.toFun j)
  | k + 1, q => Fin.cases
      (match lookupK Kn (q (Fin.last k)) with
        | some v => v.rename W.toFun
        | none => if kq = q (Fin.last k) then .bv h else (keyTerm (q (Fin.last k))).rename W.toFun)
      (holeSubst W h Kn kq (fun i : Fin k => q i.castSucc))

open Classical in
omit [HasEff Φ ε] in
theorem lookupK_append (Kn : List (Query Φ Γ × Tm Empty Φ n)) (kq : Query Φ Γ)
    (v : Tm Empty Φ n) (x : Query Φ Γ) :
    lookupK (Kn ++ [(kq, v)]) x =
      match lookupK Kn x with
      | some w => some w
      | none => if kq = x then some v else none := by
  induction Kn with
  | nil => simp [lookupK]
  | cons p rest ih =>
    simp only [List.cons_append, lookupK]
    split
    · rfl
    · exact ih

open Classical in
omit [HasEff Φ ε] in
theorem holeSubst_bsubst {m : Nat} {Γ' : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
    (h : Fin m) (Kn : List (Query Φ Γ × Tm Empty Φ n)) (kq : Query Φ Γ)
    (τ : Fin m → Tm Empty Φ n) (hτ : ∀ i, τ (W.toFun i) = .bv i) :
    {k : Nat} → (q : Fin k → Query Φ Γ) →
      ∀ j, (holeSubst W h Kn kq q j).bsubst τ = knownSubst (Kn ++ [(kq, τ h)]) q j
  | 0, _, j => hτ j
  | k + 1, q, j => by
    cases j using Fin.cases with
    | zero =>
      change (match lookupK Kn (q (Fin.last k)) with
          | some v => v.rename W.toFun
          | none => if kq = q (Fin.last k) then .bv h
              else (keyTerm (q (Fin.last k))).rename W.toFun).bsubst τ =
        (lookupK (Kn ++ [(kq, τ h)]) (q (Fin.last k))).getD (keyTerm (q (Fin.last k)))
      rw [lookupK_append]
      have back : ∀ t : Tm Empty Φ n, (t.rename W.toFun).bsubst τ = t := fun t => by
        rw [Tm.bsubst_rename]
        exact (Tm.bsubst_congr (fun i => hτ i) t).trans (Tm.bsubst_id t)
      rcases lookupK Kn (q (Fin.last k)) with _ | w
      · dsimp only
        by_cases hk : kq = q (Fin.last k)
        · simp only [hk, ite_true, Option.getD_some]
          rfl
        · simp only [hk, ite_false, Option.getD_none]
          exact back _
      · exact back w
    | succ j => exact holeSubst_bsubst W h Kn kq τ hτ (fun i : Fin k => q i.castSucc) j

omit [HasEff Φ ε] in
theorem lookupK_self (Ex : List (Query Φ Γ × Tm Empty Φ n)) (hEx : ∀ p ∈ Ex, p.2 = keyTerm p.1)
    (x : Query Φ Γ) : (lookupK Ex x).getD (keyTerm x) = keyTerm x := by
  induction Ex with
  | nil => rfl
  | cons p rest ih =>
    simp only [lookupK]
    split
    · next h =>
      rw [Option.getD_some, hEx p List.mem_cons_self, h]
    · exact ih (fun p hp => hEx p (List.mem_cons_of_mem _ hp))

omit [HasEff Φ ε] in
theorem lookupK_append_self (Ex : List (Query Φ Γ × Tm Empty Φ n))
    (hEx : ∀ p ∈ Ex, p.2 = keyTerm p.1) (Kn : List (Query Φ Γ × Tm Empty Φ n)) (x : Query Φ Γ) :
    (lookupK (Kn ++ Ex) x).getD (keyTerm x) = (lookupK Kn x).getD (keyTerm x) := by
  induction Kn with
  | nil => exact lookupK_self Ex hEx x
  | cons p rest ih =>
    simp only [List.cons_append, lookupK]
    split
    · rfl
    · exact ih

omit [HasEff Φ ε] in
/-- Known self-keys change nothing. -/
theorem knownSubst_self (Kn Ex : List (Query Φ Γ × Tm Empty Φ n))
    (hEx : ∀ p ∈ Ex, p.2 = keyTerm p.1) : {k : Nat} → (q : Fin k → Query Φ Γ) →
      ∀ j, knownSubst (Kn ++ Ex) q j = knownSubst Kn q j
  | 0, _, _ => rfl
  | k + 1, q, j => by
    cases j using Fin.cases with
    | zero => exact lookupK_append_self Ex hEx Kn _
    | succ j => exact knownSubst_self Kn Ex hEx (fun i : Fin k => q i.castSucc) j

end Known

section Terms

/-- The tree with every leaf in substitution form and known keys read as
their values. -/
@[expose] noncomputable def termR : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) →
    {C : Ty α} → T.Fill C → List (Query Φ Γ × Tm Empty Φ n) → Tm Empty Φ n
  | _, _, .leaf, _, F, Kn => F.body.bsubst (knownSubst Kn F.q)
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op f arg.term) (termR l F.1 (liftK A Kn)) (termR r F.2 (liftK B Kn))

/-- The same over a context with a hole for `kq`. -/
@[expose] noncomputable def termH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) →
    {C : Ty α} → T.Fill C → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → BoundCtx.Renaming Γ Γ' →
    Fin m → List (Query Φ Γ × Tm Empty Φ n) → Query Φ Γ → Tm Empty Φ m
  | _, _, .leaf, _, F, _, _, W, h, Kn, kq => F.body.bsubst (holeSubst W h Kn kq F.q)
  | _, Γ, .node f arg (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq =>
      .case (.op f ((arg.rename W).term))
        (termH l F.1 (W.up A) h.succ (liftK A Kn) (kq.rename (BoundCtx.Renaming.succ Γ A)))
        (termH r F.2 (W.up B) h.succ (liftK B Kn) (kq.rename (BoundCtx.Renaming.succ Γ B)))

/-- The tree with every ancestor key known as its payload injection. -/
@[expose] noncomputable def termN : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) →
    {C : Ty α} → T.Fill C → List (Query Φ Γ × Tm Empty Φ n) → Tm Empty Φ n
  | _, _, .leaf, _, F, Kn => F.body.bsubst (knownSubst Kn F.q)
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op f arg.term)
        (termN l F.1 (liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))]))
        (termN r F.2 (liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))]))

omit [HasEff Φ ε] in
/-- Filling the hole instantiates the known value of its key. -/
theorem termH_bsubst : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') →
    (h : Fin m) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (kq : Query Φ Γ) →
    (τ : Fin m → Tm Empty Φ n) → (∀ i, τ (W.toFun i) = .bv i) →
      (termH T F W h Kn kq).bsubst τ = termR T F (Kn ++ [(kq, τ h)])
  | _, _, .leaf, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    change (F.body.bsubst (holeSubst W h Kn kq F.q)).bsubst τ = _
    rw [Tm.bsubst_comp]
    exact Tm.bsubst_congr (fun j => holeSubst_bsubst W h Kn kq τ hτ F.q j) _
  | _, Γ, .node f arg (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    have up : ∀ X : Ty α, ∀ i, Tm.upSub τ ((W.up X).toFun i) = .bv i := fun X i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (τ (W.toFun i)) = _
        rw [hτ]
        rfl
    have harg : ((arg.rename W).term : Tm Empty Φ _).bsubst τ = arg.term := by
      rw [Symbol.rename_term, Tm.bsubst_rename]
      exact (Tm.bsubst_congr (fun i => hτ i) _).trans (Tm.bsubst_id _)
    change Tm.case (.op f (((arg.rename W).term : Tm Empty Φ _).bsubst τ))
      ((termH l F.1 (W.up A) h.succ (liftK A Kn) _).bsubst (Tm.upSub τ))
      ((termH r F.2 (W.up B) h.succ (liftK B Kn) _).bsubst (Tm.upSub τ)) = _
    rw [harg, termH_bsubst l F.1 (W.up A) h.succ (liftK A Kn) _ (Tm.upSub τ) (up A),
      termH_bsubst r F.2 (W.up B) h.succ (liftK B Kn) _ (Tm.upSub τ) (up B)]
    change _ = Tm.case _ (termR l F.1 (liftK A (Kn ++ [(kq, τ h)])))
      (termR r F.2 (liftK B (Kn ++ [(kq, τ h)])))
    simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    rfl

omit [HasEff Φ ε] in
theorem liftK_self {n : Nat} {Γ : BoundCtx (Ty α) n} (X : Ty α)
    (Ex : List (Query Φ Γ × Tm Empty Φ n)) (hEx : ∀ p ∈ Ex, p.2 = keyTerm p.1) :
    ∀ p ∈ liftK X Ex, p.2 = keyTerm p.1 := by
  intro p hp
  simp only [liftK, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  simp only [hEx p₀ hp₀, keyTerm, Query.rename, Symbol.rename_term]
  rfl

omit [HasEff Φ ε] in
/-- Known self-keys change nothing in a whole tree. -/
theorem termR_self : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → (Kn Ex : List (Query Φ Γ × Tm Empty Φ n)) →
    (∀ p ∈ Ex, p.2 = keyTerm p.1) → termR T F (Kn ++ Ex) = termR T F Kn
  | _, _, .leaf, _, F, Kn, Ex, hEx =>
    congrArg (Tm.bsubst · F.body) (funext (knownSubst_self Kn Ex hEx F.q))
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn, Ex, hEx => by
    change Tm.case _ (termR l F.1 (liftK A (Kn ++ Ex))) (termR r F.2 (liftK B (Kn ++ Ex))) = _
    rw [show liftK A (Kn ++ Ex) = liftK A Kn ++ liftK A Ex from List.map_append ..,
      show liftK B (Kn ++ Ex) = liftK B Kn ++ liftK B Ex from List.map_append ..,
      termR_self l F.1 _ _ (liftK_self A Ex hEx), termR_self r F.2 _ _ (liftK_self B Ex hEx)]
    rfl

end Terms

section Typing

variable {n : Nat} {Γ : BoundCtx (Ty α) n}

/-- Every known value has its key's result type. -/
@[expose] def TypedK (Kn : List (Query Φ Γ × Tm Empty Φ n)) : Prop :=
  ∀ p ∈ Kn, HasType Φ Γ₀ Γ p.2 (instrTrg (τ := Ty α) p.1.op)

omit [HasEff Φ ε] in
theorem lookupK_typed {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) {x : Query Φ Γ}
    {v : Tm Empty Φ n} (h : lookupK Kn x = some v) :
    HasType Φ Γ₀ Γ v (instrTrg (τ := Ty α) x.op) := by
  induction Kn with
  | nil => cases h
  | cons p rest ih =>
    simp only [lookupK] at h
    split at h
    · next hp =>
      cases h
      rw [← hp]
      exact hK p List.mem_cons_self
    · exact ih (fun p hp => hK p (List.mem_cons_of_mem _ hp)) h

omit [HasEff Φ ε] in
theorem keyTerm_typed (x : Query Φ Γ) :
    HasType Φ Γ₀ Γ (keyTerm x) (instrTrg (τ := Ty α) x.op) :=
  (Derivation.op (f := x.op) x.arg.derivation : Derivation Φ Γ₀ Γ _ _).toHasType

omit [HasEff Φ ε] in
theorem liftK_typed (X : Ty α) {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) :
    TypedK (liftK X Kn) := by
  intro p hp
  simp only [liftK, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  exact (hK p₀ hp₀).rename (BoundCtx.Renaming.succ Γ X)

omit [HasEff Φ ε] in
theorem knownSubst_typed {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) :
    {k : Nat} → (q : Fin k → Query Φ Γ) →
      TypedSubst (Γ := Γ₀) (answerCtx Γ q) Γ (knownSubst Kn q)
  | 0, _ => fun _ => .bv
  | k + 1, q => by
    intro j
    cases j using Fin.cases with
    | zero =>
      change HasType Φ Γ₀ Γ ((lookupK Kn (q (Fin.last k))).getD (keyTerm (q (Fin.last k))))
        (instrTrg (τ := Ty α) (q (Fin.last k)).op)
      rcases h : lookupK Kn (q (Fin.last k)) with _ | v
      · exact keyTerm_typed _
      · exact lookupK_typed hK h
    | succ j => exact knownSubst_typed hK (fun i : Fin k => q i.castSucc) j

open Classical in
omit [HasEff Φ ε] in
theorem holeSubst_typed {m : Nat} {Γ' : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
    {h : Fin m} {Kn : List (Query Φ Γ × Tm Empty Φ n)} {kq : Query Φ Γ}
    (hh : Γ'.get h = instrTrg (τ := Ty α) kq.op) (hK : TypedK Kn) :
    {k : Nat} → (q : Fin k → Query Φ Γ) →
      TypedSubst (Γ := Γ₀) (answerCtx Γ q) Γ' (holeSubst W h Kn kq q)
  | 0, _ => fun j => by
    change HasType Φ Γ₀ Γ' (.bv (W.toFun j)) (Γ.get j)
    rw [← W.typed j]
    exact .bv
  | k + 1, q => by
    intro j
    cases j using Fin.cases with
    | zero =>
      change HasType Φ Γ₀ Γ' (match lookupK Kn (q (Fin.last k)) with
          | some v => v.rename W.toFun
          | none => if kq = q (Fin.last k) then .bv h
              else (keyTerm (q (Fin.last k))).rename W.toFun)
        (instrTrg (τ := Ty α) (q (Fin.last k)).op)
      rcases hl : lookupK Kn (q (Fin.last k)) with _ | v
      · dsimp only
        split
        · next he =>
          rw [← he, ← hh]
          exact .bv
        · exact (keyTerm_typed _).rename W
      · exact (lookupK_typed hK hl).rename W
    | succ j => exact holeSubst_typed W hh hK (fun i : Fin k => q i.castSucc) j

/-- Node operators of a tree are declared pure. -/
@[expose] def NodesPure (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → SumTree Φ Γ → Prop
  | _, _, .leaf => True
  | _, _, .node f _ _ l r => IsPure pe f ∧ NodesPure pe l ∧ NodesPure pe r

omit [HasEff Φ ε] in
theorem termR_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn →
      HasType Φ Γ₀ Γ (termR T F Kn) C
  | _, _, .leaf, _, F, _, hK => F.deriv.toHasType.bsubst (knownSubst_typed hK F.q)
  | _, _, .node _ arg htrg l r, _, F, _, hK =>
    .case (opDerivation htrg arg.derivation).toHasType (termR_typed l F.1 (liftK_typed _ hK))
      (termR_typed r F.2 (liftK_typed _ hK))

omit [HasEff Φ ε] in
theorem termH_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') →
    {h : Fin m} → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → {kq : Query Φ Γ} →
    Γ'.get h = instrTrg (τ := Ty α) kq.op → TypedK Kn → HasType Φ Γ₀ Γ' (termH T F W h Kn kq) C
  | _, _, .leaf, _, F, _, _, W, _, _, _, hh, hK =>
    F.deriv.toHasType.bsubst (holeSubst_typed W hh hK F.q)
  | _, _, .node _ arg htrg l r, _, F, _, _, W, _, _, _, hh, hK =>
    .case (opDerivation htrg (arg.rename W).derivation).toHasType
      (termH_typed l F.1 (W.up _) hh (liftK_typed _ hK))
      (termH_typed r F.2 (W.up _) hh (liftK_typed _ hK))

omit [HasEff Φ ε] in
theorem termN_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn →
      HasType Φ Γ₀ Γ (termN T F Kn) C
  | _, _, .leaf, _, F, _, hK => F.deriv.toHasType.bsubst (knownSubst_typed hK F.q)
  | _, _, .node f arg htrg l r, _, F, _, hK => by
    refine .case (opDerivation htrg arg.derivation).toHasType (termN_typed l F.1 ?_)
      (termN_typed r F.2 ?_)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact liftK_typed _ hK p hp
      · rw [List.mem_singleton] at hp
        subst hp
        change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
        rw [htrg]
        exact .inl .bv
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact liftK_typed _ hK p hp
      · rw [List.mem_singleton] at hp
        subst hp
        change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
        rw [htrg]
        exact .inr .bv

end Typing

section Collapse

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

omit [HasEff Φ ε] in
theorem keyTerm_branchKey (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (X : Ty α) :
    keyTerm (branchKey f arg X) = (Tm.op f arg.term : Tm Empty Φ n).rename Fin.succ := by
  change Tm.op f ((arg.rename (BoundCtx.Renaming.succ Γ X)).term) = _
  rw [Symbol.rename_term]
  rfl

omit [HasEff Φ ε] in
theorem known_left_typed (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {Kn : List (Query Φ Γ × Tm Empty Φ n)}
    (hK : TypedK Kn) : TypedK (liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))]) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact liftK_typed _ hK p hp
  · rw [List.mem_singleton] at hp
    subst hp
    change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
    rw [htrg]
    exact .inl .bv

omit [HasEff Φ ε] in
theorem known_right_typed (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {Kn : List (Query Φ Γ × Tm Empty Φ n)}
    (hK : TypedK Kn) : TypedK (liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))]) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact liftK_typed _ hK p hp
  · rw [List.mem_singleton] at hp
    subst hp
    change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
    rw [htrg]
    exact .inr .bv

/-- **Left node collapse.** Under a node's case, every repeat of its key in
the whole left subtree is read as the left payload injection. The hole form
threads a slot through every descendant branch; `case_known` justifies the
replacement only under the node's own case. -/
theorem node_left (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (l : SumTree Φ (Γ.snoc A)) (F : l.Fill C)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) {R : Tm Empty Φ (n + 1)}
    (tR : HasType Φ Γ₀ (Γ.snoc B) R C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) (termR l F (liftK A Kn)) R)
      (.case (.op f arg.term) (termR l F (liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))])) R)
      C := by
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have hself : termR l F (liftK A Kn) =
      termR l F (liftK A Kn ++ [(branchKey f arg A, (Tm.op f arg.term).rename Fin.succ)]) :=
    (termR_self l F _ _ (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (keyTerm_branchKey arg A).symm)).symm
  let W := BoundCtx.Renaming.succ (Γ.snoc A) (.coprod A B)
  have hz : ∀ z : Tm Empty Φ (n + 1),
      Tm.instantiate (termH l F W 0 (liftK A Kn) (branchKey f arg A)) z =
        termR l F (liftK A Kn ++ [(branchKey f arg A, z)]) := fun z =>
    termH_bsubst l F W 0 (liftK A Kn) (branchKey f arg A)
      (Fin.cases (motive := fun _ => Tm Empty Φ (n + 1)) z Tm.bv) (fun _ => rfl)
  have tS := termH_typed l F W (h := 0) (kq := branchKey f arg A) htrg.symm (liftK_typed A hK)
  rw [hself, ← hz, ← hz]
  exact AdaptiveMixedProofs.collapse_hole_left pe' te tS tR

/-- **Right node collapse.** -/
theorem node_right (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (r : SumTree Φ (Γ.snoc B)) (F : r.Fill C)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) {L : Tm Empty Φ (n + 1)}
    (tL : HasType Φ Γ₀ (Γ.snoc A) L C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) L (termR r F (liftK B Kn)))
      (.case (.op f arg.term) L (termR r F (liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))])))
      C := by
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have hself : termR r F (liftK B Kn) =
      termR r F (liftK B Kn ++ [(branchKey f arg B, (Tm.op f arg.term).rename Fin.succ)]) :=
    (termR_self r F _ _ (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (keyTerm_branchKey arg B).symm)).symm
  let W := BoundCtx.Renaming.succ (Γ.snoc B) (.coprod A B)
  have hz : ∀ z : Tm Empty Φ (n + 1),
      Tm.instantiate (termH r F W 0 (liftK B Kn) (branchKey f arg B)) z =
        termR r F (liftK B Kn ++ [(branchKey f arg B, z)]) := fun z =>
    termH_bsubst r F W 0 (liftK B Kn) (branchKey f arg B)
      (Fin.cases (motive := fun _ => Tm Empty Φ (n + 1)) z Tm.bv) (fun _ => rfl)
  have tS := termH_typed r F W (h := 0) (kq := branchKey f arg B) htrg.symm (liftK_typed B hK)
  rw [hself, ← hz, ← hz]
  exact AdaptiveMixedProofs.collapse_hole_right pe' te tL tS

/-- **Whole-tree normalization.** With every node operator declared pure,
every leaf repeat of every ancestor key is natively its payload injection. -/
theorem termR_termN : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn → NodesPure pe T →
      Equiv pe Γ₀ Γ (termR T F Kn) (termN T F Kn) C
  | _, _, .leaf, _, F, _, hK, _ => .refl (termR_typed .leaf F hK)
  | _, _, .node f arg htrg l r, _, F, Kn, hK, hP => by
    obtain ⟨hf, hl, hr⟩ := hP
    have kl := known_left_typed htrg arg hK
    have kr := known_right_typed htrg arg hK
    have te : HasType Φ Γ₀ _ (.op f arg.term) _ := (opDerivation htrg arg.derivation).toHasType
    exact ((node_left hf htrg arg l F.1 hK (termR_typed r F.2 (liftK_typed _ hK))).trans
      (node_right hf htrg arg r F.2 hK (termR_typed l F.1 kl))).trans
      (Equiv.case (.refl te) (termR_termN l F.1 kl hl) (termR_termN r F.2 kr hr))

end Collapse

section Fill

variable {N : Nat} {Γ : BoundCtx (Ty α) N}

omit [HasEff Φ ε] in
theorem lookupK_cons_eq {p : Query Φ Γ × Tm Empty Φ N} {rest : List (Query Φ Γ × Tm Empty Φ N)}
    {x : Query Φ Γ} (h : p.1 = x) : lookupK (p :: rest) x = some p.2 := by
  simp only [lookupK, h, ite_true]

omit [HasEff Φ ε] in
theorem lookupK_cons_ne {p : Query Φ Γ × Tm Empty Φ N} {rest : List (Query Φ Γ × Tm Empty Φ N)}
    {x : Query Φ Γ} (h : p.1 ≠ x) : lookupK (p :: rest) x = lookupK rest x := by
  simp only [lookupK, h, ite_false]

omit [HasEff Φ ε] in
theorem lookupK_mem : {Kn : List (Query Φ Γ × Tm Empty Φ N)} → {x : Query Φ Γ} →
    {v : Tm Empty Φ N} → lookupK Kn x = some v → (x, v) ∈ Kn
  | [], _, _, h => by cases h
  | p :: rest, x, v, h => by
    simp only [lookupK] at h
    split at h
    · next hp =>
      cases h
      rw [← hp]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupK_mem h)

omit [HasEff Φ ε] in
theorem lookupK_none : {Kn : List (Query Φ Γ × Tm Empty Φ N)} → {x : Query Φ Γ} →
    lookupK Kn x = none → x ∉ Kn.map Prod.fst
  | [], _, _ => List.not_mem_nil
  | p :: rest, x, h => by
    simp only [lookupK] at h
    split at h
    · cases h
    · next hp =>
      rw [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => hp e.symm, lookupK_none h⟩

omit [HasEff Φ ε] in
theorem knownSubst_nil : {k : Nat} → (q : Fin k → Query Φ Γ) →
    ∀ j, knownSubst ([] : List (Query Φ Γ × Tm Empty Φ N)) q j = querySubst q j
  | 0, _, _ => rfl
  | k + 1, q, j => by
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact knownSubst_nil (fun i : Fin k => q i.castSucc) j

/-- Read a list into its unknown entries `K`: entries located by `μ` go to
their answers in `K`, and known entries go to their known values. -/
@[expose] noncomputable def subK {m : Nat} (K : Fin m → Query Φ Γ)
    (Kn : List (Query Φ Γ × Tm Empty Φ N)) :
    {k : Nat} → (Fin k → Query Φ Γ) → (Fin k → Option (Fin m)) → Fin (N + k) → Tm Empty Φ (N + m)
  | 0, _, _ => fun j => .bv ((answerWeaken Γ K).toFun j)
  | k + 1, q, μ => Fin.cases
      (match μ (Fin.last k) with
        | some j => .bv (answerSlot N j)
        | none => ((lookupK Kn (q (Fin.last k))).getD (keyTerm (q (Fin.last k)))).rename
            (answerWeaken Γ K).toFun)
      (subK K Kn (fun i : Fin k => q i.castSucc) (fun i => μ i.castSucc))

omit [HasEff Φ ε] in
theorem subK_bsubst {m : Nat} (K : Fin m → Query Φ Γ) (Kn : List (Query Φ Γ × Tm Empty Φ N)) :
    {k : Nat} → (q : Fin k → Query Φ Γ) → (μ : Fin k → Option (Fin m)) →
    (∀ i j, μ i = some j → K j = q i ∧ lookupK Kn (q i) = none) →
      ∀ j, (subK K Kn q μ j).bsubst (querySubst K) = knownSubst Kn q j
  | 0, _, _, _, j => querySubst_weaken K j
  | k + 1, q, μ, hs, j => by
    cases j using Fin.cases with
    | zero =>
      change (match μ (Fin.last k) with
          | some j => (Tm.bv (answerSlot N j) : Tm Empty Φ (N + m))
          | none => ((lookupK Kn (q (Fin.last k))).getD (keyTerm (q (Fin.last k)))).rename
              (answerWeaken Γ K).toFun).bsubst (querySubst K) =
        (lookupK Kn (q (Fin.last k))).getD (keyTerm (q (Fin.last k)))
      rcases hμ : μ (Fin.last k) with _ | j
      · dsimp only
        rw [Tm.bsubst_rename]
        exact (Tm.bsubst_congr (fun i => querySubst_weaken K i) _).trans (Tm.bsubst_id _)
      · obtain ⟨hK, hl⟩ := hs _ _ hμ
        change querySubst K (answerSlot N j) = _
        rw [querySubst_slot, hl, hK]
        rfl
    | succ j =>
      exact subK_bsubst K Kn (fun i : Fin k => q i.castSucc) (fun i => μ i.castSucc)
        (fun i => hs i.castSucc) j

omit [HasEff Φ ε] in
theorem subK_typed {m : Nat} (K : Fin m → Query Φ Γ) {Kn : List (Query Φ Γ × Tm Empty Φ N)}
    (hK : TypedK Kn) : {k : Nat} → (q : Fin k → Query Φ Γ) → (μ : Fin k → Option (Fin m)) →
    (∀ i j, μ i = some j → K j = q i) →
      TypedSubst (Γ := Γ₀) (answerCtx Γ q) (answerCtx Γ K) (subK K Kn q μ)
  | 0, _, _, _ => fun j => by
    have := (answerWeaken Γ K).typed j
    show HasType Φ Γ₀ _ (.bv _) (Γ.get j)
    rw [← this]
    exact .bv
  | k + 1, q, μ, hs => by
    intro j
    cases j using Fin.cases with
    | zero =>
      change HasType Φ Γ₀ _ (match μ (Fin.last k) with
          | some j => (Tm.bv (answerSlot N j) : Tm Empty Φ (N + m))
          | none => ((lookupK Kn (q (Fin.last k))).getD (keyTerm (q (Fin.last k)))).rename
              (answerWeaken Γ K).toFun) (instrTrg (τ := Ty α) (q (Fin.last k)).op)
      rcases hμ : μ (Fin.last k) with _ | j
      · dsimp only
        rcases hl : lookupK Kn (q (Fin.last k)) with _ | v
        · exact (keyTerm_typed _).rename (answerWeaken Γ K)
        · exact (lookupK_typed hK hl).rename (answerWeaken Γ K)
      · have := answerCtx_slot K j
        rw [hs _ _ hμ] at this
        rw [← this]
        exact .bv
    | succ j =>
      exact subK_typed K hK (fun i : Fin k => q i.castSucc) (fun i => μ i.castSucc)
        (fun i => hs i.castSucc) j

theorem subK_prodCalls {m : Nat} (K : Fin m → Query Φ Γ) {Kn : List (Query Φ Γ × Tm Empty Φ N)}
    (hP : ∀ p ∈ Kn, ProdCalls (α := α) pe p.2) : {k : Nat} → (q : Fin k → Query Φ Γ) →
    (μ : Fin k → Option (Fin m)) → (∀ i, μ i = none → lookupK Kn (q i) ≠ none) →
      ∀ j, ProdCalls (α := α) pe (subK K Kn q μ j)
  | 0, _, _, _, _ => trivial
  | k + 1, q, μ, hn, j => by
    cases j using Fin.cases with
    | zero =>
      change ProdCalls pe (match μ (Fin.last k) with
          | some j => (Tm.bv (answerSlot N j) : Tm Empty Φ (N + m))
          | none => ((lookupK Kn (q (Fin.last k))).getD (keyTerm (q (Fin.last k)))).rename
              (answerWeaken Γ K).toFun)
      rcases hμ : μ (Fin.last k) with _ | j
      · dsimp only
        rcases hl : lookupK Kn (q (Fin.last k)) with _ | v
        · exact absurd hl (hn _ hμ)
        · exact QueryReplayProofs.prodCalls_rename _ (hP _ (lookupK_mem hl))
      · trivial
    | succ j =>
      exact subK_prodCalls K hP (fun i : Fin k => q i.castSucc) (fun i => μ i.castSucc)
        (fun i => hn i.castSucc) j

omit [HasEff Φ ε] in
/-- Every list splits into the known entries and a duplicate-free list `K`
of the unknown ones. -/
theorem filter_known (Kn : List (Query Φ Γ × Tm Empty Φ N)) {k : Nat} (q : Fin k → Query Φ Γ) :
    ∃ (m : Nat) (K : Fin m → Query Φ Γ) (μ : Fin k → Option (Fin m)),
      (∀ j, lookupK Kn (K j) = none ∧ ∃ i, q i = K j) ∧
      (∀ i j, μ i = some j → K j = q i ∧ lookupK Kn (q i) = none) ∧
      (∀ i, μ i = none → lookupK Kn (q i) ≠ none) := by
  classical
  let L := (List.ofFn q).filter (fun x => decide (lookupK Kn x = none))
  obtain ⟨m, K, _, hcov, hmem⟩ := BlocksProofs.list_keys L
  have inL : ∀ i, lookupK Kn (q i) = none → q i ∈ L := fun i h => by
    simp only [L, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
    exact ⟨⟨i, rfl⟩, h⟩
  let μ : Fin k → Option (Fin m) := fun i =>
    if h : lookupK Kn (q i) = none then some (hcov _ (inL i h)).choose else none
  refine ⟨m, K, μ, fun j => ?_, fun i j hij => ?_, fun i hi => ?_⟩
  · have := hmem j
    simp only [L, List.mem_filter, List.mem_ofFn, decide_eq_true_eq] at this
    exact ⟨this.2, this.1⟩
  · simp only [μ] at hij
    split at hij
    · next h =>
      cases hij
      exact ⟨(hcov _ (inL i h)).choose_spec, h⟩
    · cases hij
  · simp only [μ] at hi
    split at hi
    · cases hi
    · assumption

/-- **Leaf normalization.** A leaf in substitution form with known entries
is natively the binding of its unknown entries. -/
theorem leaf_norm {C : Ty α} (F : LeafFill Φ Γ C) {Kn : List (Query Φ Γ × Tm Empty Φ N)}
    (hK : TypedK Kn) (hP : ∀ p ∈ Kn, ProdCalls (α := α) pe p.2)
    (hq : ∀ i, IsPure pe (F.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (F.q i).op))
    (hb : ProdCalls (α := α) pe F.body) :
    ∃ F' : LeafFill Φ Γ C,
      Equiv pe Γ₀ Γ (F.body.bsubst (knownSubst Kn F.q)) (bindQueries F'.q F'.body) C ∧
      (∀ j, F'.q j ∉ Kn.map Prod.fst ∧ IsPure pe (F'.q j).op ∧
        ¬ ProdTy (instrTrg (τ := Ty α) (F'.q j).op)) ∧ ProdCalls (α := α) pe F'.body := by
  obtain ⟨m, K, μ, hKn, hs, hn⟩ := filter_known Kn F.q
  have tb := F.deriv.toHasType.bsubst (subK_typed K hK F.q μ (fun i j h => (hs i j h).1))
  obtain ⟨d⟩ := Derivation.ofHasType tb
  have gK : ∀ j, IsPure pe (K j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K j).op) := fun j => by
    obtain ⟨_, i, hi⟩ := hKn j
    exact hi ▸ hq i
  refine ⟨⟨m, K, _, d⟩, ?_, fun j => ⟨lookupK_none (hKn j).1, gK j⟩,
    AdaptiveMixedProofs.prodCalls_bsubst (subK_prodCalls K hP F.q μ hn) hb⟩
  have E := QueryReplayProofs.bind_beta K (fun j => (gK j).1) tb
  change Equiv pe Γ₀ Γ _ (bindQueries K (F.body.bsubst (subK K Kn F.q μ))) C
  rw [Tm.bsubst_comp] at E
  rw [Tm.bsubst_congr (fun j => subK_bsubst K Kn F.q μ hs j) F.body] at E
  exact E.symm

end Fill

section Tree

omit [HasEff Φ ε] in
theorem liftK_keys {n : Nat} {Γ : BoundCtx (Ty α) n} (X : Ty α)
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) :
    (liftK X Kn).map Prod.fst = (Kn.map Prod.fst).map (Query.rename (BoundCtx.Renaming.succ Γ X)) := by
  simp only [liftK, List.map_map]
  rfl

theorem liftK_prodCalls {n : Nat} {Γ : BoundCtx (Ty α) n} (X : Ty α)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hP : ∀ p ∈ Kn, ProdCalls (α := α) pe p.2) :
    ∀ p ∈ liftK X Kn, ProdCalls (α := α) pe p.2 := by
  intro p hp
  simp only [liftK, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  exact QueryReplayProofs.prodCalls_rename _ (hP p₀ hp₀)

/-- **Tree normalization.** Along a path whose ancestor keys are known as
values, the normalized tree is natively a filled tree whose leaf lists avoid
the ancestor keys. -/
theorem tree_norm : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → (P : TreePath Φ Γ) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} →
    Kn.map Prod.fst = P.keys → TypedK Kn → (∀ p ∈ Kn, ProdCalls (α := α) pe p.2) →
    T.LeafOK pe F → ∃ F' : T.Fill C, Equiv pe Γ₀ Γ (termN T F Kn) (T.term F') C ∧ T.FillOK pe P F'
  | _, _, .leaf, _, F, P, Kn, hkeys, hK, hP, hF => by
    obtain ⟨F', E, hq, hb⟩ := leaf_norm F hK hP hF.1 hF.2
    refine ⟨F', E, fun i => ?_, hb⟩
    obtain ⟨hn, hpure⟩ := hq i
    exact ⟨hkeys ▸ hn, hpure⟩
  | _, Γ, .node f arg (A := A) (B := B) htrg l r, _, F, P, Kn, hkeys, hK, hP, hF => by
    have kl : (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ (_ + 1)))]).map Prod.fst =
        (P.left f arg htrg).keys := by
      rw [List.map_append, liftK_keys, hkeys]
      rfl
    have kr : (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ (_ + 1)))]).map Prod.fst =
        (P.right f arg htrg).keys := by
      rw [List.map_append, liftK_keys, hkeys]
      rfl
    have pl : ∀ p ∈ liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))], ProdCalls (α := α) pe p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact liftK_prodCalls A hP p hp
      · rw [List.mem_singleton] at hp
        subst hp
        trivial
    have pr : ∀ p ∈ liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))], ProdCalls (α := α) pe p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact liftK_prodCalls B hP p hp
      · rw [List.mem_singleton] at hp
        subst hp
        trivial
    obtain ⟨Fl, El, hl⟩ := tree_norm l F.1 (P.left f arg htrg) kl (known_left_typed htrg arg hK) pl hF.1
    obtain ⟨Fr, Er, hr⟩ := tree_norm r F.2 (P.right f arg htrg) kr (known_right_typed htrg arg hK) pr
      hF.2
    exact ⟨(Fl, Fr), Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) El Er, hl, hr⟩

/-- Leaves in substitution form. -/
theorem term_termR : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : SumTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → T.LeafOK pe F → Equiv pe Γ₀ Γ (T.term F) (termR T F []) C
  | _, _, .leaf, _, F, hF => by
    have E := QueryReplayProofs.bind_beta F.q (fun i => (hF.1 i).1) F.deriv.toHasType
    change Equiv pe Γ₀ _ _ (F.body.bsubst (knownSubst [] F.q)) _
    rw [Tm.bsubst_congr (knownSubst_nil F.q) F.body]
    exact E
  | _, _, .node _ arg htrg l r, _, F, hF =>
    Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) (term_termR l F.1 hF.1)
      (term_termR r F.2 hF.2)

theorem nodesPure_of_keysOK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) →
    (T : SumTree Φ Γ) → T.KeysOK pe P → NodesPure pe T
  | _, _, _, .leaf, _ => trivial
  | _, _, P, .node f arg htrg l r, hk => by
    obtain ⟨hf, _, hl, hr⟩ := hk
    exact ⟨hf, nodesPure_of_keysOK _ l hl, nodesPure_of_keysOK _ r hr⟩

/-- **Whole-tree normalization.** A filled tree with node keys distinct from
their ancestors is natively a filled tree whose leaf lists avoid the
ancestor keys, with every leaf repeat read as its payload injection. -/
theorem tree_normalize {n : Nat} {Δ : BoundCtx (Ty α) n} (T : SumTree Φ Δ) {C : Ty α}
    (F : T.Fill C) (hk : T.KeysOK pe .root) (hF : T.LeafOK pe F) :
    ∃ F' : T.Fill C, Equiv pe Γ₀ Δ (T.term F) (T.term F') C ∧ T.FillOK pe .root F' := by
  obtain ⟨F', E, hF'⟩ := tree_norm T F .root (Kn := []) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) hF
  exact ⟨F', ((term_termR T F hF).trans (termR_termN T F (fun _ h => by cases h)
    (nodesPure_of_keysOK _ T hk))).trans E, hF'⟩

/-- **Completeness with leaf repeats of ancestor keys.** -/
theorem tree_repeats_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : SumTree Φ Δ) {C : Ty α} (F F' : T.Fill C) (hk : T.KeysOK pe .root) (hF : T.LeafOK pe F)
    (hF' : T.LeafOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨G, E, hG⟩ := tree_normalize T F hk hF
  obtain ⟨G', E', hG'⟩ := tree_normalize T F' hk hF'
  have valid : ValidAt pe (T.derivation G) (T.derivation G') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _ (T.derivation F) (.equiv E.symm)) h)
      (validAt_of_abortEquiv _ _ (.equiv E'))
  have core := (SumTreeProofs.tree_iff hps T G G' hk hG hG').mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

end Tree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeatProofs
