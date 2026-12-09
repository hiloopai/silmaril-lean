module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Exit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Generators.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Rename.Thms

/-! # Proofs: native replay of a reachable-ranked flat table to its structured expansion -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Region (HasType ValueBranches cfgEntryContinuations)
open Region.Paper
open Silmaril.DeBruijn (lift)
open Morphism.CaseSSA (erase erase_hasType erase_rename)
open SSA.FiniteSum (append)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- A nat-level map related to a typed renaming on its scope. -/
def Related {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} (ρ : BoundCtx.Renaming β δ) (f : Nat → Nat) : Prop :=
  ∀ i : Fin n, (ρ.toFun i).val = f i.val

omit [TypeFormers τ] in
theorem related_ren {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {ρ : BoundCtx.Renaming β δ}
    {f : Nat → Nat} (h : Related ρ f) : Ren β.toList δ.toList f := by
  intro i A hi
  have hn : i < n := by
    have := List.getElem?_eq_some_iff.mp hi
    simpa [BoundCtx.toList] using this.1
  have e : f i = natRename ρ i := by
    simp only [natRename, hn, ↓reduceDIte]
    exact (h ⟨i, hn⟩).symm
  rw [e]
  exact natRename_ren ρ hi

omit [TypeFormers τ] in
theorem related_up {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {ρ : BoundCtx.Renaming β δ}
    {f : Nat → Nat} (h : Related ρ f) (A : τ) : Related (ρ.up A) (lift f) := by
  intro i
  refine Fin.cases rfl (fun i => ?_) i
  exact congrArg Nat.succ (h i)

omit [TypeFormers τ] in
theorem related_succ {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {ρ : BoundCtx.Renaming β δ}
    {f : Nat → Nat} (h : Related ρ f) (A : τ) : Related (ρ.comp (.succ δ A)) (Nat.succ ∘ f) := by
  intro i
  exact congrArg Nat.succ (h i)

omit [TypeFormers τ] in
theorem related_id {n : Nat} (β : BoundCtx τ n) : Related (BoundCtx.Renaming.id β) id := fun _ => rfl

variable {blocks exits n : Nat} {β : BoundCtx τ n} {R : Fin blocks → τ} {D : Fin exits → τ}
  {g : FiniteCFG Φ blocks exits n}

/-- The written rows placed at an ambient renaming. -/
def rowsAt (g : FiniteCFG Φ blocks exits n) (f : Nat → Nat) : Fin blocks → Region Φ :=
  fun j => (g.block j).erase.renameVars (lift f)

theorem body_hasType {k : Nat} {L : Fin k → τ} : {m : Nat} → {δ : BoundCtx τ m} → {t : Flat Φ k m} →
    Body Φ L δ t → Flat.HasType L δ t
  | _, _, _, .br _ a => .br a.2.toHasType
  | _, _, _, .let₁ a tail => .let₁ a.2.toHasType (body_hasType tail)
  | _, _, _, .let₂ a tail => .let₂ a.2.toHasType (body_hasType tail)
  | _, _, _, .case e l r => .case e.2.toHasType (body_hasType l) (body_hasType r)

theorem row_typed (w : Witness g β R D) {k : Nat} {γ : BoundCtx τ k} {amb : BoundCtx.Renaming β γ}
    {f : Nat → Nat} (hf : Related amb f) (j : Fin blocks) :
    HasType (R j :: γ.toList) (rowsAt g f j) (List.ofFn R ++ List.ofFn D) := by
  have h := (body_hasType (w.block j)).erase
  have h' : HasType (R j :: β.toList) (g.block j).erase (List.ofFn R ++ List.ofFn D) := by
    simpa [BoundCtx.toList] using h
  exact h'.renameVars ((related_ren hf).lift (R j))

theorem rowsAt_shift (g : FiniteCFG Φ blocks exits n) (f : Nat → Nat) :
    (fun j => (rowsAt g f j).renameVars (lift Nat.succ)) = rowsAt g (Nat.succ ∘ f) := by
  funext j
  rw [rowsAt, Region.renameVars_comp, rowsAt, Silmaril.DeBruijn.lift_comp]

theorem conts_lift (g : FiniteCFG Φ blocks exits n) (f : Nat → Nat) :
    Region.liftLSubstVars (cfgEntryContinuations (rowsAt g f)) =
      cfgEntryContinuations (rowsAt g (Nat.succ ∘ f)) := by
  funext i
  simp only [Region.liftLSubstVars, cfgEntryContinuations, Region.renameVars, Tm.rename, rowsAt,
    Region.renameVars_comp]
  congr 2
  funext j
  congr 1
  funext x
  cases x with
  | zero => rfl
  | succ x => cases x <;> rfl


omit [TypeFormers τ] [HasTy Φ τ] in
theorem drop_fresh (r : Region Φ) :
    (r.renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)) = r := by
  rw [Region.substVars_renameVars]
  have h : Tm.singleSubst (.var 0 : Tm Φ) ∘ lift Nat.succ = Tm.var := by funext i; cases i <;> rfl
  rw [h, Region.substVars_var]

/-- Enter a local row: unfold its jump once and drop the bound packet copy. -/
theorem head_local {L : LCtx τ} : {k : Nat} → {Γ : VCtx τ} → (Rr : Fin k → τ) → {bs : Fin k → Region Φ} →
    (∀ j, HasType (Rr j :: Γ) (bs j) (List.ofFn Rr ++ L)) → (i : Fin k) →
    Region.Paper.Eqv (Rr i :: Γ) (cfgEntryContinuations bs i)
      (.cfg (bs i) k (fun j => (bs j).renameVars (lift Nat.succ))) L
  | 0, _, _, _, _, i => i.elim0
  | k + 1, Γ, Rr, bs, hb, i => by
    let shifted := fun j => (bs j).renameVars (lift Nat.succ)
    have ht (j : Fin (k + 1)) := (hb j).renameVars ((Ren.wk Γ (Rr i)).lift (Rr j))
    have step : Region.SubstitutionEquiv (Rr i :: Γ) (cfgEntryContinuations bs i)
        (.cfg (.let₁ (.var 0) (shifted i)) (k + 1) shifted) L :=
      .base (.entry (.cfgBrLocal Rr i (.var (i := 0) rfl) ht))
    have beta := Region.SubstitutionEquiv.letValue (.var (i := 0) (rfl : At (Rr i :: Γ) 0 (Rr i))) (ht i)
    rw [drop_fresh] at beta
    exact .cfgEta (.native (step.trans (.cfg Rr beta (fun j => .base (.refl (ht j))))))

/-- An outward label of the dispatcher is the original exit. -/
theorem exit_cont {L : LCtx τ} {A : τ} {e : Nat} (hℓ : At L e A) : {k : Nat} → {Γ : VCtx τ} →
    (Rr : Fin k → τ) → {bs : Fin k → Region Φ} → (∀ j, HasType (Rr j :: Γ) (bs j) (List.ofFn Rr ++ L)) →
    WithBoundEntryEta.Eqv (A :: Γ) (cfgEntryContinuations bs (k + e)) (.br e (.var 0)) L
  | 0, Γ, Rr, bs, _ => by
    have h := Region.CfgEquiv.cfgZero (Γ := A :: Γ) (L := L) (entry := (.br e (.var 0) : Region Φ))
      (.br hℓ (.var rfl)) (fun j => (bs j).renameVars (lift Nat.succ))
    simpa only [cfgEntryContinuations, Nat.zero_add] using
      (Extension.Eqv.paper (.cfgEta (.native (.base (.entry h)))) : WithBoundEntryEta.Eqv _ _ _ _)
  | k + 1, Γ, Rr, bs, hb => .paper (.cfgEta (.native (.base (.entry (.cfgBrExit Rr hℓ (.var (i := 0) rfl)
      (fun j => (hb j).renameVars ((Ren.wk Γ A).lift (Rr j))))))))

theorem entry_operand {L : LCtx τ} {k : Nat} {Γ : VCtx τ} (Rr : Fin k → τ) {bs : Fin k → Region Φ}
    {i : Nat} {A : τ} {a : Tm Φ} (out : At (List.ofFn Rr ++ L) i A) (ha : Tm.HasType Γ a A)
    (hb : ∀ j, HasType (Rr j :: Γ) (bs j) (List.ofFn Rr ++ L)) :
    WithBoundEntryEta.Eqv Γ (.cfg (.br i a) k bs) (.let₁ a (cfgEntryContinuations bs i)) L := by
  have step := WithBoundEntryEta.reentry Rr (.br out ha) hb
  rw [Region.lsubst_bindBranchArguments_br] at step
  exact step

/-- A `join` with a computed entry is a `let` of that entry. -/
theorem join_operand {L : LCtx τ} {m : Nat} {γ : BoundCtx τ m} {A : τ} (a : Operand Φ γ A)
    (b : FiniteExit Φ L (γ.snoc A)) :
    WithBoundEntryEta.Eqv γ.toList (FiniteExit.join (.br a) b).toSSA (.let₁ (erase a.1) b.toSSA) L := by
  let Rr : Fin 1 → τ := fun _ => A
  let block := b.toSSA.renameLabels Nat.succ
  have hb (j : Fin 1) : HasType (Rr j :: γ.toList) block (List.ofFn Rr ++ L) := by
    simpa [Rr, List.ofFn_succ, block, BoundCtx.toList] using b.toSSA_hasType.renameLabels (Ren.wk L A)
  have out : At (List.ofFn Rr ++ L) 0 A := rfl
  have ha := erase_hasType a.2.toHasType
  have enter := entry_operand Rr out ha hb
  have next := head_local Rr hb 0
  have drop : Region.SubstitutionEquiv (A :: γ.toList)
      (.cfg block 1 (fun _ => block.renameVars (lift Nat.succ))) b.toSSA L := by
    simpa only [Nat.zero_add, Nat.one_add, block, BoundCtx.toList] using
      (Region.SubstitutionEquiv.cfgOutward Rr b.toSSA_hasType
        (fun j => (hb j).renameVars ((Ren.wk γ.toList A).lift A)))
  simpa only [FiniteExit.toSSA, Code.toSSA, Region.linkExits, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.one_add, block]
    using enter.trans (.let₁ ha (.paper (next.trans (.cfgEta (.native drop)))))

theorem cast_fst {m : Nat} {δ : BoundCtx τ m} {A B : τ} (h : A = B) (a : Operand Φ δ A) :
    (h ▸ a : Operand Φ δ B).1 = a.1 := by
  subst h; rfl

/-- One jump of a body: an exit returns at its original position, a local
jump runs its argument and then the entered row. -/
theorem jump_replay {m : Nat} {δ : BoundCtx τ m} (f : Nat → Nat)
    (hrows : ∀ j, HasType (R j :: δ.toList) (rowsAt g f j) (List.ofFn R ++ List.ofFn D))
    (i : Fin (blocks + exits)) (a : Operand Φ δ (append R D i))
    (localBranch : ∀ j (_eq : i = j.castAdd exits), FiniteExit Φ (List.ofFn D) (δ.snoc (R j)))
    (hloc : ∀ j (eq : i = j.castAdd exits),
      WithBoundEntryEta.Eqv (δ.snoc (R j)).toList (cfgEntryContinuations (rowsAt g f) j)
        (localBranch j eq).toSSA (List.ofFn D)) :
    WithBoundEntryEta.Eqv δ.toList (.let₁ (erase a.1) (cfgEntryContinuations (rowsAt g f) i))
      (exitJump i a localBranch).toSSA (List.ofFn D) := by
  revert a localBranch hloc
  refine Fin.addCases (fun j => ?_) (fun e => ?_) i
  · intro a localBranch hloc
    simp only [exitJump, Fin.addCases_left]
    have ha := erase_hasType (((SSA.FiniteSum.append_left R D j) ▸ a : Operand Φ δ (R j))).2.toHasType
    rw [cast_fst] at ha
    have step := (join_operand ((SSA.FiniteSum.append_left R D j) ▸ a : Operand Φ δ (R j))
      (localBranch j rfl)).symm
    rw [cast_fst] at step
    simpa only [Fin.val_castAdd] using (Extension.Eqv.let₁ ha (hloc j rfl)).trans step
  · intro a localBranch hloc
    simp only [exitJump, Fin.addCases_right]
    have ha := erase_hasType (((SSA.FiniteSum.append_right R D e) ▸ a : Operand Φ δ (D e))).2.toHasType
    rw [cast_fst] at ha
    have hℓ : At (List.ofFn D) e.val (D e) := SSA.FiniteSum.at_ofFn D e
    have out := exit_cont hℓ R hrows
    have bind := Positional.Capture.bindBranchArguments_replay (Region.HasType.br hℓ ha)
    have step := (Extension.Eqv.let₁ ha out).trans bind.symm
    simpa only [Fin.val_natAdd, FiniteExit.toSSA, cast_fst, Region.bindBranchArguments] using step


/-- **A body, with its jumps entered through the dispatcher, replays to its
structured expansion** under a renaming of its context and of the ambient
context. -/
theorem body_replay (w : Witness g β R D) {m : Nat} {δ : BoundCtx τ m} {t : Flat Φ (blocks + exits) m}
    (b : Body Φ (append R D) δ t)
    (next : ∀ j ∈ targets t, ∀ {k : Nat} {γ : BoundCtx τ k}, BoundCtx.Renaming β γ →
      FiniteExit Φ (List.ofFn D) (γ.snoc (R j)))
    (hih : ∀ j (h : j ∈ targets t) {k : Nat} {γ : BoundCtx τ k} (amb : BoundCtx.Renaming β γ) (f : Nat → Nat),
      Related amb f → WithBoundEntryEta.Eqv (γ.snoc (R j)).toList (cfgEntryContinuations (rowsAt g f) j)
        (next j h amb).toSSA (List.ofFn D))
    {m' : Nat} {δ' : BoundCtx τ m'} (ρ : BoundCtx.Renaming δ δ') (ρn : Nat → Nat) (hρ : Related ρ ρn)
    (amb : BoundCtx.Renaming β δ') (f : Nat → Nat) (hf : Related amb f) :
    WithBoundEntryEta.Eqv δ'.toList
      ((t.erase.renameVars ρn).bindBranchArguments.lsubst (cfgEntryContinuations (rowsAt g f)))
      (exitBody b ρ amb next).toSSA (List.ofFn D) := by
  induction b generalizing m' δ' ρn amb f with
  | br i a =>
    have e := erase_rename ρ.toFun ρn hρ a.1
    have step := jump_replay f (row_typed w hf) i (a.rename ρ) (fun j eq => next j (by simp [targets, eq]) amb)
      (fun j eq => hih j _ amb f hf)
    rw [show erase (a.rename ρ).1 = Tm.rename ρn (erase a.1) from e] at step
    simpa only [Flat.erase, Region.renameVars, Region.lsubst_bindBranchArguments_br, exitBody] using step
  | let₁ a tail ihT =>
    have e := erase_rename ρ.toFun ρn hρ a.1
    have ha := erase_hasType (a.rename ρ).2.toHasType
    have rest := ihT next hih (ρ.up _) (lift ρn) (related_up hρ _) (amb.comp (.succ _ _))
      (Nat.succ ∘ f) (related_succ hf _)
    rw [← conts_lift] at rest
    have step := (Extension.Eqv.let₁ ha rest).trans (join_operand (a.rename ρ) _).symm
    rw [show erase (a.rename ρ).1 = Tm.rename ρn (erase a.1) from e] at step
    simpa only [Flat.erase, Region.renameVars, Region.bindBranchArguments, Region.lsubst, exitBody] using step
  | let₂ a tail ihT =>
    have e := erase_rename ρ.toFun ρn hρ a.1
    have ha := erase_hasType (a.rename ρ).2.toHasType
    have rest := ihT next hih ((ρ.up _).up _) (lift (lift ρn)) (related_up (related_up hρ _) _)
      ((amb.comp (.succ _ _)).comp (.succ _ _)) (Nat.succ ∘ (Nat.succ ∘ f))
      (related_succ (related_succ hf _) _)
    rw [← conts_lift, ← conts_lift] at rest
    have step := Extension.Eqv.let₂ ha rest
    have hl : Silmaril.DeBruijn.liftN 2 ρn = lift (lift ρn) := by
      funext i
      rcases i with _ | _ | i <;> rfl
    simp only [Flat.erase, Region.renameVars, Region.bindBranchArguments, Region.lsubst, exitBody,
      FiniteExit.toSSA, hl]
    rw [show Tm.rename ρn (erase a.1) = erase (a.rename ρ).1 from e.symm]
    exact step
  | case e left right ihl ihr =>
    have ee := erase_rename ρ.toFun ρn hρ e.1
    have he := erase_hasType (e.rename ρ).2.toHasType
    have l := ihl (fun j edge => next j (List.mem_append_left _ edge))
      (fun j h => hih j (List.mem_append_left _ h)) (ρ.up _) (lift ρn) (related_up hρ _)
      (amb.comp (.succ _ _)) (Nat.succ ∘ f) (related_succ hf _)
    have r := ihr (fun j edge => next j (List.mem_append_right _ edge))
      (fun j h => hih j (List.mem_append_right _ h)) (ρ.up _) (lift ρn) (related_up hρ _)
      (amb.comp (.succ _ _)) (Nat.succ ∘ f) (related_succ hf _)
    rw [← conts_lift] at l r
    have step := Extension.Eqv.case he l r
    simp only [Flat.erase, Region.renameVars, Region.bindBranchArguments, Region.lsubst, exitBody,
      FiniteExit.toSSA]
    rw [show Tm.rename ρn (erase e.1) = erase (e.rename ρ).1 from ee.symm]
    exact step

/-- **Entering a ranked row replays to its expansion** at any ambient renaming. -/
theorem row_replay (w : Witness g β R D) (j : Fin blocks)
    (ranked : ((ranks g).get j).isSome = true) {k : Nat} {γ : BoundCtx τ k}
    (amb : BoundCtx.Renaming β γ) (f : Nat → Nat) (hf : Related amb f) :
    WithBoundEntryEta.Eqv (γ.snoc (R j)).toList (cfgEntryContinuations (rowsAt g f) j)
      (exitRow w j ranked amb).toSSA (List.ofFn D) := by
  rw [exitRow]
  have enter := head_local R (row_typed w hf) j
  rw [rowsAt_shift] at enter
  have re := WithBoundEntryEta.reentry R (row_typed w hf j) (row_typed w (related_succ hf (R j)))
  have body := body_replay w (w.block j)
    (fun j' edge _ _ κ => exitRow w j' (Positional.Rank.ranked_successor (localTargets g) ranked edge).1 κ)
    (fun j' edge _ _ κ f' hf' =>
      row_replay w j' (Positional.Rank.ranked_successor (localTargets g) ranked edge).1 κ f' hf')
    (amb.up (R j)) (lift f) (related_up hf _) (amb.comp (.succ γ (R j))) (Nat.succ ∘ f) (related_succ hf _)
  exact (Extension.Eqv.paper enter).trans (re.trans body)
termination_by ((ranks g).get j).getD 0
decreasing_by exact (Positional.Rank.ranked_successor (localTargets g) ranked edge).2

theorem exitReachable_replay_proof (w : Witness g β R D) (ranked : entryCheck g = true) :
    WithBoundEntryEta.Eqv β.toList g.erase (exitReachable w ranked).toSSA (List.ofFn D) := by
  have rows_id : rowsAt g id = fun j => (g.block j).erase := by
    funext j
    simp [rowsAt]
  have hE : HasType β.toList g.entry.erase (List.ofFn R ++ List.ofFn D) := by
    simpa using (body_hasType w.entry).erase
  have hb := row_typed w (related_id β)
  rw [rows_id] at hb
  have re := WithBoundEntryEta.reentry R hE hb
  have body := body_replay w w.entry
    (fun j edge _ _ κ => exitRow w j (Positional.Rank.ranked_of_checkFrom (localTargets g) ranked edge) κ)
    (fun j edge _ _ κ f' hf' =>
      row_replay w j (Positional.Rank.ranked_of_checkFrom (localTargets g) ranked edge) κ f' hf')
    (.id β) id (related_id β) (.id β) id (related_id β)
  rw [Region.renameVars_id, rows_id] at body
  exact re.trans body


/-! ## The packed term of the expansion is the compiled term -/

theorem cast_rename {m m' : Nat} {δ : BoundCtx τ m} {δ' : BoundCtx τ m'} (ρ : BoundCtx.Renaming δ δ')
    {A B : τ} (h : A = B) (a : Operand Φ δ A) :
    (h ▸ a.rename ρ : Operand Φ δ' B) = (h ▸ a : Operand Φ δ B).rename ρ := by
  subst h; rfl

theorem tag_rename {m m' : Nat} {δ : BoundCtx τ m} {δ' : BoundCtx τ m'} (ρ : BoundCtx.Renaming δ δ') :
    (L : LCtx τ) → (i : Nat) → {A : τ} → (hi : At L i A) → (a : Operand Φ δ A) →
      (FiniteExit.tag L i hi (a.rename ρ)).1 = LetCase.LocallyNameless.Tm.rename ρ.toFun (FiniteExit.tag L i hi a).1
  | [], _, _, hi, _ => nomatch hi
  | _ :: _, 0, _, hi, a => by
    cases hi
    rfl
  | _ :: L, i + 1, _, hi, a => by
    simp only [FiniteExit.tag]
    rw [tag_rename ρ L i hi a]
    rfl

omit [TypeFormers τ] in
theorem up_related {m m' k : Nat} {β : BoundCtx τ k} {δ : BoundCtx τ m} {δ' : BoundCtx τ m'}
    (s : Positional.Capture.Scope β δ) (ρ : BoundCtx.Renaming δ δ') (amb : BoundCtx.Renaming β δ')
    (hamb : ∀ i, amb.toFun i = ρ.toFun (s.renaming.toFun i)) (A : τ) :
    (amb.up A).toFun = fun i => LetCase.LocallyNameless.Tm.up ρ.toFun ((s.renaming.up A).toFun i) := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  exact congrArg Fin.succ (hamb i)

local notation "Result" => Region.packedExitType (List.ofFn D)

/-- The expansion's packed term is the compiled term, renamed. -/
theorem body_term {m : Nat} {δ : BoundCtx τ m} {t : Flat Φ (blocks + exits) m}
    (b : Body Φ (append R D) δ t) (s : Positional.Capture.Scope β δ)
    (next' : ∀ j ∈ targets t, Operand Φ (β.snoc (R j)) Result)
    (next : ∀ j ∈ targets t, ∀ {k : Nat} {γ : BoundCtx τ k}, BoundCtx.Renaming β γ →
      FiniteExit Φ (List.ofFn D) (γ.snoc (R j)))
    (hnext : ∀ j (h : j ∈ targets t) {k : Nat} {γ : BoundCtx τ k} (κ : BoundCtx.Renaming β γ),
      (next j h κ).encode.toLetCase.1 = (next' j h).1.rename (κ.up (R j)).toFun)
    {m' : Nat} {δ' : BoundCtx τ m'} (ρ : BoundCtx.Renaming δ δ') (amb : BoundCtx.Renaming β δ')
    (hamb : ∀ i, amb.toFun i = ρ.toFun (s.renaming.toFun i)) :
    (exitBody b ρ amb next).encode.toLetCase.1 = (compileBody b s next').toLetCase.1.rename ρ.toFun := by
  induction b generalizing m' δ' amb with
  | br i a =>
    revert a next' next hnext
    refine Fin.addCases (fun j => ?_) (fun e => ?_) i
    · intro a next' next hnext
      simp only [exitBody, compileBody, exitJump, compileJump, Fin.addCases_left, FiniteExit.encode,
        Code.toLetCase, weakenPacket]
      rw [hnext, cast_fst, cast_fst, LetCase.LocallyNameless.Tm.rename_let₁,
        LetCase.LocallyNameless.Tm.rename_comp, up_related s ρ amb hamb]
      rfl
    · intro a next' next hnext
      simp only [exitBody, compileBody, exitJump, compileJump, Fin.addCases_right, FiniteExit.encode,
        Code.toLetCase]
      rw [cast_rename, tag_rename]
  | let₁ a tail ihT =>
    simp only [exitBody, compileBody, FiniteExit.encode, Code.toLetCase]
    rw [ihT (.skip s _) next' next hnext (ρ.up _) (amb.comp (.succ _ _)) (fun i => by
      simp only [BoundCtx.Renaming.comp, BoundCtx.Renaming.up, Positional.Capture.Scope.renaming,
        BoundCtx.Renaming.succ, Function.comp, hamb]; rfl)]
    rw [LetCase.LocallyNameless.Tm.rename_let₁]
    rfl
  | let₂ a tail ihT =>
    simp only [exitBody, compileBody, FiniteExit.encode, Code.toLetCase]
    rw [ihT (.skip (.skip s _) _) next' next hnext ((ρ.up _).up _) ((amb.comp (.succ _ _)).comp (.succ _ _))
      (fun i => by
        simp only [BoundCtx.Renaming.comp, BoundCtx.Renaming.up, Positional.Capture.Scope.renaming,
          BoundCtx.Renaming.succ, Function.comp, hamb]; rfl)]
    rw [LetCase.LocallyNameless.Tm.rename_let₂]
    rfl
  | case e left right ihl ihr =>
    simp only [exitBody, compileBody, FiniteExit.encode, Code.toLetCase]
    rw [ihl (.skip s _) _ _ (fun j h => hnext j (List.mem_append_left _ h)) (ρ.up _) (amb.comp (.succ _ _))
        (fun i => by
          simp only [BoundCtx.Renaming.comp, BoundCtx.Renaming.up, Positional.Capture.Scope.renaming,
            BoundCtx.Renaming.succ, Function.comp, hamb]; rfl),
      ihr (.skip s _) _ _ (fun j h => hnext j (List.mem_append_right _ h)) (ρ.up _) (amb.comp (.succ _ _))
        (fun i => by
          simp only [BoundCtx.Renaming.comp, BoundCtx.Renaming.up, Positional.Capture.Scope.renaming,
            BoundCtx.Renaming.succ, Function.comp, hamb]; rfl)]
    rw [LetCase.LocallyNameless.Tm.rename_case]
    rfl


theorem row_term (w : Witness g β R D) (j : Fin blocks)
    (ranked : ((ranks g).get j).isSome = true) {k : Nat} {γ : BoundCtx τ k} (κ : BoundCtx.Renaming β γ) :
    (exitRow w j ranked κ).encode.toLetCase.1 =
      (compileRankedAt w j ranked).toLetCase.1.rename (κ.up (R j)).toFun := by
  rw [exitRow, compileRankedAt]
  exact body_term (w.block j) (.skip .base (R j)) _ _
    (fun j' edge _ _ κ' => row_term w j' (Positional.Rank.ranked_successor (localTargets g) ranked edge).1 κ')
    (κ.up (R j)) (κ.comp (.succ γ (R j))) (fun _ => rfl)
termination_by ((ranks g).get j).getD 0
decreasing_by exact (Positional.Rank.ranked_successor (localTargets g) ranked edge).2

theorem exitReachable_term_proof (w : Witness g β R D) (ranked : entryCheck g = true) :
    (exitReachable w ranked).encode.toLetCase.1 = (compileReachable w ranked).toLetCase.1 := by
  rw [exitReachable, compileReachable]
  rw [body_term w.entry .base _ _
    (fun j edge _ _ κ => row_term w j (Positional.Rank.ranked_of_checkFrom (localTargets g) ranked edge) κ)
    (.id β) (.id β) (fun _ => rfl)]
  exact LetCase.LocallyNameless.Tm.rename_id _


/-- The reified region of a LetCase derivation depends only on its term. -/
theorem ofLetCase_toSSA_eq {m : Nat} {β β' : BoundCtx τ m} {t : LetCase.LocallyNameless.Tm Empty Φ m}
    {A A' : τ} (d : LetCase.LocallyNameless.Derivation Φ (.nil : Ctx Empty τ) β t A)
    (d' : LetCase.LocallyNameless.Derivation Φ (.nil : Ctx Empty τ) β' t A') (i : Nat) :
    (Code.ofLetCase d).toSSA i = (Code.ofLetCase d').toSSA i := by
  induction d generalizing A' i with
  | fv h => exact nomatch h
  | let₁ ha hb iha ihb =>
    cases d' with
    | let₁ ha' hb' =>
      simp only [Code.ofLetCase, Code.toSSA]
      rw [iha ha' 0]
      congr 1
      funext _
      exact ihb hb' _
  | let₂ ha hb _ ihb =>
    cases d' with
    | let₂ ha' hb' =>
      simp only [Code.ofLetCase, Code.toSSA]
      rw [ihb hb' i]
  | case he hl hr _ ihl ihr =>
    cases d' with
    | case he' hl' hr' =>
      simp only [Code.ofLetCase, Code.toSSA]
      rw [ihl hl' i, ihr hr' i]
  | bv => cases d'; rfl
  | op _ => cases d'; rfl
  | unit => cases d'; rfl
  | pair _ _ => cases d'; rfl
  | inl _ => cases d'; rfl
  | inr _ => cases d'; rfl
  | abort _ => cases d'; rfl

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
