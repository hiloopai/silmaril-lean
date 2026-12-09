module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Thms
public import Silmaril.Semantics.ITree.Signature.Thms

/-! # Proofs: the reified table's readings realize the machine -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom choicePrimitive)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request Primitive)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open Silmaril.Isotope.Semantics (encodeValue)

section Syntax

universe w

variable {α F : Type} {V K : Type w} {G G' : Type}

theorem prefixLets_mapOp (h : G → G') (ls : List (V × Op V G)) (β : CFG.Body V K G) :
    (prefixLets ls β).mapOp h = prefixLets (ls.map fun l => (l.1, l.2.mapOp h)) (β.mapOp h) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [prefixLets, List.foldr_cons, List.map_cons, CFG.Body.mapOp] at ih ⊢; rw [ih]

theorem constLets_mapOp (h : G → G') (tname : Ty α → V) :
    ∀ (T : Ty α) (v : CVal α F T),
      (constLets (G := G) tname T v).map (fun l => (l.1, l.2.mapOp h)) = constLets (G := G') tname T v
  | .coprod A _, .inl v => by
    rw [constLets, List.map_append, constLets_mapOp h tname A v]
    rfl
  | .coprod _ B, .inr v => by
    rw [constLets, List.map_append, constLets_mapOp h tname B v]
    rfl
  | .unit, _ => rfl
  | .empty, _ => rfl
  | .base _, _ => rfl
  | .product _ _, _ => rfl

theorem caseTerm_mapOp (h : G → G') (z : V) (dflt : CFG.Term V K G) :
    ∀ (T : Ty α) (leaf : CVal α F T → CFG.Term V K G),
      (caseTerm z dflt T leaf).mapOp h = caseTerm z (dflt.mapOp h) T fun v => (leaf v).mapOp h
  | .unit, _ => rfl
  | .coprod A B, leaf => by
    simp only [caseTerm, CFG.Term.mapOp, Op.mapOp, caseTerm_mapOp h z dflt A, caseTerm_mapOp h z dflt B]
  | .empty, _ => rfl
  | .base _, _ => rfl
  | .product _ _, _ => rfl

variable [DecidableEq K]

theorem lookup_map_slot {m : Nat} {B : Type w} (lab : Slot m → K) (hlab : Function.Injective lab) (b : Slot m → B) :
    ∀ (l : List (Slot m)) (s : Slot m), s ∈ l → (l.map fun s => (lab s, b s)).lookup (lab s) = some (b s)
  | [], _, hs => absurd hs (List.not_mem_nil)
  | s₀ :: l, s, hs => by
    by_cases e : s = s₀
    · subst e
      simp
    · have hne : lab s ≠ lab s₀ := fun h => e (hlab h)
      have hb : (lab s == lab s₀) = false := by simpa using hne
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_slot lab hlab b l s (List.mem_of_ne_of_mem e hs)

theorem lookup_map_none {m : Nat} {B : Type w} (lab : Slot m → K) (b : Slot m → B) (x : K) (hx : ∀ s, lab s ≠ x) :
    ∀ l : List (Slot m), (l.map fun s => (lab s, b s)).lookup x = none
  | [] => rfl
  | s₀ :: l => by
    have hb : (x == lab s₀) = false := by simpa using (hx s₀).symm
    simp only [List.map_cons, List.lookup, hb]
    exact lookup_map_none lab b x hx l

theorem slot_code_injective {m : Nat} : Function.Injective (Slot.code (m := m)) := by
  intro a b h
  cases a <;> cases b <;> simp only [Slot.code, Slot.prep.injEq, Slot.req.injEq, reduceCtorEq] at h ⊢ <;> omega

theorem mem_slot_all {m : Nat} (s : Slot m) : s ∈ Slot.all m := by
  cases s <;> simp [Slot.all]

end Syntax

section Exec

variable {α F : Type} {V K : Type 1} [DecidableEq V] {G : Type}
  {E : Type → Type} (instr : Primitive E G (ULift.{1} (RAtom α F)))

theorem map_down_up (y : _root_.Silmaril.Isotope.Value (RAtom α F)) :
    (y.map ULift.up.{1}).map ULift.down = y := by
  induction y <;> simp_all [_root_.Silmaril.Isotope.Value.map]

/-- **Constants evaluate to their encodings.** -/
theorem exec_constLets (tname : Ty α → V) {R : Type 1}
    (j : K → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F)) →
      (V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))) → Tree E R) :
    ∀ {T : Ty α}, IsSum T → ∀ (v : CVal α F T) (β : CFG.Body V K G) (σ : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))),
      ∃ σ', CFG.Body.exec (treeModel instr) j (prefixLets (constLets tname T v) β) σ =
          CFG.Body.exec (treeModel instr) j β σ' ∧
        (constVal tname T v).eval (treeModel instr) σ' = (encodeValue _ T v).map ULift.up
  | _, .unit, _, β, σ => ⟨σ, rfl, rfl⟩
  | _, .coprod (A := A) (B := B) hA _, .inl v, β, σ => by
    obtain ⟨σ₁, h₁, e₁⟩ := exec_constLets tname j hA v (.let1 (tname (.coprod A B)) (.inl (constVal tname A v)) β) σ
    refine ⟨upd σ₁ (tname (.coprod A B)) (.inl ((encodeValue _ A v).map ULift.up)), ?_, ?_⟩
    · simp only [constLets, prefixLets, List.foldr_append, List.foldr_cons, List.foldr_nil] at h₁ ⊢
      rw [h₁]
      simp only [CFG.Body.exec, Op.eval, e₁, pure_bind]
      rfl
    · simp [constVal, Val.eval, upd]
      rfl
  | _, .coprod (A := A) (B := B) _ hB, .inr v, β, σ => by
    obtain ⟨σ₁, h₁, e₁⟩ := exec_constLets tname j hB v (.let1 (tname (.coprod A B)) (.inr (constVal tname B v)) β) σ
    refine ⟨upd σ₁ (tname (.coprod A B)) (.inr ((encodeValue _ B v).map ULift.up)), ?_, ?_⟩
    · simp only [constLets, prefixLets, List.foldr_append, List.foldr_cons, List.foldr_nil] at h₁ ⊢
      rw [h₁]
      simp only [CFG.Body.exec, Op.eval, e₁, pure_bind]
      rfl
    · simp [constVal, Val.eval, upd]
      rfl

/-- **An exhaustive case tree selects the leaf of the encoded value.** -/
theorem exec_caseTerm (z : V) (dflt : CFG.Term V K G) {R : Type 1}
    (j : K → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F)) →
      (V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))) → Tree E R) :
    ∀ {T : Ty α}, IsSum T → ∀ (leaf : CVal α F T → CFG.Term V K G) (v : CVal α F T)
      (σ : V → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))), σ z = (encodeValue _ T v).map ULift.up →
      ∃ σ', CFG.Term.exec (treeModel instr) j (caseTerm z dflt T leaf) σ = CFG.Term.exec (treeModel instr) j (leaf v) σ'
  | _, .unit, leaf, _, σ, _ => ⟨σ, rfl⟩
  | _, .coprod (A := A) (B := B) hA _, leaf, .inl v, σ, hz => by
    obtain ⟨σ', h⟩ := exec_caseTerm z dflt j hA (fun v => leaf (.inl v)) v
      (upd σ z ((encodeValue _ A v).map ULift.up)) (by simp [upd])
    refine ⟨σ', ?_⟩
    simp only [caseTerm, CFG.Term.exec, Op.eval, Val.eval, hz, pure_bind]
    rw [show (treeModel instr).split ((encodeValue _ (.coprod A B) (.inl v)).map ULift.up) =
      pure (.inl ((encodeValue _ A v).map ULift.up)) from rfl, pure_bind]
    exact h
  | _, .coprod (A := A) (B := B) _ hB, leaf, .inr v, σ, hz => by
    obtain ⟨σ', h⟩ := exec_caseTerm z dflt j hB (fun v => leaf (.inr v)) v
      (upd σ z ((encodeValue _ B v).map ULift.up)) (by simp [upd])
    refine ⟨σ', ?_⟩
    simp only [caseTerm, CFG.Term.exec, Op.eval, Val.eval, hz, pure_bind]
    rw [show (treeModel instr).split ((encodeValue _ (.coprod A B) (.inr v)).map ULift.up) =
      pure (.inr ((encodeValue _ B v).map ULift.up)) from rfl, pure_bind]
    exact h

end Exec

/-- Runtime values at the lifted carrier. -/
abbrev RVal (α F : Type) : Type 1 := _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom α F))

section Run

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}
  {V K : Type 1} [DecidableEq V] [DecidableEq K]

local notation "W" => RVal α F
local notation "E" => Event F (RAtom α F)

theorem exitNumber_get {exits : List K} (hnd : exits.Nodup) (k : Fin exits.length) (w : W) :
    treeExitNumber exits (exits.get k, w) = (k.val, w) := by
  have h : exits.findFinIdx? (fun exit => exits.get k == exit) = some k := by
    rw [List.findFinIdx?_eq_some_iff]
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.get_eq_getElem, beq_iff_eq]
    intro e
    have := (hnd.getElem_inj_iff).mp e
    omega
  simp only [List.get_eq_getElem] at h
  simp [treeExitNumber, treeNumber, h]

theorem call_eq' (hvis : ∀ f : F, ¬ IsPure pe f) (ch : Choice α F) (f : F) (x : W) :
    liftPrim ULift.up ULift.down (choicePrimitive pe ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, hvis f, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

omit [HasTy F (Ty α)] in
theorem mapTree_vis''.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : E R) (k : R → Tree E A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

omit [HasTy F (Ty α)] in
theorem mapTree_pure''.{u, v} {A : Type u} {B : Type v} (a : A → B) (x : A) :
    mapTree a (pure x : Tree E A) = pure (a x) :=
  Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

/-- Lower a run from a transfer: number its exit and pack the payload. -/
noncomputable def lowRun (exits : List K) (t : Tree E (CFG.Cyclic.Transfer V K W)) : RTree α F :=
  ((mapTree (mapTransfer ULift.down) (t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))) >>=
    fun out => pure (packedExitValue out.1 out.2)) : Tree E (_root_.Silmaril.Isotope.Value (RAtom α F)))

theorem lowRun_vis (exits : List K) {R : Type} (e : E R) (k : R → Tree E (CFG.Cyclic.Transfer V K W)) :
    lowRun exits (vis e k) = vis e fun r => lowRun exits (k r) := by
  simp only [lowRun, vis_bind, mapTree_vis'']

theorem lowRun_exit {exits : List K} (hnd : exits.Nodup) (k : Fin exits.length) (w : W) (σ : V → W) :
    lowRun exits (pure (exits.get k, w, σ)) = pure (packedExitValue k.val (w.map ULift.down)) := by
  simp only [lowRun, pure_bind, Silmaril.SSA.LambdaRTL.obs, exitNumber_get hnd, mapTree_pure'', mapTransfer]

theorem iter_inr {A B : Type 1} {f : A → Tree E (B ⊕ A)} {x y : A} (h : f x = pure (.inr y)) :
    iter f x = iter f y := by
  rw [congrFun (iterate_fixpoint f) x, h, pure_bind]
  rfl

theorem iter_inl {A B : Type 1} {f : A → Tree E (B ⊕ A)} {x : A} {y : B} (h : f x = pure (.inl y)) :
    iter f x = pure y := by
  rw [congrFun (iterate_fixpoint f) x, h, pure_bind]
  rfl

theorem iter_vis {A B : Type 1} {f : A → Tree E (B ⊕ A)} {x : A} {R : Type} {e : E R} {k : R → Tree E (B ⊕ A)}
    (h : f x = vis e k) : iter f x = vis e fun r => k r >>= Sum.elim pure (iter f) := by
  rw [congrFun (iterate_fixpoint f) x, h, vis_bind]

section Table

variable (p : V) (exits : List K) {D : Fin exits.length → Ty α} {P : Ty α} (M : PMachine le D P)
  (lab : Slot M.m → K) (tname : Ty α → V) (rd : LePair le → F)

theorem reify_mapOp_blocks :
    ((reify p exits M lab tname).mapOp rd).blocks =
      (Slot.all M.m).map fun s => (lab s, (slotBlock p exits M lab tname s).mapOp rd) := by
  simp only [reify, CFG.mapOp, List.map_map]
  rfl

/-- The reified reading's model. -/
noncomputable abbrev rmodel (pe : ε) (ch : Choice α F) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))

/-- One step of the reified reading. -/
noncomputable abbrev rstep (pe : ε) (ch : Choice α F) :=
  CFG.Cyclic.step (rmodel pe ch) ((reify p exits M lab tname).mapOp rd).blocks

variable {p exits M lab tname rd}

theorem rlookup (hlab : Function.Injective lab) (s : Slot M.m) :
    ((reify p exits M lab tname).mapOp rd).blocks.lookup (lab s) =
      some ((slotBlock p exits M lab tname s).mapOp rd) := by
  rw [reify_mapOp_blocks]
  exact lookup_map_slot lab hlab (fun s => (slotBlock p exits M lab tname s).mapOp rd) _ s (mem_slot_all s)

theorem rlookup_exit (hex : ∀ s k, lab s ≠ exits.get k) (k : Fin exits.length) :
    ((reify p exits M lab tname).mapOp rd).blocks.lookup (exits.get k) = none := by
  rw [reify_mapOp_blocks]
  exact lookup_map_none lab _ _ (fun s => hex s k) _

theorem rstep_exit (hex : ∀ s k, lab s ≠ exits.get k) (ch : Choice α F) (k : Fin exits.length) (w : W) (σ : V → W) :
    rstep p exits M lab tname rd pe ch (exits.get k, w, σ) = pure (.inl (exits.get k, w, σ)) := by
  simp only [rstep, CFG.Cyclic.step, rlookup_exit hex]

theorem rstep_prep_exit (hlab : Function.Injective lab) (hD : ∀ k, IsSum (D k)) (ch : Choice α F) {i : Fin M.m}
    {k : Fin exits.length} {v : CVal α F (D k)} (hnode : M.node i = .exit k v) (w : W) (σ : V → W) :
    ∃ σ', rstep p exits M lab tname rd pe ch (lab (.prep i), w, σ) =
      pure (.inr (exits.get k, (encodeValue _ (D k) v).map ULift.up, σ')) := by
  obtain ⟨σ', h, e⟩ := exec_constLets (G := F) (K := K) (liftPrim ULift.up ULift.down (choicePrimitive pe ch)) tname
    (fun label value store => pure (Sum.inr (label, value, store) : CFG.Cyclic.Transfer V K W ⊕ CFG.Cyclic.Transfer V K W)) (hD k) v
    (.term (.br (exits.get k) (constVal tname (D k) v))) (upd σ p w)
  refine ⟨σ', ?_⟩
  simp only [rstep, CFG.Cyclic.step, rlookup hlab, slotBlock, hnode, prepBlock, CFG.Block.mapOp, prefixLets_mapOp,
    constLets_mapOp, CFG.Body.mapOp, CFG.Term.mapOp]
  rw [h]
  simp only [CFG.Body.exec, CFG.Term.exec, e]

theorem rstep_prep_req (hlab : Function.Injective lab) (hsrc : ∀ f : F, IsSum (instrSrc (τ := Ty α) f))
    (ch : Choice α F) {i : Fin M.m} {φ : LePair le} {a : CVal α F (instrSrc (τ := Ty α) φ.lo)} {sc}
    (hnode : M.node i = .req φ a sc) (w : W) (σ : V → W) :
    ∃ σ', rstep p exits M lab tname rd pe ch (lab (.prep i), w, σ) =
      pure (.inr (lab (.req i), (encodeValue _ _ a).map ULift.up, σ')) := by
  obtain ⟨σ', h, e⟩ := exec_constLets (G := F) (K := K) (liftPrim ULift.up ULift.down (choicePrimitive pe ch)) tname
    (fun label value store => pure (Sum.inr (label, value, store) : CFG.Cyclic.Transfer V K W ⊕ CFG.Cyclic.Transfer V K W)) (hsrc φ.lo) a
    (.term (.br (lab (.req i)) (constVal tname (instrSrc (τ := Ty α) φ.lo) a))) (upd σ p w)
  refine ⟨σ', ?_⟩
  simp only [rstep, CFG.Cyclic.step, rlookup hlab, slotBlock, hnode, prepBlock, CFG.Block.mapOp, prefixLets_mapOp,
    constLets_mapOp, CFG.Body.mapOp, CFG.Term.mapOp]
  rw [h]
  simp only [CFG.Body.exec, CFG.Term.exec, e]

theorem rstep_dispatch (hlab : Function.Injective lab) (hP : IsSum P) (ch : Choice α F) (v : CVal α F P) (σ : V → W) :
    ∃ σ', rstep p exits M lab tname rd pe ch (lab .dispatch, (encodeValue _ P v).map ULift.up, σ) =
      pure (.inr (lab (.prep (M.init v)), .unit, σ')) := by
  obtain ⟨σ', h⟩ := exec_caseTerm (G := F) (K := K) (liftPrim ULift.up ULift.down (choicePrimitive pe ch)) p
    ((CFG.Term.br (lab .dispatch) (.var p) : CFG.Term V K (LePair le)).mapOp rd) (fun label value store => pure (Sum.inr (label, value, store) : CFG.Cyclic.Transfer V K W ⊕ CFG.Cyclic.Transfer V K W)) hP
    (fun v => (CFG.Term.br (lab (.prep (M.init v))) .unit : CFG.Term V K (LePair le)).mapOp rd) v
    (upd σ p ((encodeValue _ P v).map ULift.up)) (by simp [upd])
  refine ⟨σ', ?_⟩
  simp only [rstep, CFG.Cyclic.step, rlookup hlab, slotBlock, CFG.Block.mapOp, CFG.Body.mapOp, caseTerm_mapOp,
    CFG.Body.exec]
  rw [h]
  rfl

theorem rstep_req (hvis : ∀ f : F, ¬ IsPure pe f) (hlab : Function.Injective lab)
    (htrg : ∀ f : F, IsSum (instrTrg (τ := Ty α) f)) (ch : Choice α F) {i : Fin M.m} {φ : LePair le}
    {a : CVal α F (instrSrc (τ := Ty α) φ.lo)} {sc : CVal α F (instrTrg (τ := Ty α) φ.lo) → Fin M.m}
    (hnode : M.node i = .req φ a sc) (σ : V → W) :
    ∃ k, rstep p exits M lab tname rd pe ch (lab (.req i), (encodeValue _ _ a).map ULift.up, σ) =
      vis (Event.call (rd φ) (encodeValue _ _ a)) k ∧
      ∀ y : CVal α F (instrTrg (τ := Ty α) φ.lo), ∃ σ', k (encodeValue _ _ y) = pure (.inr (lab (.prep (sc y)), .unit, σ')) := by
  refine ⟨fun y => CFG.Term.exec (rmodel pe ch) (fun label value store => pure (Sum.inr (label, value, store) : CFG.Cyclic.Transfer V K W ⊕ CFG.Cyclic.Transfer V K W))
    ((caseTerm p (CFG.Term.br (lab .dispatch) (.var p)) (instrTrg (τ := Ty α) φ.lo)
      fun y => (CFG.Term.br (lab (.prep (sc y))) .unit : CFG.Term V K (LePair le))).mapOp rd)
    (upd (upd σ p ((encodeValue _ _ a).map ULift.up)) p (y.map ULift.up)), ?_, ?_⟩
  · simp only [rstep, CFG.Cyclic.step, rlookup hlab, slotBlock, hnode, reqBlock, CFG.Block.mapOp, CFG.Body.mapOp,
      CFG.Body.exec, Op.mapOp, Op.eval, Val.eval, treeModel, call_eq' hvis, vis_bind]
    simp only [upd, ↓reduceIte, map_down_up, pure_bind]
  · intro y
    obtain ⟨σ', h⟩ := exec_caseTerm (G := F) (K := K) (liftPrim ULift.up ULift.down (choicePrimitive pe ch)) p
      ((CFG.Term.br (lab .dispatch) (.var p) : CFG.Term V K (LePair le)).mapOp rd) (fun label value store => pure (Sum.inr (label, value, store) : CFG.Cyclic.Transfer V K W ⊕ CFG.Cyclic.Transfer V K W)) (htrg φ.lo)
      (fun y => (CFG.Term.br (lab (.prep (sc y))) .unit : CFG.Term V K (LePair le)).mapOp rd) y
      (upd (upd σ p ((encodeValue _ _ a).map ULift.up)) p ((encodeValue _ _ y).map ULift.up)) (by simp [upd])
    refine ⟨σ', ?_⟩
    simp only [caseTerm_mapOp]
    rw [h]
    rfl

theorem iter_prep_exit (hlab : Function.Injective lab) (hex : ∀ s k, lab s ≠ exits.get k) (hnd : exits.Nodup)
    (hD : ∀ k, IsSum (D k)) (ch : Choice α F) {i : Fin M.m} {k : Fin exits.length} {v : CVal α F (D k)}
    (hnode : M.node i = .exit k v) (w : W) (σ : V → W) :
    lowRun exits (iter (rstep p exits M lab tname rd pe ch) (lab (.prep i), w, σ)) =
      pure (packedExitValue k.val (encodeValue _ (D k) v)) := by
  obtain ⟨σ', h⟩ := rstep_prep_exit (pe := pe) (rd := rd) (tname := tname) hlab hD ch hnode w σ
  rw [iter_inr h, iter_inl (rstep_exit (pe := pe) (rd := rd) (tname := tname) hex ch k _ σ'), lowRun_exit hnd, map_down_up]

theorem iter_prep_req (hvis : ∀ f : F, ¬ IsPure pe f) (hlab : Function.Injective lab)
    (hsrc : ∀ f : F, IsSum (instrSrc (τ := Ty α) f)) (htrg : ∀ f : F, IsSum (instrTrg (τ := Ty α) f))
    (ch : Choice α F) {i : Fin M.m} {φ : LePair le} {a : CVal α F (instrSrc (τ := Ty α) φ.lo)}
    {sc : CVal α F (instrTrg (τ := Ty α) φ.lo) → Fin M.m} (hnode : M.node i = .req φ a sc) (w : W) (σ : V → W) :
    ∃ kk, lowRun exits (iter (rstep p exits M lab tname rd pe ch) (lab (.prep i), w, σ)) =
        vis (Event.call (rd φ) (encodeValue _ _ a)) kk ∧
      ∀ y : CVal α F (instrTrg (τ := Ty α) φ.lo), ∃ σ' w',
        kk (encodeValue _ _ y) = lowRun exits (iter (rstep p exits M lab tname rd pe ch) (lab (.prep (sc y)), w', σ')) := by
  obtain ⟨σ₁, h₁⟩ := rstep_prep_req (pe := pe) (rd := rd) (tname := tname) hlab hsrc ch hnode w σ
  obtain ⟨k, h₂, hk⟩ := rstep_req (rd := rd) (tname := tname) hvis hlab htrg ch hnode σ₁
  rw [iter_inr h₁, iter_vis h₂, lowRun_vis]
  refine ⟨_, rfl, fun y => ?_⟩
  obtain ⟨σ', e⟩ := hk y
  exact ⟨σ', _, by rw [e, pure_bind]; rfl⟩

end Table

/-- A simulation for typed observations: equal returns, and equal requests
whose continuations are related at every typed reply. -/
abbrev ObsSim (S : RTree α F → RTree α F → Prop) : Prop :=
  ∀ t u, S t u → (∀ x, t = (pure x : Tree E _) → u = pure x) ∧
    ∀ (g : F) (x : _root_.Silmaril.Isotope.Value (RAtom α F)) (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      t = vis (Event.call g x) k → ∃ k', u = vis (Event.call g x) k' ∧
        ∀ y : CVal α F (instrTrg (τ := Ty α) g), S (k (encodeValue _ _ y)) (k' (encodeValue _ _ y))

theorem tobs_of_obsSim {S : RTree α F → RTree α F → Prop} (hS : ObsSim S) {A : Ty α} {t : RTree α F} {o}
    (h : LetCase.Structural.Finite.Stop.PureAtom.RawChoice.TObs A t o) :
    ∀ u, S t u → LetCase.Structural.Finite.Stop.PureAtom.RawChoice.TObs A u o := by
  induction h with
  | ret v ht => intro u hu; exact .ret v ((hS _ _ hu).1 _ ht)
  | pend f a k ht =>
    intro u hu
    obtain ⟨k', hk', -⟩ := (hS _ _ hu).2 _ _ _ ht
    exact .pend f a k' hk'
  | step f a k y ht _ ih =>
    intro u hu
    obtain ⟨k', hk', hs⟩ := (hS _ _ hu).2 _ _ _ ht
    exact .step f a k' y hk' (ih _ (hs y))

omit [HasTy F (Ty α)] in
theorem encodeValue_castR {X Y : Ty α} (e : X = Y) (v : CVal α F X) :
    encodeValue _ Y (e ▸ v : CVal α F Y) = encodeValue _ X v := by
  subst e
  rfl

omit [HasTy F (Ty α)] in
theorem vis_call_inj' {f f' : F} {x x' : _root_.Silmaril.Isotope.Value (RAtom α F)}
    {k k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F}
    (h : vis (Event.call f x) k = vis (Event.call f' x') k') : f = f' ∧ x = x' ∧ k = k' := by
  have h1 := congrArg (fun t : RTree α F => t.observe 1) h
  change Part.some _ = Part.some _ at h1
  have h2 := Part.some_injective h1
  cases h2
  exact ⟨rfl, rfl, (Silmaril.Elgot.ITree.vis_inj _ _ _).mp h⟩

section Project

variable {p : V} {exits : List K} {D : Fin exits.length → Ty α} {P : Ty α} {M : PMachine le D P}
  {lab : Slot M.m → K} {tname : Ty α → V} {rd : LePair le → F}

theorem obsSim_reify (H : ReifyHyps F pe exits D P lab)
    (hrd : ∀ φ : LePair le, instrTrg (τ := Ty α) (rd φ) = instrTrg (τ := Ty α) φ.lo) {τ : Fin M.m → RTree α F} (hτ : Realizes M rd τ)
    (ch : Choice α F) :
    ObsSim (fun t u => ∃ i σ w, t = lowRun exits (iter (rstep p exits M lab tname rd pe ch) (lab (.prep i), w, σ)) ∧
      u = τ i) := by
  rintro t u ⟨i, σ, w, rfl, rfl⟩
  have hi := hτ i
  cases hn : M.node i with
  | exit k v =>
    rw [hn] at hi
    rw [iter_prep_exit H.hlab H.hex H.hnd H.hD ch hn]
    refine ⟨fun x hx => ?_, fun g x k' hk' => ?_⟩
    · rw [hi, hx]
    · exact absurd hk' (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
  | req φ a sc =>
    rw [hn] at hi
    obtain ⟨kτ, hτi, hkτ⟩ := hi
    obtain ⟨kk, hkk, hsucc⟩ := iter_prep_req (tname := tname) (rd := rd) H.hvis H.hlab H.hsrc H.htrg ch hn w σ
    rw [hkk]
    refine ⟨fun x hx => absurd hx.symm (Silmaril.Elgot.ITree.ret_ne_vis _ _ _), fun g x k' hk' => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := vis_call_inj' hk'
    refine ⟨kτ, hτi, fun y => ?_⟩
    have ey : encodeValue _ _ y = encodeValue _ _ (hrd φ ▸ y) := (encodeValue_castR (hrd φ) y).symm
    obtain ⟨σ', w', e⟩ := hsucc (hrd φ ▸ y)
    exact ⟨sc (hrd φ ▸ y), σ', w', by rw [ey, e], by rw [ey, hkτ]⟩

theorem obsSim_reify_symm (H : ReifyHyps F pe exits D P lab)
    (hrd : ∀ φ : LePair le, instrTrg (τ := Ty α) (rd φ) = instrTrg (τ := Ty α) φ.lo) {τ : Fin M.m → RTree α F} (hτ : Realizes M rd τ)
    (ch : Choice α F) :
    ObsSim (fun u t => ∃ i σ w, t = lowRun exits (iter (rstep p exits M lab tname rd pe ch) (lab (.prep i), w, σ)) ∧
      u = τ i) := by
  rintro u t ⟨i, σ, w, rfl, rfl⟩
  have hi := hτ i
  cases hn : M.node i with
  | exit k v =>
    rw [hn] at hi
    rw [iter_prep_exit H.hlab H.hex H.hnd H.hD ch hn]
    refine ⟨fun x hx => ?_, fun g x k' hk' => ?_⟩
    · rw [← hx, hi]
    · rw [hi] at hk'
      exact absurd hk' (Silmaril.Elgot.ITree.ret_ne_vis _ _ _)
  | req φ a sc =>
    rw [hn] at hi
    obtain ⟨kτ, hτi, hkτ⟩ := hi
    obtain ⟨kk, hkk, hsucc⟩ := iter_prep_req (tname := tname) (rd := rd) H.hvis H.hlab H.hsrc H.htrg ch hn w σ
    rw [hkk]
    refine ⟨fun x hx => by rw [hτi] at hx; exact absurd hx.symm (Silmaril.Elgot.ITree.ret_ne_vis _ _ _),
      fun g x k' hk' => ?_⟩
    rw [hτi] at hk'
    obtain ⟨rfl, rfl, rfl⟩ := vis_call_inj' hk'
    refine ⟨kk, rfl, fun y => ?_⟩
    have ey : encodeValue _ _ y = encodeValue _ _ (hrd φ ▸ y) := (encodeValue_castR (hrd φ) y).symm
    obtain ⟨σ', w', e⟩ := hsucc (hrd φ ▸ y)
    exact ⟨sc (hrd φ ▸ y), σ', w', by rw [ey, e], by rw [ey, hkτ]⟩

/-- **Each reified reading realizes the machine**, from any state row. -/
theorem obs_reify_prep (H : ReifyHyps F pe exits D P lab)
    (hrd : ∀ φ : LePair le, instrTrg (τ := Ty α) (rd φ) = instrTrg (τ := Ty α) φ.lo) {τ : Fin M.m → RTree α F} (hτ : Realizes M rd τ)
    (ch : Choice α F) (A : Ty α) (i : Fin M.m) (w : W) (σ : V → W) :
    LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A
        (lowRun exits (iter (rstep p exits M lab tname rd pe ch) (lab (.prep i), w, σ))) =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A (τ i) := by
  ext o
  exact ⟨fun h => tobs_of_obsSim (obsSim_reify H hrd hτ ch) h _ ⟨i, σ, w, rfl, rfl⟩,
    fun h => tobs_of_obsSim (obsSim_reify_symm H hrd hτ ch) h _ ⟨i, σ, w, rfl, rfl⟩⟩

/-- **The projection theorem**: the actual observations of a reified reading
are the realized tree's, at the state the entry argument selects. -/
theorem choiceObs_reify (H : ReifyHyps F pe exits D P lab)
    (hrd : ∀ φ : LePair le, instrTrg (τ := Ty α) (rd φ) = instrTrg (τ := Ty α) φ.lo) {τ : Fin M.m → RTree α F} (hτ : Realizes M rd τ)
    (ch : Choice α F) (store : V → W) (v : CVal α F P) (hv : store p = (encodeValue _ P v).map ULift.up)
    (A : Ty α) :
    choiceObs pe ch ((reify p exits M lab tname).mapOp rd) exits store A =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A (τ (M.init v)) := by
  obtain ⟨σ', h⟩ := rstep_dispatch (pe := pe) (rd := rd) (tname := tname) (exits := exits) H.hlab H.hP ch v store
  have hrun : CFG.Cyclic.run (rmodel pe ch) ((reify p exits M lab tname).mapOp rd) store =
      iter (rstep p exits M lab tname rd pe ch) (lab .dispatch, (encodeValue _ P v).map ULift.up, store) := by
    rw [← hv]
    rfl
  change LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs A (lowRun exits _) = _
  rw [hrun, iter_inr h, obs_reify_prep H hrd hτ ch]

end Project

end Run


end Silmaril.Isotope.Bridge.NamedFlat
