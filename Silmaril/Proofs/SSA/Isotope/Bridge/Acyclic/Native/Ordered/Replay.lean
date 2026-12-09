module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Rename.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms

/-! # Proofs: native ordered replay on written structured λSSA -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open LetCase.LocallyNameless (Derivation Equiv HasType Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-! ## The operand order -/

/-- The operand order preserves typing. -/
theorem opLe_hasType {n : Nat} {a a' : LTm Σ' n} (h : OpLe a a') :
    ∀ {β : BoundCtx (Ty α) n} {A : Ty α}, HasType Σ' Γ₀ β a A → HasType Σ' Γ₀ β a' A := by
  induction h with
  | refl => exact id
  | label t hpq => intro β A h; cases h with | op ht => exact .op ht
  | op f _ ih => intro β A h; cases h with | op ha => exact .op (ih ha)
  | let₁ _ _ iha ihb => intro β A h; cases h with | let₁ ha hb => exact .let₁ (iha ha) (ihb hb)
  | pair _ _ iha ihb => intro β A h; cases h with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | let₂ _ _ iha ihc => intro β A h; cases h with | let₂ ha hc => exact .let₂ (iha ha) (ihc hc)
  | inl _ ih => intro β A h; cases h with | inl ha => exact .inl (ih ha)
  | inr _ ih => intro β A h; cases h with | inr ha => exact .inr (ih ha)
  | case _ _ _ ihe ihl ihr =>
    intro β A h; cases h with | case he hl hr => exact .case (ihe he) (ihl hl) (ihr hr)
  | abort _ ih => intro β A h; cases h with | abort ha => exact .abort (ih ha)
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

/-- **The operand order is compiled refinement**: each oriented step is an
instance of the primitive label law, in a LetCase context. -/
theorem opLe_refine {n : Nat} {a a' : LTm Σ' n} (h : OpLe a a') :
    ∀ {β : BoundCtx (Ty α) n} {A : Ty α}, HasType Σ' Γ₀ β a A →
      Refinement TEff.pure Γ₀ Q β a a' A := by
  induction h with
  | refl => exact fun h => Refinement.refl h
  | @label n k p q t hpq =>
    intro β A h
    exact Refinement.primitive (Or.inl ⟨k, p, q, t, hpq, rfl, rfl⟩) h (opLe_hasType (.label t hpq) h)
  | op f _ ih => intro β A h; cases h with | op ha => exact .op (ih ha)
  | let₁ _ _ iha ihb => intro β A h; cases h with | let₁ ha hb => exact .let₁ (iha ha) (ihb hb)
  | pair _ _ iha ihb => intro β A h; cases h with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | let₂ _ _ iha ihc => intro β A h; cases h with | let₂ ha hc => exact .let₂ (iha ha) (ihc hc)
  | inl _ ih => intro β A h; cases h with | inl ha => exact .inl (ih ha)
  | inr _ ih => intro β A h; cases h with | inr ha => exact .inr (ih ha)
  | case _ _ _ ihe ihl ihr =>
    intro β A h; cases h with | case he hl hr => exact .case (ihe he) (ihl hl) (ihr hr)
  | abort _ ih => intro β A h; cases h with | abort ha => exact .abort (ih ha)
  | trans h₁ _ ih₁ ih₂ => exact fun h => (ih₁ h).trans (ih₂ (opLe_hasType h₁ h))

/-! ## Soundness of native ordered replay -/

/-- The native equational replay of the guarded embeddings gives native ordered
validity of the endpoints: both sides have the same native arrow in every
model (`ReplayEqv.sound`, after `denoteRegion_bindBranchArguments`). -/
theorem replay_orderedRegionValidity {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : PureReplayEqv TEff.pure β.toList (c.guardedSSA 0) (d.guardedSSA 0) [A]) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) c.endpoint.typed
      d.endpoint.typed := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
  let _ := ord
  have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
  have hu := (inferInstance : FreydCategory.CentralUnit J).unit_central
  have hc := c.toSSA_hasType (L := [A]) (exit := 0) rfl
  have hd := d.toSSA_hasType (L := [A]) (exit := 0) rfl
  have e1 := Region.denoteRegion_bindBranchArguments J M hu hc
  have e2 := Region.denoteRegion_bindBranchArguments J M hu hd
  have e3 := PureReplayEqv.sound J M shared pure h hc.bindBranchArguments.hasType
    hd.bindBranchArguments.hasType
  exact le_of_eq (e1.trans (e3.trans e2.symm))

/-- **Native ordered replay is compiled refinement.** -/
theorem codeLe_refine {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) : Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A := by
  induction h with
  | refl c => exact Refinement.refl c.toLetCase.2.toHasType
  | @replay n β A c d h =>
    exact (Code.endpoint_orderedRegionValidity_iff_refine c d).mp (replay_orderedRegionValidity h)
  | @br n β A a a' h => exact opLe_refine h a.2.toHasType
  | @let₁ n β X A a a' b b' ha _ ih => exact Refinement.let₁ (opLe_refine ha a.2.toHasType) ih
  | @let₂ n β X Y A a a' b b' ha _ ih => exact Refinement.let₂ (opLe_refine ha a.2.toHasType) ih
  | @case n β X Y A e e' l l' r r' he _ _ ihl ihr =>
    exact Refinement.case (opLe_refine he e.2.toHasType) ihl ihr
  | join _ _ ihe ihb => exact Refinement.let₁ ihe ihb
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Typed renaming -/

/-- The operand order is closed under renaming. -/
theorem opLe_rename {n : Nat} {a a' : LTm Σ' n} (h : OpLe a a') :
    ∀ {m : Nat} (σ : Fin n → Fin m), OpLe (a.rename σ) (a'.rename σ) := by
  induction h with
  | refl t => exact fun _ => .refl _
  | label t hpq => exact fun _ => .label _ hpq
  | op f _ ih => exact fun σ => .op f (ih σ)
  | let₁ _ _ iha ihb => exact fun σ => .let₁ (iha σ) (ihb _)
  | pair _ _ iha ihb => exact fun σ => .pair (iha σ) (ihb σ)
  | let₂ _ _ iha ihc => exact fun σ => .let₂ (iha σ) (ihc _)
  | inl _ ih => exact fun σ => .inl (ih σ)
  | inr _ ih => exact fun σ => .inr (ih σ)
  | case _ _ _ ihe ihl ihr => exact fun σ => .case (ihe σ) (ihl _) (ihr _)
  | abort _ ih => exact fun σ => .abort (ih σ)
  | trans _ _ ih₁ ih₂ => exact fun σ => (ih₁ σ).trans (ih₂ σ)

/-- **Native ordered replay is closed under typed renaming** (admissible):
the native equational step by `Code.guardedSSA_rename` and the closure of the
contextual relation under variable renaming (`Eqv.renameVars`); the operand
steps by `opLe_rename`; every binder lifts the renaming. -/
theorem codeLe_rename {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) :
    ∀ {m : Nat} {δ : BoundCtx (Ty α) m} (ρ : BoundCtx.Renaming β δ), CodeLe (c.rename ρ) (d.rename ρ) := by
  induction h with
  | refl c => exact fun _ => .refl _
  | replay h =>
    intro m δ ρ
    refine .replay ?_
    rw [Code.guardedSSA_rename, Code.guardedSSA_rename]
    exact h.renameVars (natRename_ren ρ)
  | br h => exact fun _ => .br (opLe_rename h _)
  | let₁ ha _ ih => exact fun ρ => .let₁ (opLe_rename ha _) (ih _)
  | let₂ ha _ ih => exact fun ρ => .let₂ (opLe_rename ha _) (ih _)
  | case he _ _ ihl ihr => exact fun ρ => .case (opLe_rename he _) (ihl _) (ihr _)
  | join _ _ ihe ihb => exact fun ρ => .join (ihe ρ) (ihb _)
  | trans _ _ ih₁ ih₂ => exact fun ρ => (ih₁ ρ).trans (ih₂ ρ)

/-! ## Replay of LetCase refinement constructors -/

variable {n : Nat} {β : BoundCtx (Ty α) n}

/-- **The primitive label law replays** as one native operand step. -/
theorem codeLe_of_label {k : K} {p q : P k} (hpq : p ≤ q) {t : LTm Σ' n} {A : Ty α}
    (d₁ : Derivation Σ' Γ₀ β (.op (TSig.eprim k p) t) A) (d₂ : Derivation Σ' Γ₀ β (.op (TSig.eprim k q) t) A) :
    CodeLe (Code.ofLetCase d₁) (Code.ofLetCase d₂) := by
  cases d₁
  cases d₂
  exact CodeLe.br (OpLe.label t hpq)

/-- **Equations replay natively**, through native replay with pure β. -/
theorem codeLe_of_equiv
    {a b : LTm Σ' n} {A : Ty α} (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A)
    (h : Equiv TEff.pure Γ₀ β a b A) : CodeLe (Code.ofLetCase da) (Code.ofLetCase db) :=
  CodeLe.replay (reify_equiv_pure da db h)

/-- A bound computation's refinement replays through equations to `let`. -/
theorem codeLe_of_bind
    {t t' a a' : LTm Σ' n} {Kt : LTm Σ' (n + 1)} {X A : Ty α}
    (dt : Derivation Σ' Γ₀ β t A) (dt' : Derivation Σ' Γ₀ β t' A)
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (dK : Derivation Σ' Γ₀ (β.snoc X) Kt A)
    (ht : Equiv TEff.pure Γ₀ β t (.let₁ a Kt) A) (ht' : Equiv TEff.pure Γ₀ β t' (.let₁ a' Kt) A)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase dt) (Code.ofLetCase dt') :=
  (codeLe_of_equiv dt (.let₁ da dK) ht).trans
    ((CodeLe.join h (.refl _)).trans (codeLe_of_equiv (.let₁ da' dK) dt' ht'.symm))

omit [∀ k, Preorder (P k)] in
/-- An operation's operand: `f(a) = let x = a in f(x)`. -/
theorem op_bind_equiv (f : Σ') {a : LTm Σ' n} (ha : HasType Σ' Γ₀ β a (instrSrc (τ := Ty α) f)) :
    Equiv TEff.pure Γ₀ β (.op f a) (.let₁ a (.op f (.bv 0))) (instrTrg (τ := Ty α) f) := by
  have hb : HasType Σ' Γ₀ (β.snoc (instrTrg (τ := Ty α) f)) (.bv 0) (instrTrg (τ := Ty α) f) := .bv
  have hop : HasType Σ' Γ₀ (β.snoc (instrSrc (τ := Ty α) f)) (.op f (.bv 0))
      (instrTrg (τ := Ty α) f) := .op .bv
  have e1 := Equiv.letEta (pureEff := TEff.pure) (HasType.op (f := f) ha)
  have e2 := Equiv.bindOp (pureEff := TEff.pure) (f := f) ha hb
  have e3 := Equiv.let₁ (.refl ha) (Equiv.letEta (pureEff := TEff.pure) hop)
  exact e1.symm.trans (e2.trans e3)

omit [∀ k, Preorder (P k)] in
/-- An injection's payload: `inl a = let x = a in inl x`. -/
theorem inl_bind_equiv {a : LTm Σ' n} {X Y : Ty α} (ha : HasType Σ' Γ₀ β a X) :
    Equiv TEff.pure Γ₀ β (.inl a) (.let₁ a (.inl (.bv 0))) (.coprod X Y) := by
  have hl : HasType Σ' Γ₀ (β.snoc X) (.inl (.bv 0)) (.coprod X Y) := .inl .bv
  have hr : HasType Σ' Γ₀ (β.snoc Y) (.inr (.bv 0)) (.coprod X Y) := .inr .bv
  exact ((Equiv.caseBetaL (pureEff := TEff.pure) ha hl hr).symm.trans
    (Equiv.caseEta (pureEff := TEff.pure) (.inl (B := Y) ha))).symm

omit [∀ k, Preorder (P k)] in
theorem inr_bind_equiv {b : LTm Σ' n} {X Y : Ty α} (hb : HasType Σ' Γ₀ β b Y) :
    Equiv TEff.pure Γ₀ β (.inr b) (.let₁ b (.inr (.bv 0))) (.coprod X Y) := by
  have hl : HasType Σ' Γ₀ (β.snoc X) (.inl (.bv 0)) (.coprod X Y) := .inl .bv
  have hr : HasType Σ' Γ₀ (β.snoc Y) (.inr (.bv 0)) (.coprod X Y) := .inr .bv
  exact ((Equiv.caseBetaR (pureEff := TEff.pure) hb hl hr).symm.trans
    (Equiv.caseEta (pureEff := TEff.pure) (.inr (A := X) hb))).symm

/-! ## Constructor replays -/

/-- `let` replays as a native `join` congruence. -/
theorem codeLe_of_let₁ {a a' : LTm Σ' n} {b b' : LTm Σ' (n + 1)} {X A : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (db : Derivation Σ' Γ₀ (β.snoc X) b A) (db' : Derivation Σ' Γ₀ (β.snoc X) b' A)
    (ha : CodeLe (Code.ofLetCase da) (Code.ofLetCase da'))
    (hb : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.let₁ da db)) (Code.ofLetCase (.let₁ da' db')) :=
  CodeLe.join ha hb

/-- `case` branches replay as a native `case` congruence. -/
theorem codeLe_of_case_branches {e : LTm Σ' n} {l l' r r' : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dl' : Derivation Σ' Γ₀ (β.snoc X) l' A)
    (dr : Derivation Σ' Γ₀ (β.snoc Y) r A) (dr' : Derivation Σ' Γ₀ (β.snoc Y) r' A)
    (hl : CodeLe (Code.ofLetCase dl) (Code.ofLetCase dl'))
    (hr : CodeLe (Code.ofLetCase dr) (Code.ofLetCase dr')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de dl' dr')) :=
  CodeLe.case (OpLe.refl e) hl hr

/-- A `let₂` body replays as a native `let₂` congruence. -/
theorem codeLe_of_let₂_body {e : LTm Σ' n} {c c' : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A) (dc' : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c' A)
    (hc : CodeLe (Code.ofLetCase dc) (Code.ofLetCase dc')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de dc')) :=
  CodeLe.let₂ (OpLe.refl e) hc

/-- An operation's operand replays. -/
theorem codeLe_of_op (f : Σ') {a a' : LTm Σ' n}
    (da : Derivation Σ' Γ₀ β a (instrSrc (τ := Ty α) f)) (da' : Derivation Σ' Γ₀ β a' (instrSrc (τ := Ty α) f))
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.op (f := f) da)) (Code.ofLetCase (.op (f := f) da')) :=
  codeLe_of_bind (.op da) (.op da') da da' (.op (f := f) .bv) (op_bind_equiv f da.toHasType)
    (op_bind_equiv f da'.toHasType) h

/-- A left injection's payload replays. -/
theorem codeLe_of_inl {a a' : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.inl (B := Y) da)) (Code.ofLetCase (.inl (B := Y) da')) :=
  codeLe_of_bind (.inl da) (.inl da') da da' (.inl .bv) (inl_bind_equiv da.toHasType)
    (inl_bind_equiv da'.toHasType) h

/-- A right injection's payload replays. -/
theorem codeLe_of_inr {b b' : LTm Σ' n} {X Y : Ty α}
    (db : Derivation Σ' Γ₀ β b Y) (db' : Derivation Σ' Γ₀ β b' Y)
    (h : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.inr (A := X) db)) (Code.ofLetCase (.inr (A := X) db')) :=
  codeLe_of_bind (.inr db) (.inr db') db db' (.inr .bv) (inr_bind_equiv db.toHasType)
    (inr_bind_equiv db'.toHasType) h

/-- A `case` scrutinee replays. -/
theorem codeLe_of_case_scrutinee {e e' : LTm Σ' n} {l r : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y)) (de' : Derivation Σ' Γ₀ β e' (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dr : Derivation Σ' Γ₀ (β.snoc Y) r A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de' dl dr)) := by
  have hv : HasType Σ' Γ₀ (β.snoc (.coprod X Y)) (.bv 0) (.coprod X Y) := .bv
  obtain ⟨dK⟩ := Derivation.ofHasType (HasType.case hv dl.toHasType.underBinder dr.toHasType.underBinder)
  exact codeLe_of_bind (.case de dl dr) (.case de' dl dr) de de' dK
    (Equiv.bindCase de.toHasType dl.toHasType dr.toHasType)
    (Equiv.bindCase de'.toHasType dl.toHasType dr.toHasType) h

/-- A `let₂` scrutinee replays. -/
theorem codeLe_of_let₂_scrutinee {e e' : LTm Σ' n} {c : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y)) (de' : Derivation Σ' Γ₀ β e' (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de' dc)) := by
  have hv : HasType Σ' Γ₀ (β.snoc (.product X Y)) (.bv 0) (.product X Y) := .bv
  obtain ⟨dK⟩ := Derivation.ofHasType (HasType.let₂ hv dc.toHasType.underTwoBinders)
  exact codeLe_of_bind (.let₂ de dc) (.let₂ de' dc) de de' dK
    (Equiv.bindPair de.toHasType dc.toHasType) (Equiv.bindPair de'.toHasType dc.toHasType) h

/-- The left-to-right A-normal continuation of a pair, after its first component. -/
def pairCont {B : Ty α} {b : LTm Σ' n} (X : Ty α) (db : Derivation Σ' Γ₀ β b B) :
    Derivation Σ' Γ₀ (β.snoc X) (.let₁ b.lift (.pair (.bv 1) (.bv 0))) (.product X B) :=
  .let₁ (db.rename (BoundCtx.Renaming.succ β X)) (.pair .bv .bv)

/-- A pair's first component replays, through `pair a b = let x = a in let y = b in (x, y)`. -/
theorem codeLe_of_pair_left {a a' b : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X) (db : Derivation Σ' Γ₀ β b Y)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.pair da db)) (Code.ofLetCase (.pair da' db)) :=
  codeLe_of_bind (.pair da db) (.pair da' db) da da' (pairCont X db)
    (LetCase.Structural.Finite.Stop.PureAtom.EExpr.pair_seq da.toHasType db.toHasType)
    (LetCase.Structural.Finite.Stop.PureAtom.EExpr.pair_seq da'.toHasType db.toHasType) h

/-- A pair's second component replays, through the same A-normal form: the
second component sits under the first binder, so its replay is renamed
(`codeLe_rename`, `Code.ofLetCase_rename`). -/
theorem codeLe_of_pair_right {a b b' : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (db : Derivation Σ' Γ₀ β b Y) (db' : Derivation Σ' Γ₀ β b' Y)
    (h : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.pair da db)) (Code.ofLetCase (.pair da db')) := by
  have hr : CodeLe (Code.ofLetCase (db.rename (BoundCtx.Renaming.succ β X)))
      (Code.ofLetCase (db'.rename (BoundCtx.Renaming.succ β X))) := by
    rw [Code.ofLetCase_rename, Code.ofLetCase_rename]
    exact codeLe_rename h _
  exact (codeLe_of_equiv (.pair da db) (.let₁ da (pairCont X db))
      (LetCase.Structural.Finite.Stop.PureAtom.EExpr.pair_seq da.toHasType db.toHasType)).trans
    ((CodeLe.join (.refl _) (CodeLe.join hr (.refl _))).trans
      (codeLe_of_equiv (.let₁ da (pairCont X db')) (.pair da db')
        (LetCase.Structural.Finite.Stop.PureAtom.EExpr.pair_seq da.toHasType db'.toHasType).symm))

/-! ## Empty sequencing and `abort` -/

omit [∀ k, Preorder (P k)] in
/-- **Native empty sequencing** of the reified renderings:
`abort a ≡ let x = a in abort x`. The guarded reification of each side is its
unary return (`returned_reified_in`); the native seed step
`ReturnStep.splitAbort` (sound in every model,
`denote_abort_boundReturn_sequencing`) exposes the producer of the empty type,
and unary return fusion reads it back as a returned `let`. -/
theorem abort_seq_replay {a : LTm Σ' n} {D : Ty α} (da : Derivation Σ' Γ₀ β a .empty) :
    PureReplayEqv TEff.pure β.toList ((Code.ofLetCase (.abort (C := D) da)).guardedSSA 0)
      ((Code.ofLetCase (.let₁ da (.abort (C := D) (Derivation.bv (β := β.snoc .empty) (ι := 0))))).guardedSSA 0) [D] := by
  have r1 := Positional.Capture.returned_reified_in (RS := PureReplaySeed (α := α) (Φ := Σ') TEff.pure)
    (pe := TEff.pure) (.abort (C := D) da)
  have r2 := Positional.Capture.returned_reified_in (RS := PureReplaySeed (α := α) (Φ := Σ') TEff.pure)
    (pe := TEff.pure) (.let₁ da (.abort (C := D) (Derivation.bv (β := β.snoc .empty) (ι := 0))))
  have hA : LambdaSSA.Tm.HasType β.toList (Morphism.CaseSSA.erase a) .empty := by
    have h := r1.typed.1
    cases h with
    | let₁ ha _ => cases ha with | abort ha => exact ha
  have hv : LambdaSSA.Tm.HasType (Ty.empty :: β.toList) (.abort (.var 0) : LambdaSSA.Tm Σ') D := .abort (.var rfl)
  have step : PureReplayEqv TEff.pure β.toList
      (Region.Paper.RetainedLet.returnOnce (.abort (Morphism.CaseSSA.erase a)))
      (.let₁ (Morphism.CaseSSA.erase a) (Region.Paper.RetainedLet.returnOnce (.abort (.var 0)))) [D] :=
    .extra (.let₁ (.abort hA) (.br rfl (.var rfl))) (.let₁ hA (.let₁ hv (.br rfl (.var rfl))))
      (Or.inl (Or.inr (Or.inr (SumBind.Continuation.ReturnStep.splitAbort hA))))
  have split := Positional.Capture.returnOnce_let_split
    (RS := PureReplaySeed (α := α) (Φ := Σ') TEff.pure) (pe := TEff.pure) hA hv
  exact r1.symm.trans (step.trans (split.symm.trans r2))

/-- Empty sequencing as native ordered replay. -/
theorem codeLe_abort_seq {a : LTm Σ' n} {D : Ty α} (da : Derivation Σ' Γ₀ β a .empty) :
    CodeLe (Code.ofLetCase (.abort (C := D) da)) (Code.ofLetCase (.let₁ da (.abort (C := D) (Derivation.bv (β := β.snoc .empty) (ι := 0))))) :=
  .replay (abort_seq_replay da)

/-- **`abort` replays**: empty sequencing, a native `join` congruence on the
producer, and empty sequencing back. -/
theorem codeLe_of_abort {a a' : LTm Σ' n} {D : Ty α}
    (da : Derivation Σ' Γ₀ β a .empty) (da' : Derivation Σ' Γ₀ β a' .empty)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.abort (C := D) da)) (Code.ofLetCase (.abort (C := D) da')) :=
  (codeLe_abort_seq da).trans ((CodeLe.join h (.refl _)).trans (.replay (abort_seq_replay da').symm))

/-! ## Completeness on reified renderings -/

/-- Replays between any derivations of the same two terms (by reflexive
equations at each end). -/
theorem codeLe_canon {a b : LTm Σ' n} {A : Ty α}
    {da da' : Derivation Σ' Γ₀ β a A} {db db' : Derivation Σ' Γ₀ β b A}
    (h : CodeLe (Code.ofLetCase da') (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase da) (Code.ofLetCase db) :=
  (codeLe_of_equiv da da' (.refl da.toHasType)).trans
    (h.trans (codeLe_of_equiv db' db (.refl db.toHasType)))

/-- **Every compiled refinement replays natively** between the reified
renderings of any derivations: each generator of `Refinement` over
`caseTheory tTheory` (equations, the label law, empty (un)sequencing, `trans`
and every constructor congruence) has a native replay above. -/
theorem codeLe_of_refinement {n : Nat} {β : BoundCtx (Ty α) n} {a b : LTm Σ' n} {A : Ty α}
    (h : Refinement TEff.pure Γ₀ Q β a b A) :
    ∀ (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A),
      CodeLe (Code.ofLetCase da) (Code.ofLetCase db) := by
  induction h with
  | equiv h => exact fun da db => codeLe_of_equiv da db h
  | primitive hr _ _ =>
    intro da db
    rcases hr with ⟨k, p, q, t, hpq, rfl, rfl⟩ | hseq
    · exact codeLe_of_label hpq da db
    · cases hseq with
      | sequence hs =>
        obtain ⟨d0⟩ := Derivation.ofHasType hs
        exact codeLe_canon (codeLe_abort_seq d0)
      | unsequence hs =>
        obtain ⟨d0⟩ := Derivation.ofHasType hs
        exact codeLe_canon (.replay (abort_seq_replay d0).symm)
  | trans h₁ _ ih₁ ih₂ =>
    intro da db
    obtain ⟨dm⟩ := Derivation.ofHasType h₁.hasType.2
    exact (ih₁ da dm).trans (ih₂ dm db)
  | op h ih =>
    intro da db
    obtain ⟨d₁⟩ := Derivation.ofHasType h.hasType.1
    obtain ⟨d₂⟩ := Derivation.ofHasType h.hasType.2
    exact codeLe_canon (codeLe_of_op _ d₁ d₂ (ih d₁ d₂))
  | let₁ h₁ h₂ ih₁ ih₂ =>
    intro da db
    obtain ⟨a₁⟩ := Derivation.ofHasType h₁.hasType.1
    obtain ⟨a₂⟩ := Derivation.ofHasType h₁.hasType.2
    obtain ⟨b₁⟩ := Derivation.ofHasType h₂.hasType.1
    obtain ⟨b₂⟩ := Derivation.ofHasType h₂.hasType.2
    exact codeLe_canon (codeLe_of_let₁ a₁ a₂ b₁ b₂ (ih₁ a₁ a₂) (ih₂ b₁ b₂))
  | pair h₁ h₂ ih₁ ih₂ =>
    intro da db
    obtain ⟨a₁⟩ := Derivation.ofHasType h₁.hasType.1
    obtain ⟨a₂⟩ := Derivation.ofHasType h₁.hasType.2
    obtain ⟨b₁⟩ := Derivation.ofHasType h₂.hasType.1
    obtain ⟨b₂⟩ := Derivation.ofHasType h₂.hasType.2
    exact codeLe_canon ((codeLe_of_pair_left a₁ a₂ b₁ (ih₁ a₁ a₂)).trans
      (codeLe_of_pair_right a₂ b₁ b₂ (ih₂ b₁ b₂)))
  | let₂ h₁ h₂ ih₁ ih₂ =>
    intro da db
    obtain ⟨e₁⟩ := Derivation.ofHasType h₁.hasType.1
    obtain ⟨e₂⟩ := Derivation.ofHasType h₁.hasType.2
    obtain ⟨c₁⟩ := Derivation.ofHasType h₂.hasType.1
    obtain ⟨c₂⟩ := Derivation.ofHasType h₂.hasType.2
    exact codeLe_canon ((codeLe_of_let₂_scrutinee e₁ e₂ c₁ (ih₁ e₁ e₂)).trans
      (codeLe_of_let₂_body e₂ c₁ c₂ (ih₂ c₁ c₂)))
  | inl h ih =>
    intro da db
    obtain ⟨d₁⟩ := Derivation.ofHasType h.hasType.1
    obtain ⟨d₂⟩ := Derivation.ofHasType h.hasType.2
    exact codeLe_canon (codeLe_of_inl d₁ d₂ (ih d₁ d₂))
  | inr h ih =>
    intro da db
    obtain ⟨d₁⟩ := Derivation.ofHasType h.hasType.1
    obtain ⟨d₂⟩ := Derivation.ofHasType h.hasType.2
    exact codeLe_canon (codeLe_of_inr d₁ d₂ (ih d₁ d₂))
  | case h₀ h₁ h₂ ih₀ ih₁ ih₂ =>
    intro da db
    obtain ⟨e₁⟩ := Derivation.ofHasType h₀.hasType.1
    obtain ⟨e₂⟩ := Derivation.ofHasType h₀.hasType.2
    obtain ⟨l₁⟩ := Derivation.ofHasType h₁.hasType.1
    obtain ⟨l₂⟩ := Derivation.ofHasType h₁.hasType.2
    obtain ⟨r₁⟩ := Derivation.ofHasType h₂.hasType.1
    obtain ⟨r₂⟩ := Derivation.ofHasType h₂.hasType.2
    exact codeLe_canon ((codeLe_of_case_scrutinee e₁ e₂ l₁ r₁ (ih₀ e₁ e₂)).trans
      (codeLe_of_case_branches e₂ l₁ l₂ r₁ r₂ (ih₁ l₁ l₂) (ih₂ r₁ r₂)))
  | abort h ih =>
    intro da db
    obtain ⟨d₁⟩ := Derivation.ofHasType h.hasType.1
    obtain ⟨d₂⟩ := Derivation.ofHasType h.hasType.2
    exact codeLe_canon (codeLe_of_abort d₁ d₂ (ih d₁ d₂))

/-- **Native ordered replay on reified renderings is exactly compiled
refinement.** -/
theorem codeLe_ofLetCase_iff {a b : LTm Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A) :
    CodeLe (Code.ofLetCase da) (Code.ofLetCase db) ↔ Refinement TEff.pure Γ₀ Q β a b A := by
  refine ⟨fun h => ?_, fun h => codeLe_of_refinement h da db⟩
  have := codeLe_refine h
  rwa [Code.toLetCase_ofLetCase, Code.toLetCase_ofLetCase] at this

/-! ## Written code: the round trip and completeness -/

/-- **Written code and the reification of its compiled term replay into each
other** (the native round trip, `Code.roundTrip_in`, in the sound seed). -/
theorem codeLe_roundTrip {A : Ty α} (c : Code Σ' β A) :
    CodeLe c (Code.ofLetCase c.toLetCase.2) ∧ CodeLe (Code.ofLetCase c.toLetCase.2) c := by
  have h := Positional.Capture.Code.roundTrip_in (RS := PureReplaySeed (α := α) (Φ := Σ') TEff.pure)
    (pe := TEff.pure) c (rfl : At [A] 0 A)
  exact ⟨.replay h, .replay h.symm⟩

/-- **Native ordered replay on written code is exactly compiled refinement.** -/
theorem codeLe_iff_refine {A : Ty α} (c d : Code Σ' β A) :
    CodeLe c d ↔ Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A :=
  ⟨codeLe_refine, fun h => (codeLe_roundTrip c).1.trans
    ((codeLe_of_refinement h _ _).trans (codeLe_roundTrip d).2)⟩

/-- **Native ordered replay on written code is exactly native ordered
validity** of the outward single-exit endpoints. -/
theorem codeLe_iff_valid {A : Ty α} (c d : Code Σ' β A) :
    CodeLe c d ↔ Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A)
      c.endpoint.typed d.endpoint.typed :=
  (codeLe_iff_refine c d).trans (Code.endpoint_orderedRegionValidity_iff_refine c d).symm

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
