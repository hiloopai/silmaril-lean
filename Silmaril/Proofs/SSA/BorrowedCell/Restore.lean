module

public import Silmaril.Proofs.SSA.BorrowedCell.Write
public import Silmaril.SSA.BaseRecordEquality.Argument.Thms

/-! # Restoring the borrowed cell at the bare stoup

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell.Proofs

open Ref SSA.Std Nom SepAlg RuleCorrespondence HeapTypicality BaseRuleRepair
open WitnessViews (Reads look)
open RecordSaturation (hidden)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B Y : sig.Ty} {l : sig.LTy}

local notation "D" => Der (baseSpecs N) (effects N)
local notation "I" => model N

section

variable {U : Assn (model N) (A :: Γ)} {x : Var Γ A} {P Q : Assn (model N) Γ}
  {R S : Assn (model N) (Operand :: Γ)}

def exactPass (R : Assn I (Operand :: Γ)) (P Q : Assn I Γ) (v : Tm sig .pure Γ Operand) : Prop :=
  ∀ γ p, p ∈ P.sat γ → p ∈ R.sat (γ, (model N).val v γ) ∧
    ∃ q, allows p ((model N).val v γ) q ∧ q ∈ Q.sat γ

theorem exactPass.passes {v : Tm sig .pure Γ Operand} (h : exactPass R P Q v) : Passes R P Q := by
  intro γ p hp
  obtain ⟨j, q, k, g⟩ := h γ p hp
  exact ⟨_, q, j, k, g⟩

theorem exactPass.sub {v : Tm sig .pure Γ Operand} (h : exactPass R P Q v) : P.Entails (need v Q) := by
  intro γ p hp
  obtain ⟨q, k, g⟩ := (h γ p hp).2
  exact need_mem v k g

theorem exactPass.up {k : Var Γ Loc} {a : Var Γ Word}
    (h : exactPass R P Q (.pair (.var k) (.var a))) (B : sig.Ty) :
    exactPass (skip R B) P.wk Q.wk (.pair (.var (.s k)) (.var (.s a))) := by
  rintro ⟨γ, v⟩ p hp
  have e := h γ p hp
  simp only [Model.val.eq_5, Model.val_var] at e ⊢
  exact e

theorem reads_skip (f : Reads R) (B : sig.Ty) : Reads (skip R B) := fun δ => f δ.1

-- At fixed operands, use writeWrite then writeSame. Both heap schemas
-- receive a separate ordinary partial typing for each side.
theorem twice (f : Reads R) (g : Reads S) (j : Can U x P)
    (k : Var Γ Loc) (a b : Var Γ Word)
    (ab : exactPass R P Q (.pair (.var k) (.var b)))
    (ba : exactPass S Q P (.pair (.var k) (.var a)))
    (owns : P.Entails ((pt (.var k) (.var a)).star .top)) :
    D (.eqReg (arr U) (run R (run S (jump x))) (jump x) P) := by
  let v : Tm sig .pure Γ Operand := Tm.pair (Tm.var k) (Tm.var a)
  let w : Tm sig .pure Γ Operand := Tm.pair (Tm.var k) (Tm.var b)
  let r := jump (N := N) x
  have first := run_at (L := arr U) (r := run S r) f w ab
    (by rw [run_wk]; exact run_jump (reads_skip g _) (ba.passes.wk _) (j.wk _))
    (by rw [run_wk, run_wk]
        exact run_jump (reads_skip (reads_skip g _) _) ((ba.passes.wk _).wk _) ((j.wk _).wk _))
  let u := j.wk .unit
  have second := run_at (L := (arr U).wk) (r := r.wk) (reads_skip g .unit)
    (.pair (.var (.s k)) (.var (.s a))) (ba.up .unit) (u.wk .unit).call
    ((u.wk Operand).wk .unit).call
  rw [← run_wk] at second
  have op := (Der.congOp (L := arr U) (f := .write) (v := w) (v' := w) .unit (fun _ => rfl)
    (second.2.conseqEq (after w Q))).conseqEq ab.sub
  have ww := (raw (L := arr U) (r := .op .write v r.wk) w second.1).conseq ab.sub
  have same : D (.reg .part (arr U) (.op .write v r.wk) P Fx.none) := by
    refine (raw v u.call).conseq ?_
    intro γ p hp
    obtain ⟨_, t, e, _, l⟩ := owns γ hp
    change _ = Heap.single ((model N).val (.var k) γ) ((model N).val (.var a) γ) at e
    rw [e] at l
    apply need_mem _ _ hp
    simp only [v, Model.val.eq_5]
    exact ⟨_, t, l, l⟩
  have drop := derive (.writeWrite (.var k) (.var b) (.var a) r) ww same
  have id := derive (.writeSame (.var k) (.var a) r owns) same j.call
  exact first.2.transReg (op.transReg (drop.transReg id))

end

/-! ## Eliminating the proof-only operands -/

section

variable (e : Edit N Γ) (P : Assn (model N) Γ)

-- The extra binders occur only in a proof of a region equation about
-- the two adapters. They never enclose the user's label derivation.
def memory (mid : Bool) : Assn I (Word :: Word :: Loc :: Γ) where
  sat δ := {w | ∃ p q f : Heap N, p ∈ P.sat δ.1.1.1 ∧
    Join (Heap.single δ.1.1.2 δ.1.2) f p ∧ Join (Heap.single δ.1.1.2 δ.2) f q ∧
    p ∈ e.put.sat (δ.1.1.1, (δ.1.1.2, δ.2)) ∧ q ∈ e.undo.sat (δ.1.1.1, (δ.1.1.2, δ.1.2)) ∧
    w = if mid then q else p}
  smul_mem π δ w h := by
    obtain ⟨p, q, f, t, i, j, u, v, rfl⟩ := h
    refine ⟨π • p, π • q, π • f, P.smul_mem π _ _ t,
      Heap.smul_single π _ _ ▸ NomSepAlg.join_smul π i,
      Heap.smul_single π _ _ ▸ NomSepAlg.join_smul π j,
      e.put.smul_mem π _ _ u, e.undo.smul_mem π _ _ v, ?_⟩
    cases mid <;> rfl

def lift₃ (R : Assn I (Operand :: Γ)) := skip (skip (skip R Loc) Word) Word

theorem putPass : exactPass (lift₃ e.put) (memory e P false) (memory e P true)
    (.pair (.var (.s (.s .z))) (.var .z)) := by
  rintro ⟨⟨⟨γ, k⟩, a⟩, b⟩ _ ⟨p, q, f, t, i, j, u, v, rfl⟩
  simp only [Model.val.eq_5, Model.val_var]
  exact ⟨u, q, ⟨a, f, i, j⟩, _, q, f, t, i, j, u, v, rfl⟩

theorem undoPass : exactPass (lift₃ e.undo) (memory e P true) (memory e P false)
    (.pair (.var (.s (.s .z))) (.var (.s .z))) := by
  rintro ⟨⟨⟨γ, k⟩, a⟩, b⟩ _ ⟨p, q, f, t, i, j, u, v, rfl⟩
  simp only [Model.val.eq_5, Model.val_var]
  exact ⟨v, p, ⟨b, f, j, i⟩, p, _, f, t, i, j, u, v, rfl⟩

theorem remembers : (memory e P false).Entails ((pt (.var (.s (.s .z))) (.var (.s .z))).star .top) := by
  rintro ⟨⟨⟨γ, k⟩, a⟩, b⟩ _ ⟨p, q, f, t, i, j, u, v, rfl⟩
  refine ⟨_, f, ?_, trivial, i⟩
  change Heap.single k a = Heap.single ((model N).val (A := Loc) _ _) ((model N).val (A := Word) _ _)
  simp only [Model.val_var]
  rfl

theorem undo_run {U : Assn I (A :: Γ)} {x : Var Γ A}
    (c : e.covers P) (h : Can U x P) :
    D (.eqReg (arr U) (run e.put (run e.undo (jump x))) (jump x) P) := by
  have incl : P.Entails (memory e P false).ex.ex.ex := by
    intro δ p hp
    obtain ⟨q, k, a, b, f, i, j, u, v⟩ := c δ p hp
    exact ⟨k, a, b, p, q, f, hp, i, j, u, v, rfl⟩
  apply Der.conseqEq _ incl
  apply Der.exEq
  apply Der.exEq
  apply Der.exEq
  simp only [run_wk]
  have m : Can (skip (skip (skip U Loc) Word) Word) (.s (.s (.s x))) (memory e P false) := by
    rintro δ _ ⟨_, _, _, g, _, _, _, _, rfl⟩
    exact (((h.wk Loc).wk Word).wk Word) δ g
  exact twice (R := lift₃ e.put) (S := lift₃ e.undo) (fun δ => e.readPut δ.1.1.1)
    (fun δ => e.readUndo δ.1.1.1) m _ _ _ (putPass e P) (undoPass e P) (remembers e P)

end

/-! ## The two label adapters compose to the identity -/

section

variable {P Q : Assn (model N) Γ} {R : Assn (model N) (Operand :: Γ)}
  {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg}

theorem run_cong (f : Reads R) (c : Passes R P Q)
    (d : D (.eqReg L.wk.wk ((r.wk (A := Operand)).wk (A := .unit)) s.wk.wk Q.wk.wk)) :
    D (.eqReg L (run R r) (run R s) P) := by
  have tail : D (.eqReg L.wk (cont r) (cont s) (ready Q)) :=
    Der.congOp (L := L.wk) (𝓔 := effects N) (Sg := baseSpecs N)
      (F := frame (.var .z) Q.wk) (f := .write) (v := .var .z) (v' := .var .z) .unit (fun _ => rfl)
      (d.conseqEq (after (.var .z) Q.wk))
  apply Der.congSletReg (Der.congLam (L := L) (φ := .none) tail)
  refine (observe_type (T := ready Q) f ?_).reflReg
  intro γ p hp
  obtain ⟨v, q, u, i, j⟩ := c γ p hp
  exact ⟨v, u, ready_mem i j⟩

variable (e : Edit N (A :: Γ)) (U : Assn (model N) (A :: Γ))
theorem put (c : e.covers U) : Passes e.put U (e.image U) := by
  intro δ p h
  obtain ⟨q, t⟩ := c δ p h
  have m : q ∈ (e.image U).sat δ := ⟨p, h, t⟩
  obtain ⟨k, a, b, f, i, j, u, _⟩ := t
  exact ⟨(k, b), q, u, ⟨a, f, i, j⟩, m⟩

theorem undo : Passes e.undo (e.image U) U := by
  rintro δ q ⟨p, m, k, a, b, f, i, j, _, v⟩
  exact ⟨(k, a), p, v, ⟨b, f, j, i⟩, m⟩

theorem edit_expand (c : e.covers U) :
    let M := arr U
    let v := (edit e.put).ssubst (edit e.undo)
    D (.lab .part M v M) ∧ D (.eqLab M v .stoup M) := by
  dsimp only
  rw [edit_inline]
  let R := insert (insert (insert e.undo A) Operand) .unit
  let x : Var (.unit :: Operand :: A :: Γ) A := .s (.s .z)
  have ex : unroll R x = skip (skip e.undo Operand) .unit := by
    apply Assn.ext
    rintro ⟨δ, v⟩
    rw [unroll_mem, Model.val_var]
    rfl
  have a := edit_app (S := R) (fun δ => e.readUndo (δ.1.1.1.1, δ.2))
    ((((undo e U).ins A).ins Operand).ins .unit) (((Can.self (e.image U)).wk Operand).wk .unit)
  let s : RTm I (A :: Γ) (.arr A) .reg := .app (edit e.undo).wk (.var .z)
  have b : D (.reg .part (arr U).wk.wk.wk ((s.wk (A := Operand)).wk (A := .unit))
      (e.image U).wk.wk Fx.none) ∧ D (.eqReg (arr U).wk.wk.wk
      ((s.wk (A := Operand)).wk (A := .unit)) (run e.undo (jump .z)).wk.wk (e.image U).wk.wk) := by
    have id : (s.wk (A := Operand)).wk (A := .unit) = .app (edit R) (.var x) := by
      change RTm.app (edit e.undo).wk.wk.wk (.var x) = _
      rw [edit_wk, edit_wk, edit_wk]
    rw [id, run_wk, run_wk]
    rw [ex] at a
    exact a
  have t := run_type (L := (arr U).wk) e.readPut (put e U c) b.1
  have h := run_cong (L := (arr U).wk) e.readPut (put e U c) b.2
  have j := Can.self U
  have id := h.transReg (undo_run e U c j)
  have st : D (.lab .part (arr U) .stoup (arr U)) := .stoup
  exact ⟨Der.lam (𝓔 := effects N) (L := arr U) t,
    (Der.congLam (L := arr U) (φ := .none) id).transLab (eta st j.call).2⟩

theorem cancel (c : e.covers U) :
    D (.eqLab (arr U) (.slet (.slet .stoup (edit e.undo)) (edit e.put)) .stoup (arr U)) := by
  have a := edit_type e.readUndo (undo e U)
  have b := edit_type e.readPut (put e U c)
  have st : D (.lab .part (arr U) .stoup (arr U)) := .stoup
  have drop := Der.stoupBetaLab (.sletLab st a) a
  obtain ⟨t, h⟩ := edit_expand e U c
  exact (Der.congSletLab drop b.reflLab).transLab ((Der.stoupBetaLab (.sletLab a b) t).transLab h)

end

end SSA.BorrowedCell.Proofs
