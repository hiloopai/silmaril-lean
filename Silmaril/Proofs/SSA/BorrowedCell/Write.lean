module

public import Silmaril.Proofs.SSA.BorrowedCell.Observe

/-! # Typing the write and its continuation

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

def allows (p : Heap N) (v : N × Val N) (q : Heap N) : Prop :=
  ∃ a f, Join (Heap.single v.1 a) f p ∧ Join (Heap.single v.1 v.2) f q

def Passes (R : Assn I (Operand :: Γ)) (P Q : Assn I Γ) : Prop :=
  ∀ γ p, p ∈ P.sat γ → ∃ v q, p ∈ R.sat (γ, v) ∧ allows p v q ∧ q ∈ Q.sat γ

def frame (v : Tm sig .pure Γ Operand) (Q : Assn I Γ) : Assn I Γ where
  sat γ := {f | (Heap.single ((model N).val v γ).1 ((model N).val v γ).2).union f ∈ Q.sat γ}
  smul_mem π γ f h := by
    have g := Q.smul_mem π γ _ h
    rw [Heap.smul_union, Heap.smul_single] at g
    change (Heap.single ((model N).val v (π • γ)).1 ((model N).val v (π • γ)).2).union (π • f) ∈ Q.sat (π • γ)
    rw [Model.val_smul]
    exact g

def need (v : Tm sig .pure Γ Operand) (Q : Assn I Γ) :=
  (((baseSpecs N).sp .write).preAt v .unit).star (frame v Q)

variable {P Q : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg}

theorem need_mem (v : Tm sig .pure Γ Operand) {γ : (model N).env Γ} {p q : Heap N}
    (h : allows p ((model N).val v γ) q) (g : q ∈ Q.sat γ) : p ∈ (need v Q).sat γ := by
  obtain ⟨a, f, i, j⟩ := h
  refine ⟨_, f, ⟨a, rfl⟩, ?_, i⟩
  rwa [j.2] at g

theorem after (v : Tm sig .pure Γ Operand) (Q : Assn I Γ) :
    ((((baseSpecs N).sp .write).postAt v .unit).star (frame v Q).wk).Entails Q.wk := by
  rintro ⟨γ, _⟩ q ⟨s, f, e, p, j⟩
  change s = Heap.single ((model N).val v γ).1 ((model N).val v γ).2 at e
  rw [j.2, e]
  exact p

theorem raw (v : Tm sig .pure Γ Operand)
    (a : D (.reg .part L.wk (r.wk (A := .unit)) Q.wk Fx.none)) :
    D (.reg .part L (.op .write v r.wk) (need v Q) Fx.none) :=
  (Der.op (f := .write) (𝓔 := effects N) (ε := Fx.none) v .unit
    (a.conseq (after v Q))).subEffectReg (Fx.le_none _)

def ready (Q : Assn I Γ) := need (Tm.var (Var.z (Γ := Γ) (A := Operand))) Q.wk

theorem ready_mem {γ : (model N).env Γ} {p q : Heap N} {v : N × Val N}
    (h : allows p v q) (g : q ∈ Q.sat γ) : p ∈ (ready Q).sat (γ, v) := by
  apply need_mem (.var .z) (Q := Q.wk) (γ := (γ, v)) (q := q) _ g
  rwa [Model.val_var]

variable {R : Assn (model N) (Operand :: Γ)}

theorem run_type (f : Reads R) (h : Passes R P Q)
    (d : D (.reg .part L.wk.wk ((r.wk (A := Operand)).wk (A := .unit)) Q.wk.wk Fx.none)) :
    D (.reg .part L (run R r) P Fx.none) := by
  have a : D (.lab .part L (.lam (cont r)) (arr (ready Q))) :=
    Der.lam (𝓔 := effects N) (raw (.var .z) d)
  refine a.sletReg (observe_type f ?_)
  intro γ p hp
  obtain ⟨v, q, u, i, j⟩ := h γ p hp
  exact ⟨v, u, ready_mem i j⟩

theorem run_at (f : Reads R) (v : Tm sig .pure Γ Operand)
    (ok : ∀ γ p, p ∈ P.sat γ → p ∈ R.sat (γ, (model N).val v γ) ∧
      ∃ q, allows p ((model N).val v γ) q ∧ q ∈ Q.sat γ)
    (a : D (.reg .part L.wk (r.wk (A := .unit)) Q.wk Fx.none))
    (d : D (.reg .part L.wk.wk ((r.wk (A := Operand)).wk (A := .unit)) Q.wk.wk Fx.none)) :
    D (.reg .part L (.op .write v r.wk) P Fx.none) ∧ D (.eqReg L (run R r) (.op .write v r.wk) P) := by
  let M := arr (ready Q)
  have k : D (.lab .part L (.lam (cont r)) M) := Der.lam (𝓔 := effects N) (raw (.var .z) d)
  have b : P.Entails ((ready Q).subst v) := by
    intro γ p hp
    obtain ⟨q, g, e⟩ := (ok γ p hp).2
    exact ready_mem g e
  have o := (observe_at f v (fun γ p hp => (ok γ p hp).1) b).2
  have j : D (.reg .part M (.app .stoup v) P Fx.none) :=
    (Der.app (𝓔 := effects N) (ε := Fx.none) .stoup v (Fx.le_refl _)).conseq b
  have un := (k.app v (ε := Fx.none) (Fx.le_refl _)).conseq b
  have op : D (.reg .part L (.op .write v r.wk) P Fx.none) := by
    refine (raw v a).conseq ?_
    intro γ p hp
    obtain ⟨q, g, e⟩ := (ok γ p hp).2
    exact need_mem v g e
  have beta := Der.arrBeta un ((cont_beta r v).symm ▸ op)
  rw [cont_beta] at beta
  exact ⟨op, ((k.reflLab.congSletReg o).transReg (Der.stoupBetaReg (k.sletReg j) un)).transReg beta⟩

end

/-! ## Adapter calls at known arguments -/

section

variable {U : Assn (model N) (A :: Γ)} {x : Var Γ A} {P Q : Assn (model N) Γ}
    {R : Assn (model N) (Operand :: Γ)}

def Can (U : Assn I (A :: Γ)) (x : Var Γ A) (P : Assn I Γ) :=
  P.Entails (U.subst (.var x))

theorem Can.wk (g : Can U x P) (B : sig.Ty) : Can (skip U B) (.s x) P.wk := by
  rintro ⟨γ, b⟩ p h
  have e := g γ h
  change p ∈ U.sat (γ, (model N).val (.var x) γ) at e
  change p ∈ U.sat (γ, (model N).val (.var (.s x)) (γ, b))
  rw [Model.val_var] at e ⊢
  exact e

theorem Can.self (U : Assn I (A :: Γ)) : Can (skip U A) .z U := by
  rintro ⟨γ, a⟩ p h
  change p ∈ U.sat (γ, (model N).val (.var .z) (γ, a))
  rw [Model.val_var]
  exact h

theorem Can.call (g : Can U x P) : D (.reg .part (arr U) (jump x) P Fx.none) :=
  .conseq (.app .stoup (.var x) (Fx.le_refl _)) g

theorem Passes.wk (h : Passes R P Q) (B : sig.Ty) : Passes (skip R B) P.wk Q.wk :=
  fun δ => h δ.1

theorem run_jump (f : Reads R) (h : Passes R P Q) (g : Can U x Q) :
    D (.reg .part (arr U) (run R (jump x)) P Fx.none) :=
  run_type f h ((g.wk Operand).wk .unit).call

variable {S : Assn (model N) (Operand :: A :: Γ)} {V : Assn (model N) (A :: Γ)}
theorem Passes.ins (h : Passes S V U) (B : sig.Ty) : Passes (insert S B) (skip V B) (skip U B) :=
  fun δ => h (δ.1.1, δ.2)

theorem edit_type (f : Reads S) (h : Passes S V U) : D (.lab .part (arr U) (edit S) (arr V)) :=
  .lam (𝓔 := effects N) (L := arr U) (ε := Fx.none) (run_jump f h (Can.self U))

def unroll (S : Assn I (Operand :: A :: Γ)) (x : Var Γ A) : Assn I (Operand :: Γ) :=
  S.substS ((Subst.id Γ).cons (.var x)).lift

theorem unroll_mem (S : Assn I (Operand :: A :: Γ)) (x : Var Γ A) (δ : (model N).env Γ)
    (v : N × Val N) : (unroll S x).sat (δ, v) = S.sat ((δ, (model N).val (.var x) δ), v) := by
  change S.sat ((model N).substEnv ((Subst.id Γ).cons (.var x)).lift (δ, v)) = _
  rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id]

theorem edit_app (f : Reads S) (h : Passes S V U) (g : Can V x P) :
    D (.reg .part (arr U) (.app (edit S) (.var x)) P Fx.none) ∧
    D (.eqReg (arr U) (.app (edit S) (.var x)) (run (unroll S x) (jump x)) P) := by
  have d : D (.reg .part (arr U) (.app (edit S) (.var x)) P Fx.none) :=
    ((edit_type f h).app (.var x) (Fx.le_refl _)).conseq g
  have f' : Reads (unroll S x) := by
    intro δ w p q a b v z j k h₁ h₂
    change q ∈ (unroll S x).sat (δ, v) at h₁
    change b ∈ (unroll S x).sat (δ, z) at h₂
    rw [unroll_mem] at h₁ h₂
    exact f _ j k h₁ h₂
  have pass : Passes (unroll S x) P (U.subst (.var x)) := by
    intro δ p hp
    obtain ⟨v, q, m, a, b⟩ := h (δ, (model N).val (.var x) δ) p (g δ hp)
    exact ⟨v, q, (unroll_mem S x δ v).symm ▸ m, a, b⟩
  have b := run_jump f' pass (U := U) (x := x) (fun _ _ h => h)
  have e : (run S (jump .z)).subst₁ (.var x) = run (unroll S x) (jump x) := by
    unfold RTm.subst₁
    rw [run_subst]
    change run _ (.app .stoup (Tm.subst _ (.var .z))) = _
    simp only [Tm.subst, Tm.up_pure]
    rfl
  exact ⟨d, e ▸ Der.arrBeta d (e.symm ▸ b)⟩

end

end SSA.BorrowedCell.Proofs
