module

public import Silmaril.SSA.ContextsComparison.Feedback.Defs
public import Silmaril.SSA.ContextsComparison.UpTo.Thms
public import Silmaril.SSA.HeapInterference.Thms

/-! # Deriving the premises without either deferred rule -/

public section

namespace SSA.ContextsComparison.Feedback.Proofs

open Nom Ref SepAlg SSA.Std HeapInterference
open scoped ProdAlg

local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)
local notation "T" => thr ℕ
local notation "InCell" => Assn.wk (liftA (thr ℕ) Q) (A := Ty.unit)

variable {l : sig.LTy} {L : LTyR (thr ℕ).parts ctx l} {t t' : Label l} {φ : Fx} {b : Bool}

private theorem cl : CLaw.SubstClosed (eff ℕ) (ax ℕ) :=
  CLaw.substClosed ax_substClosed

private theorem hd (γ : (model ℕ).env (.unit :: ctx)) :
    (((Q.wk (A := .unit)).wk (A := .unit)).fam γ).Determinate := by
  change ((Q.wk (A := .unit)).fam γ.1).Determinate
  rw [Q, family_eq]
  exact determinate _ _

private theorem jump (h : D (.lab .part L t (full φ))) :
    D (.reg .part L.wk (.app t.wk (.var .z)) InCell φ) :=
  .app .part (h.wk_lab cl .unit) (.var .z) (Fx.le_refl _)

private theorem preHavoc {r : CTm T (.unit :: ctx) l .reg}
    (h : D (.reg .part L.wk r InCell φ)) :
    D (.reg .part L.wk (CTm.havoc Q.wk r) InCell Fx.none) := by
  have h' : D (.reg .part L.wk r ((liftA T Q.wk).star .emp) φ) := by rwa [star_emp]
  have v := UpTo.typing cl hd h'
  rw [star_emp] at v
  exact .subEffectReg .part v (Fx.le_none _)

private theorem hv_typed (h : D (.lab .part L t (full φ))) : D (.lab .part L (hv t) (full Fx.none)) :=
  .lam .part (preHavoc (jump h))

private theorem cong {r r' : CTm T (.unit :: ctx) l .reg} (e : D (.eqReg b L.wk r r' InCell)) :
    D (.eqReg b L.wk (CTm.havoc Q.wk r) (CTm.havoc Q.wk r') InCell) := by
  have e' : D (.eqReg b L.wk r r' ((liftA T Q.wk).star .emp)) := by rwa [star_emp]
  have v := UpTo.congruence cl hd e'
  rwa [star_emp] at v

private theorem hv_cong (h : D (.eqLab b L t t' (full φ))) :
    D (.eqLab b L (hv t) (hv t') (full φ)) :=
  .congLam φ (cong (.congApp (h.wk_eqLab cl .unit) (.var .z)))

theorem body_typed (M : LTyR (thr ℕ).parts ctx U) (μ : Mode) :
    D (.lab μ (.prod empty M) body M) :=
  .snd μ (.stoup μ)

theorem loop_typed (M : LTyR (thr ℕ).parts ctx U) :
    D (.lab .part empty loop M) :=
  .fix (.stoup .part) (body_typed M .part)

theorem masked_typed (φ : Fx) :
    D (.lab .part (.prod empty (full φ)) masked (full Fx.none)) ∧
    D (.lab .part (.prod empty (full φ)) (hv masked) (full Fx.none)) := by
  have h := hv_typed (body_typed (full φ) .part)
  have t : D (.lab .part (.prod empty (full φ)) masked (full Fx.none)) :=
    .snd .part (.pair .part (.fst .part (.stoup .part)) h)
  exact ⟨t, hv_typed t⟩

theorem hv_loop_typed : D (.lab .part empty (hv loop) (full Fx.none)) :=
  hv_typed (loop_typed (full Fx.one))

private theorem idem_body (b : Bool) (φ : Fx) :
    D (.eqLab b (.prod empty (full φ)) (hv (hv body)) (hv body) (full Fx.none)) := by
  have h := body_typed (full φ) .part
  have j := jump h
  have v := preHavoc j
  have β : D (.eqReg b (LTyR.prod empty (full φ)).wk (.app (hv body).wk (.var .z))
      (CTm.havoc Q.wk (.app body.wk (.var .z))) InCell) := by
    let r : CTm T (.unit :: ctx) (.prod U U) .reg := CTm.havoc Q.wk (.app body.wk (.var .z))
    have er : (r.ren (Ren.wk (A := .unit)).lift).subst₁ (.var .z) = r := by
      rw [CTm.subst₁, ← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen,
        Subst.lift_comp_cons, Subst.comp_id]
      have iden : (Subst.ofRen (Ren.wk (Γ := ctx) (A := .unit))).cons (.var .z) =
          Subst.id (.unit :: ctx) := by
        funext A x
        cases x <;> rfl
      rw [iden, show r = CTm.havoc Q.wk _ from rfl, CTm.subst_havoc, Assn.substS_id]
      simp [CTm.wk, CTm.ren, CTm.subst, Tm.subst_id]
    change D (.eqReg b _ _ r InCell)
    change D (.reg .part _ r InCell Fx.none) at v
    rw [← er]
    exact .arrBeta (jump (hv_typed h)) (er.symm ▸ v)
  have w : D (.reg .part (LTyR.prod empty (full φ)).wk (.app body.wk (.var .z))
      ((liftA T Q.wk).star .emp) φ) := by rwa [star_emp]
  have eq := UpTo.idem (b := b) cl hd w
  rw [star_emp] at eq
  exact .congLam Fx.none (.transReg (cong β) eq)

/-- The exact body equation of fix-ignores is derivable for either
flag and any recursive effect, including the effect of return. -/
theorem ignores_premise (b : Bool) (φ : Fx) :
    D (.eqLab b (.prod empty (full φ)) masked (hv masked) (full φ)) := by
  have h := hv_typed (body_typed (full φ) .part)
  have e : D (.eqLab b (.prod empty (full φ)) masked (hv body) (full Fx.none)) :=
    .andBeta2 (masked_typed φ).1 h
  exact .effLab (.transLab e (.symmLab (.transLab (hv_cong e) (idem_body b φ)))) rfl rfl

private theorem prefix_typed {μ : Mode} (h : D (.lab μ L t empty)) :
    D (.lab μ L (give.ssubst t) (full Fx.detNb)) := by
  have exit : D (.reg μ L.wk.wk (.app t.wk.wk (.var (.s .z)))
      ((Assn.emp : CAssn T (.unit :: ctx)).wk.and (Assn.eqTop (.unit : Tm sig .pure (.unit :: ctx) .unit)))
      Fx.one) := by
    apply CDer.conseq μ (.app μ ((h.wk_lab cl .unit).wk_lab cl .unit) (.var (.s .z)) (Fx.le_refl _))
    exact fun _ _ hx => hx.1
  have e := CDer.exhale (𝓔 := eff ℕ) (F := .emp) (P := Q.wk.wk)
    (L := L.wk) (ε := Fx.one) μ .unit hd exit
  rw [star_emp] at e
  exact .lam μ (.subEffectReg (ε' := Fx.detNb) μ e
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩)

/-- Exhaling the exact cell has a total typing with the deterministic,
nonblocking effect. -/
theorem give_typed : D (.lab .tot empty give (full Fx.detNb)) :=
  prefix_typed (.stoup .tot)

theorem give_loop_typed : D (.lab .part empty (give.ssubst loop) (full Fx.detNb)) :=
  prefix_typed (loop_typed empty)

/-- Projection β derives the commuting square of fix-sim at the
invariant, for either equation flag. -/
theorem simulation_square (b : Bool) :
    D (.eqLab b (.prod empty empty)
      (body.ssubst (.pair (.fst .stoup) (give.ssubst (.snd .stoup))))
      (give.ssubst body) (full Fx.detNb)) := by
  have h := prefix_typed (body_typed empty .part)
  exact .andBeta2 (.snd .part (.pair .part (.fst .part (.stoup .part)) h)) h

end SSA.ContextsComparison.Feedback.Proofs
