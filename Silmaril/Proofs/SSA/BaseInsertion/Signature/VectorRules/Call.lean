module

public import Silmaril.SSA.BaseInsertion.Signature.VectorRules.Defs
public import Silmaril.SSA.BaseObservations.Vector.Thms
public import Silmaril.SSA.FreshRefill.Cancel.Thms
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Redirect

/-! # Inlining and redirecting the caller of a vector specification

Neel Krishnaswami’s *ssa-v2*, §4.10. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs
open Nom Ref BaseStructure FreshRefill BaseObservations
open scoped Pointwise
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy} {A : sig.Ty}
local notation "Md" => model N

def liftVar : (n : ℕ) → {Γ : Ctx sig} → Var Γ loc → Var (context Md n Γ) loc
  | 0, _, x => x
  | n+1, _, x => liftVar n (.s x)

theorem redirect_generate (n : ℕ) (x : Var Γ loc) (r : RTm Md (context Md n Γ) k .reg) :
    redirect x (generate n r) = generate n (redirect (liftVar (N := N) n x) r) := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => exact congrArg RTm.new (ih (.s x) r)

theorem redirect_lift (n : ℕ) (x : Var Γ loc) (r : RTm Md Γ k .reg) :
    redirect (liftVar (N := N) n x) (liftTail n r) = liftTail n (redirect x r) := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => exact (ih (.s x) r.wk).trans (congrArg (liftTail n) (redirect_wk r x))

private theorem redirect_caller (n : ℕ) (x : Var Γ loc) (r : RTm Md (A :: Γ) k .reg) :
    redirect (.s (liftVar (N := N) n x)) (liftCaller n r) = liftCaller n (redirect (.s x) r) := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih =>
    exact (ih (.s x) (r.ren Ren.wk.lift)).trans
      (congrArg (liftCaller n) (redirect_ren r (.s x) Ren.wk.lift))

theorem redirect_call (x : Var Γ loc) (n : ℕ) (P : Assn Md Γ) (Q : Assn Md (A :: context Md n Γ))
    (r : RTm Md (A :: Γ) k .reg) :
    redirect x (vectorCall n P Q r) = vectorCall n P Q (redirect (.s x) r) := by
  simp only [vectorCall, redirect, redirect_wk, redirect_generate, redirect_caller]

private theorem den_names (n : ℕ) (Q : Assn Md (A :: context Md n Γ))
    (r : RTm Md (A :: Γ) k .reg) (γ : (Md).env Γ) :
    (generate n (.inhale A Q (liftCaller n r))).den γ =
      Tree.bind ((introNames n Q).den γ) (fun y => r.den (γ, y)) := by
  induction n generalizing Γ with
  | zero =>
    simp only [introNames, generate, liftCaller, RTm.den, Model.val_var, Tree.bind_assoc, Tree.ret_bind]
    rfl
  | succ n ih =>
    simp only [introNames, generate, liftCaller, RTm.den, Tree.bind_assoc]
    congr 1
    funext a
    rw [ih]
    congr 1
    funext y
    rw [RTm.den_ren, Model.renEnv_lift, Model.renEnv_wk]

theorem den_call (n : ℕ) (P : Assn Md Γ) (Q : Assn Md (A :: context Md n Γ))
    (r : RTm Md (A :: Γ) k .reg) (γ : (Md).env Γ) :
    (vectorCall n P Q r).den γ = (RTm.slet (.lam r) (Vector.statement n P Q)).den γ := by
  simp only [vectorCall, Vector.statement, RTm.den, Tree.bind_assoc]
  congr 1
  funext i
  rw [RTm.den_wk, RTm.den_wk, den_names]

variable {n : ℕ} {P F : Assn (model N) Γ} {Q : Assn (model N) (A :: context (model N) n Γ)}
  {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx}

private theorem precise_zero {U : Assn Md (A :: Γ)}
    (hp : Silmaril.SSA.FixIgnores.Precise (I := Md) P) (hq : ∀ γ, (outputs (U.fam γ)).Subsingleton)
    (ht : ValidReg .tot (.arr A (Vector.hidden (I := Md) 0 U) .one) c P ε) (hn : ε.nb) :
    AgreeReg c (Vector.statement (I := Md) 0 P U) P := by
  intro γ
  let R := (P.wk (A := .unit)).fam γ
  have pre : {h | ∃ x, h ∈ R.sat x} = P.sat γ := by ext; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  have post : (LTyR.arr A (Vector.hidden (I := Md) 0 U) .one).post γ = outputs (U.fam γ) := by
    ext v
    exact ⟨fun ⟨_, _, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨γ, ∅, ⟨rfl, rfl⟩, h⟩⟩
  have tr := (ht γ).1
  have nb := (ht γ).holds.2.2.2 hn
  rw [← pre, post] at tr
  rw [← pre] at nb
  have e := replace_zero (machine N) R (U.fam γ) (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) Heap.w1 (hp γ) (hq γ) tr nb
  rw [pre] at e
  have iden : (introNames 0 U).den γ = (Md).inhale A (U.fam γ) := by
    simp only [introNames, generate, RTm.den, Model.val_var]
    exact Tree.bind_ret _
  have tail : (fun u : (Md).ty .unit => (introNames 0 U).wk.den (γ, u)) = (fun _ => (Md).inhale A (U.fam γ)) := by
    funext u
    rw [RTm.den_wk, iden]
  simp only [Vector.statement, RTm.den, tail]
  exact e

theorem vector_agree (hp : (∀ γ, (P.sat γ).Subsingleton) ∨ n = 0 ∧ Silmaril.SSA.FixIgnores.Precise (I := Md) P)
    (hq : ∀ δ, (outputs (Q.fam δ)).Subsingleton)
    (ht : ValidReg .tot (.arr A (Vector.hidden (I := Md) n Q) .one) c P ε) (hn : ε.nb) (r : RTm Md (A :: Γ) k .reg) :
    AgreeReg (.slet (.lam r) c) (vectorCall n P Q r) (P.star F) := by
  have h : AgreeReg c (Vector.statement n P Q) P := by
    rcases hp with hp | ⟨rfl, hp⟩
    · exact Vector.agreement equivariant noInvent Heap.w1 hp hq ht hn
    · exact precise_zero hp hq ht hn
  intro γ
  rw [den_call]
  exact Machine.Agree.prefix (Machine.withGhost_equivariant equivariant) (Machine.withGhost_noInvent noInvent Heap.w1)
    (c.supports_den γ) ((Vector.statement n P Q).supports_den γ)
    (funSupports_cont r γ id fun _ _ => rfl) (h.frame F γ)

end SSA.BaseInsertion.Signature.Proofs
