module

public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: formulas over a context, and the assertions of the specifications

What a derivation about the standard model uses, beside the rules.

* `Std.numT n`: the numeral `n`, a value.  `val_numT`, `val_var_z`, `val_var_s`: the values of the
  terms of the examples.
* `Std.BodyIn Γ`, with `emp`, `pt`, `ptAny`, `star`, `lock`, `hdl`, `wk`: a formula of `Std/Thr.lean`
  for each environment.  `BodyIn.fml b n`: the `FmlIn` with the level `n`.
* `fml_pt_assn`, `fml_ptAny_assn`, `fml_lock_assn`, `fml_hdl_assn`, `fml_emp_assn`: the meaning of
  each, as an assertion of the calculus: `l ↦ v`, `l ↦ −`, `lock_q(ℓ, R)`, `handle(a, Q)`, `emp`.
* `alloc_preAt`, …, `free_postAt`: the pre- and postconditions of the specifications of
  `Std/Specs.lean`, as assertions.
* `pt_wk_num`, `pt_wk_var`, `ptAny_wk`, `isNum_wk`: weakening of the assertions about a variable.
  `ptAny_eq_ex`: `x ↦ −` is `∃v. x ↦ v`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- The numeral `n`. -/
def numT (n : ℕ) : Tm sig .pure Γ (.base .val) := .pop (SPOp.num n) .unit

theorem val_numT (n : ℕ) (γ : (model 𝔸).env Γ) : (model 𝔸).val (numT n) γ = Val.num n := by
  simp only [numT, Model.val]
  rfl

theorem val_var_z {A : sig.Ty} (γ : (model 𝔸).env (A :: Γ)) :
    (model 𝔸).val (.var .z) γ = γ.2 := by
  simp only [Model.val, Model.var]

theorem val_var_s {A B : sig.Ty} (x : Var Γ B) (γ : (model 𝔸).env (A :: Γ)) :
    (model 𝔸).val (.var (.s x)) γ = (model 𝔸).val (.var x) γ.1 := by
  simp only [Model.val, Model.var]

/-! ## Assertions about the state -/

/-- `v = n ∧ emp` -/
def isNum (v : Tm sig .pure Γ (.base .val)) (n : ℕ) : Ref.Assn (model 𝔸) Γ :=
  (Assn.eq v (numT n)).and Assn.emp

theorem mem_isNum {v : Tm sig .pure Γ (.base .val)} {n : ℕ} {γ : (model 𝔸).env Γ} {h : Heap 𝔸} :
    h ∈ (isNum v n).sat γ ↔ (model 𝔸).val v γ = Val.num n ∧ h = emp := by
  show ((model 𝔸).val v γ = (model 𝔸).val (numT n) γ ∧ h = emp) ↔ _
  rw [val_numT]

theorem mem_pt {l : Tm sig .pure Γ (.base .loc)} {v : Tm sig .pure Γ (.base .val)}
    {γ : (model 𝔸).env Γ} {h : Heap 𝔸} :
    h ∈ (pt l v).sat γ ↔ h = Heap.single ((model 𝔸).val l γ) ((model 𝔸).val v γ) := Iff.rfl

theorem mem_ptAny {l : Tm sig .pure Γ (.base .loc)} {γ : (model 𝔸).env Γ} {h : Heap 𝔸} :
    h ∈ (ptAny l).sat γ ↔ ∃ v, h = Heap.single ((model 𝔸).val l γ) v := Iff.rfl

theorem pt_wk_num {A : sig.Ty} (x : Var Γ (.base .loc)) (n : ℕ) :
    (pt (𝔸 := 𝔸) (.var x) (numT n)).wk (A := A) = pt (.var (.s x)) (numT n) :=
  Assn.ext fun γ => Set.ext fun h => by
    show h ∈ (pt (.var x) (numT n)).sat γ.1 ↔ _
    rw [mem_pt, mem_pt, val_var_s, val_numT, val_numT]

theorem pt_wk_var {A : sig.Ty} (x : Var Γ (.base .loc)) (y : Var Γ (.base .val)) :
    (pt (𝔸 := 𝔸) (.var x) (.var y)).wk (A := A) = pt (.var (.s x)) (.var (.s y)) :=
  Assn.ext fun γ => Set.ext fun h => by
    show h ∈ (pt (.var x) (.var y)).sat γ.1 ↔ _
    rw [mem_pt, mem_pt, val_var_s, val_var_s]

theorem ptAny_wk {A : sig.Ty} (x : Var Γ (.base .loc)) :
    (ptAny (𝔸 := 𝔸) (.var x)).wk (A := A) = ptAny (.var (.s x)) :=
  Assn.ext fun γ => Set.ext fun h => by
    show h ∈ (ptAny (.var x)).sat γ.1 ↔ _
    rw [mem_ptAny, mem_ptAny, val_var_s]

/-! ## Formulas over a context -/

variable (𝔸 Γ) in
/-- A formula over `Γ`, without its level: a closed formula for each environment. -/
structure BodyIn where
  /-- the closed formula at an environment -/
  «at» : (model 𝔸).env Γ → Body 𝔸
  at_smul : ∀ (π : FinPerm 𝔸) (γ : (model 𝔸).env Γ), «at» (π • γ) = π • «at» γ

namespace BodyIn

/-- `emp` -/
def emp : BodyIn 𝔸 Γ := ⟨fun _ => .emp, fun _ _ => rfl⟩

/-- `l ↦ v` -/
def pt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) : BodyIn 𝔸 Γ :=
  ⟨fun γ => .pt ((model 𝔸).val l γ) ((model 𝔸).val v γ), fun π γ => by
    rw [(model 𝔸).val_smul, (model 𝔸).val_smul]
    rfl⟩

/-- `l ↦ −` -/
def ptAny (l : Tm sig .pure Γ (.base .loc)) : BodyIn 𝔸 Γ :=
  ⟨fun γ => .ptAny ((model 𝔸).val l γ), fun π γ => by
    rw [(model 𝔸).val_smul]
    rfl⟩

/-- `φ ∗ ψ` -/
def star (b b' : BodyIn 𝔸 Γ) : BodyIn 𝔸 Γ :=
  ⟨fun γ => .star (b.at γ) (b'.at γ), fun π γ => by
    rw [b.at_smul, b'.at_smul]
    rfl⟩

/-- `lock_q(ℓ, (R, n))` -/
def lock (R : BodyIn 𝔸 Γ) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (ℓ : Tm sig .pure Γ (.base .lck))
    (n : ℕ) : BodyIn 𝔸 Γ :=
  ⟨fun γ => .lock q hq hq' ((model 𝔸).val ℓ γ) (R.at γ) n, fun π γ => by
    rw [(model 𝔸).val_smul, R.at_smul]
    rfl⟩

/-- `handle(a, (Q, n))` -/
def hdl (Q : BodyIn 𝔸 Γ) (a : Tm sig .pure Γ (.base .tid)) (n : ℕ) : BodyIn 𝔸 Γ :=
  ⟨fun γ => .hdl ((model 𝔸).val a γ) (Q.at γ) n, fun π γ => by
    rw [(model 𝔸).val_smul, Q.at_smul]
    rfl⟩

/-- Weakening by one variable. -/
def wk {A : sig.Ty} (b : BodyIn 𝔸 Γ) : BodyIn 𝔸 (A :: Γ) :=
  ⟨fun γ => b.at γ.1, fun π γ => b.at_smul π γ.1⟩

/-- The formula with the level `n`. -/
def fml (b : BodyIn 𝔸 Γ) (n : ℕ) : FmlIn (thr 𝔸) Γ where
  «at» γ := ⟨b.at γ, n⟩
  at_smul π γ := by
    rw [b.at_smul]
    rfl
  lv := n
  lvl_at _ := rfl

end BodyIn

end

end Std

end SSA
