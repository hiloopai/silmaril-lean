module

public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16}

/-- The numeral `n`. -/
def numTD16 (n : ℕ) : Tm sigD16 .pure Γ (.base .val) := .pop (SPOp.num n) .unit

theorem val_numTD16 (n : ℕ) (γ : (modelD16 𝔸).env Γ) : (modelD16 𝔸).val (numTD16 n) γ = Val.num n := by
  simp only [numTD16, ModelD16.val]
  rfl

theorem val_var_zD16 {A : sigD16.Ty} (γ : (modelD16 𝔸).env (A :: Γ)) :
    (modelD16 𝔸).val (.var .z) γ = γ.2 := by
  simp only [ModelD16.val, ModelD16.var]

theorem val_var_sD16 {A B : sigD16.Ty} (x : Var Γ B) (γ : (modelD16 𝔸).env (A :: Γ)) :
    (modelD16 𝔸).val (.var (.s x)) γ = (modelD16 𝔸).val (.var x) γ.1 := by
  simp only [ModelD16.val, ModelD16.var]

/-! ## Assertions about the state -/

/-- `v = n ∧ emp` -/
def isNumD16 (v : Tm sigD16 .pure Γ (.base .val)) (n : ℕ) : Ref.AssnD16 (modelD16 𝔸) Γ :=
  (AssnD16.eq v (numTD16 n)).and AssnD16.emp

theorem mem_isNumD16 {v : Tm sigD16 .pure Γ (.base .val)} {n : ℕ} {γ : (modelD16 𝔸).env Γ} {h : Heap 𝔸} :
    h ∈ (isNumD16 v n).sat γ ↔ (modelD16 𝔸).val v γ = Val.num n ∧ h = emp := by
  show ((modelD16 𝔸).val v γ = (modelD16 𝔸).val (numTD16 n) γ ∧ h = emp) ↔ _
  rw [val_numTD16]

theorem mem_ptD16 {l : Tm sigD16 .pure Γ (.base .loc)} {v : Tm sigD16 .pure Γ (.base .val)}
    {γ : (modelD16 𝔸).env Γ} {h : Heap 𝔸} :
    h ∈ (ptD16 l v).sat γ ↔ h = Heap.single ((modelD16 𝔸).val l γ) ((modelD16 𝔸).val v γ) := Iff.rfl

theorem mem_ptAnyD16 {l : Tm sigD16 .pure Γ (.base .loc)} {γ : (modelD16 𝔸).env Γ} {h : Heap 𝔸} :
    h ∈ (ptAnyD16 l).sat γ ↔ ∃ v, h = Heap.single ((modelD16 𝔸).val l γ) v := Iff.rfl

theorem pt_wk_numD16 {A : sigD16.Ty} (x : Var Γ (.base .loc)) (n : ℕ) :
    (ptD16 (𝔸 := 𝔸) (.var x) (numTD16 n)).wk (A := A) = ptD16 (.var (.s x)) (numTD16 n) :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show h ∈ (ptD16 (.var x) (numTD16 n)).sat γ.1 ↔ _
    rw [mem_ptD16, mem_ptD16, val_var_sD16, val_numTD16, val_numTD16]

theorem pt_wk_varD16 {A : sigD16.Ty} (x : Var Γ (.base .loc)) (y : Var Γ (.base .val)) :
    (ptD16 (𝔸 := 𝔸) (.var x) (.var y)).wk (A := A) = ptD16 (.var (.s x)) (.var (.s y)) :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show h ∈ (ptD16 (.var x) (.var y)).sat γ.1 ↔ _
    rw [mem_ptD16, mem_ptD16, val_var_sD16, val_var_sD16]

theorem ptAny_wkD16 {A : sigD16.Ty} (x : Var Γ (.base .loc)) :
    (ptAnyD16 (𝔸 := 𝔸) (.var x)).wk (A := A) = ptAnyD16 (.var (.s x)) :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show h ∈ (ptAnyD16 (.var x)).sat γ.1 ↔ _
    rw [mem_ptAnyD16, mem_ptAnyD16, val_var_sD16]

/-! ## Formulas over a context -/

variable (𝔸 Γ) in
/-- A formula over `Γ`, without its level: a closed formula for each environment. -/
structure BodyInD16 where
  /-- the closed formula at an environment -/
  «at» : (modelD16 𝔸).env Γ → Body 𝔸
  at_smul : ∀ (π : FinPerm 𝔸) (γ : (modelD16 𝔸).env Γ), «at» (π • γ) = π • «at» γ

namespace BodyInD16

/-- `emp` -/
def emp : BodyInD16 𝔸 Γ := ⟨fun _ => .emp, fun _ _ => rfl⟩

/-- `l ↦ v` -/
def pt (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) : BodyInD16 𝔸 Γ :=
  ⟨fun γ => .pt ((modelD16 𝔸).val l γ) ((modelD16 𝔸).val v γ), fun π γ => by
    rw [(modelD16 𝔸).val_smul, (modelD16 𝔸).val_smul]
    rfl⟩

/-- `l ↦ −` -/
def ptAny (l : Tm sigD16 .pure Γ (.base .loc)) : BodyInD16 𝔸 Γ :=
  ⟨fun γ => .ptAny ((modelD16 𝔸).val l γ), fun π γ => by
    rw [(modelD16 𝔸).val_smul]
    rfl⟩

/-- `φ ∗ ψ` -/
def star (b b' : BodyInD16 𝔸 Γ) : BodyInD16 𝔸 Γ :=
  ⟨fun γ => .star (b.at γ) (b'.at γ), fun π γ => by
    rw [b.at_smul, b'.at_smul]
    rfl⟩

/-- `lock_q(ℓ, (R, n))` -/
def lock (R : BodyInD16 𝔸 Γ) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (ℓ : Tm sigD16 .pure Γ (.base .lck))
    (n : ℕ) : BodyInD16 𝔸 Γ :=
  ⟨fun γ => .lock q hq hq' ((modelD16 𝔸).val ℓ γ) (R.at γ) n, fun π γ => by
    rw [(modelD16 𝔸).val_smul, R.at_smul]
    rfl⟩

/-- `handle(a, (Q, n))` -/
def hdl (Q : BodyInD16 𝔸 Γ) (a : Tm sigD16 .pure Γ (.base .tid)) (n : ℕ) : BodyInD16 𝔸 Γ :=
  ⟨fun γ => .hdl ((modelD16 𝔸).val a γ) (Q.at γ) n, fun π γ => by
    rw [(modelD16 𝔸).val_smul, Q.at_smul]
    rfl⟩

/-- Weakening by one variable. -/
def wk {A : sigD16.Ty} (b : BodyInD16 𝔸 Γ) : BodyInD16 𝔸 (A :: Γ) :=
  ⟨fun γ => b.at γ.1, fun π γ => b.at_smul π γ.1⟩

/-- The formula with the level `n`. -/
def fml (b : BodyInD16 𝔸 Γ) (n : ℕ) : FmlInD16 (thrD16 𝔸) Γ where
  «at» γ := ⟨b.at γ, n⟩
  at_smul π γ := by
    rw [b.at_smul]
    rfl
  lv := n
  lvl_at _ := rfl

end BodyInD16

end

end Std

end SSA
