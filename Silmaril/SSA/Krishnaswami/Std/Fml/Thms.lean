module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.Fml

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- `x ↦ −` is `∃v. x ↦ v`. -/
theorem ptAny_eq_ex (x : Var Γ (.base .loc)) :
    ptAny (𝔸 := 𝔸) (.var x) = (pt (.var (.s x)) (.var .z)).ex :=
  proof_ptAny_eq_ex x

theorem isNum_wk {A : sig.Ty} (x : Var Γ (.base .val)) (n : ℕ) :
    (isNum (𝔸 := 𝔸) (.var x) n).wk (A := A) = isNum (.var (.s x)) n :=
  Assn.ext fun γ => Set.ext fun h => by
    show h ∈ (isNum (.var x) n).sat γ.1 ↔ _
    rw [mem_isNum, mem_isNum, val_var_s]

/-! ## The assertions of the specifications -/

/-- The precondition of `alloc` is `emp`. -/
theorem alloc_preAt (v : Tm sig .pure Γ (.base .val))
    (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.alloc).preAt v e = Assn.emp := rfl

/-- The postcondition of `alloc(n)` is `x ↦ n`. -/
theorem alloc_postAt_num (n : ℕ) (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.alloc).postAt (numT n) e = pt (.var .z) (numT n) :=
  Assn.ext fun γ => Set.ext fun h => by
    show h = Heap.single γ.2 ((model 𝔸).val (numT n) γ.1) ↔ _
    rw [mem_pt, val_var_z, val_numT, val_numT]

/-- The precondition of `write(l, v)` is `l ↦ −`. -/
theorem write_preAt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.write).preAt (.pair l v) e = ptAny l :=
  proof_write_preAt l v e

/-- The postcondition of `write(l, v)` is `l ↦ v`. -/
theorem write_postAt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.write).postAt (.pair l v) e = (pt l v).wk :=
  proof_write_postAt l v e

/-- The precondition of `free(l)` is `l ↦ −`. -/
theorem free_preAt (l : Tm sig .pure Γ (.base .loc))
    (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.free).preAt l e = ptAny l := rfl

/-- The postcondition of `free(l)` is `emp`. -/
theorem free_postAt (l : Tm sig .pure Γ (.base .loc))
    (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.free).postAt l e = Assn.emp := rfl

/-- The postcondition of `read(l)` at the numeral `n`: `x = n ∧ emp`, and `l ↦ n`. -/
theorem read_postAt_num (l : Tm sig .pure Γ (.base .loc)) (n : ℕ) :
    ((specs 𝔸).sp SEOp.read).postAt l (numT n) =
      (isNum (.var .z) n).star (pt l (numT n)).wk :=
  proof_read_postAt_num l n

namespace BodyIn

@[simp] theorem fml_lv (b : BodyIn 𝔸 Γ) (n : ℕ) : (b.fml n).lv = n :=
  proof_fml_lv b n

/-- The formula of a weakened body is the weakened formula. -/
theorem fml_wk {A : sig.Ty} (b : BodyIn 𝔸 Γ) (n : ℕ) :
    (b.wk (A := A)).fml n = (b.fml n).wk := rfl

end BodyIn

/-- The meaning of `emp` is `emp`. -/
theorem fml_emp_assn (n : ℕ) : ((BodyIn.emp (𝔸 := 𝔸) (Γ := Γ)).fml n).assn = Assn.emp :=
  proof_fml_emp_assn n

/-- The meaning of `l ↦ v` is the lift of the assertion `l ↦ v` about the state. -/
theorem fml_pt_assn (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) (n : ℕ) :
    ((BodyIn.pt (𝔸 := 𝔸) l v).fml n).assn = liftA (thr 𝔸) (pt l v) :=
  proof_fml_pt_assn l v n

/-- The meaning of `l ↦ −` is the lift of the assertion `l ↦ −` about the state. -/
theorem fml_ptAny_assn (l : Tm sig .pure Γ (.base .loc)) (n : ℕ) :
    ((BodyIn.ptAny (𝔸 := 𝔸) l).fml n).assn = liftA (thr 𝔸) (ptAny l) :=
  proof_fml_ptAny_assn l n

/-- The meaning of `lock_q(ℓ, (R, n))` is the assertion `lock_q(ℓ, R)` of the calculus. -/
theorem fml_lock_assn (R : BodyIn 𝔸 Γ) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1)
    (ℓ : Tm sig .pure Γ (.base .lck)) (n m : ℕ) :
    ((R.lock q hq hq' ℓ n).fml m).assn = lockA q hq hq' ℓ (R.fml n) :=
  Assn.ext fun _ => rfl

/-- The meaning of `handle(a, (Q, n))` is the assertion `handle(a, Q)` of the calculus. -/
theorem fml_hdl_assn (Q : BodyIn 𝔸 Γ) (a : Tm sig .pure Γ (.base .tid)) (n m : ℕ) :
    ((Q.hdl a n).fml m).assn = handle a (Q.fml n) :=
  Assn.ext fun _ => rfl

/-- The meaning of `φ ∗ ψ` is the `∗` of the meanings. -/
theorem fml_star_assn (b b' : BodyIn 𝔸 Γ) (n m m' : ℕ) :
    ((b.star b').fml n).assn = (b.fml m).assn.star (b'.fml m').assn :=
  Assn.ext fun γ => liftP_star (b.at γ).sem (b'.at γ).sem

end

end Std

end SSA
