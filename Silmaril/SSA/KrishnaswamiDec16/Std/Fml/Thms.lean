module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.Fml

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16}

/-- `x ↦ −` is `∃v. x ↦ v`. -/
theorem ptAny_eq_exD16 (x : Var Γ (.base .loc)) :
    ptAnyD16 (𝔸 := 𝔸) (.var x) = (ptD16 (.var (.s x)) (.var .z)).ex :=
  proof_ptAny_eq_exD16 x

theorem isNum_wkD16 {A : sigD16.Ty} (x : Var Γ (.base .val)) (n : ℕ) :
    (isNumD16 (𝔸 := 𝔸) (.var x) n).wk (A := A) = isNumD16 (.var (.s x)) n :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show h ∈ (isNumD16 (.var x) n).sat γ.1 ↔ _
    rw [mem_isNumD16, mem_isNumD16, val_var_sD16]

/-! ## The assertions of the specifications -/

/-- The precondition of `alloc` is `emp`. -/
theorem alloc_preAtD16 (v : Tm sigD16 .pure Γ (.base .val))
    (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.alloc).preAt v e = AssnD16.emp := rfl

/-- The postcondition of `alloc(n)` is `x ↦ n`. -/
theorem alloc_postAt_numD16 (n : ℕ) (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.alloc).postAt (numTD16 n) e = ptD16 (.var .z) (numTD16 n) :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show h = Heap.single γ.2 ((modelD16 𝔸).val (numTD16 n) γ.1) ↔ _
    rw [mem_ptD16, val_var_zD16, val_numTD16, val_numTD16]

/-- The precondition of `write(l, v)` is `l ↦ −`. -/
theorem write_preAtD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val))
    (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.write).preAt (.pair l v) e = ptAnyD16 l :=
  proof_write_preAtD16 l v e

/-- The postcondition of `write(l, v)` is `l ↦ v`. -/
theorem write_postAtD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val))
    (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.write).postAt (.pair l v) e = (ptD16 l v).wk :=
  proof_write_postAtD16 l v e

/-- The precondition of `free(l)` is `l ↦ −`. -/
theorem free_preAtD16 (l : Tm sigD16 .pure Γ (.base .loc))
    (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.free).preAt l e = ptAnyD16 l := rfl

/-- The postcondition of `free(l)` is `emp`. -/
theorem free_postAtD16 (l : Tm sigD16 .pure Γ (.base .loc))
    (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.free).postAt l e = AssnD16.emp := rfl

/-- The postcondition of `read(l)` at the numeral `n`: `x = n ∧ emp`, and `l ↦ n`. -/
theorem read_postAt_numD16 (l : Tm sigD16 .pure Γ (.base .loc)) (n : ℕ) :
    ((specsD16 𝔸).sp SEOpD16.read).postAt l (numTD16 n) =
      (isNumD16 (.var .z) n).star (ptD16 l (numTD16 n)).wk :=
  proof_read_postAt_numD16 l n

namespace BodyInD16

@[simp] theorem fml_lv (b : BodyInD16 𝔸 Γ) (n : ℕ) : (b.fml n).lv = n :=
  proof_fml_lv b n

/-- The formula of a weakened body is the weakened formula. -/
theorem fml_wk {A : sigD16.Ty} (b : BodyInD16 𝔸 Γ) (n : ℕ) :
    (b.wk (A := A)).fml n = (b.fml n).wk := rfl

end BodyInD16

/-- The meaning of `emp` is `emp`. -/
theorem fml_emp_assnD16 (n : ℕ) : ((BodyInD16.emp (𝔸 := 𝔸) (Γ := Γ)).fml n).assn = AssnD16.emp :=
  proof_fml_emp_assnD16 n

/-- The meaning of `l ↦ v` is the lift of the assertion `l ↦ v` about the state. -/
theorem fml_pt_assnD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) (n : ℕ) :
    ((BodyInD16.pt (𝔸 := 𝔸) l v).fml n).assn = liftAD16 (thrD16 𝔸) (ptD16 l v) :=
  proof_fml_pt_assnD16 l v n

/-- The meaning of `l ↦ −` is the lift of the assertion `l ↦ −` about the state. -/
theorem fml_ptAny_assnD16 (l : Tm sigD16 .pure Γ (.base .loc)) (n : ℕ) :
    ((BodyInD16.ptAny (𝔸 := 𝔸) l).fml n).assn = liftAD16 (thrD16 𝔸) (ptAnyD16 l) :=
  proof_fml_ptAny_assnD16 l n

/-- The meaning of `lock_q(ℓ, (R, n))` is the assertion `lock_q(ℓ, R)` of the calculus: every
formula of the model is precise. -/
theorem fml_lock_assnD16 (R : BodyInD16 𝔸 Γ) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1)
    (ℓ : Tm sigD16 .pure Γ (.base .lck)) (n m : ℕ) :
    ((R.lock q hq hq' ℓ n).fml m).assn = lockAD16 q hq hq' ℓ (R.fml n) :=
  AssnD16.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, thr_preciseD16 _⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

/-- The meaning of `handle(a, (Q, n))` is the assertion `handle(a, Q)` of the calculus. -/
theorem fml_hdl_assnD16 (Q : BodyInD16 𝔸 Γ) (a : Tm sigD16 .pure Γ (.base .tid)) (n m : ℕ) :
    ((Q.hdl a n).fml m).assn = handleD16 a (Q.fml n) :=
  AssnD16.ext fun _ => rfl

/-- The meaning of `φ ∗ ψ` is the `∗` of the meanings. -/
theorem fml_star_assnD16 (b b' : BodyInD16 𝔸 Γ) (n m m' : ℕ) :
    ((b.star b').fml n).assn = (b.fml m).assn.star (b'.fml m').assn :=
  AssnD16.ext fun γ => liftP_star (b.at γ).sem (b'.at γ).sem

end

end Std

end SSA
