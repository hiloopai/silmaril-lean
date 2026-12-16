module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Inst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCASUse.RA.Atomic.Inst.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.CASUse

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem IFml.perm_eq_self {π : FinPerm 𝔸} :
    ∀ {F : IFml 𝔸}, (∀ a ∈ F.names, π a = a) → IFml.perm π F = F :=
  @IFml.proof_perm_eq_self 𝔸 _ π

omit [Infinite 𝔸] in
instance : Nominal 𝔸 (IFml 𝔸) where
  smul := IFml.perm
  one_smul := by exact IFml.proof_perm_one
  mul_smul := by exact IFml.proof_perm_mul
  exists_supports F := ⟨F.names, fun _ hπ =>
    IFml.perm_eq_self fun a ha => hπ a (Finset.mem_coe.2 ha)⟩

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_bit (π : FinPerm 𝔸) (c : 𝔸) : π • IFml.bit c = IFml.bit (π c) := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_pts (π : FinPerm 𝔸) (c : 𝔸) (v : Val 𝔸) :
    π • IFml.pts c v = IFml.pts (π c) (π • v) := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_emp (π : FinPerm 𝔸) : π • (IFml.emp : IFml 𝔸) = IFml.emp := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_bot (π : FinPerm 𝔸) : π • (IFml.bot : IFml 𝔸) = IFml.bot := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_tok (π : FinPerm 𝔸) (q : ℚ) (k : 𝔸) (Q : IFam 𝔸) :
    π • IFml.tok q k Q = IFml.tok q (π k) (π • Q) := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_star (π : FinPerm 𝔸) (A B : IFml 𝔸) :
    π • IFml.star A B = IFml.star (π • A) (π • B) := rfl

/-- `Q(v)`.  `lock(c)(0) = bit(c)`, `lock(c)(1) = emp`, and `⊥` at the other values.
`counter(n) = emp` at a number, and `⊥` at a name.  `msg(x)(1) = x ↦ 37`, and `emp` at the other
values. -/
def iapp : IFam 𝔸 → Val 𝔸 → IFml 𝔸
  | .lock c, v => if v = Val.num 0 then .bit c else if v = Val.num 1 then .emp else .bot
  | .counter, .num _ => .emp
  | .counter, .name _ => .bot
  | .msg x, v => if v = Val.num 1 then .pts x (Val.num 37) else .emp

omit [Infinite 𝔸] in
theorem iapp_zero (c : 𝔸) : iapp (.lock c) (Val.num 0) = .bit c := by simp [iapp]

omit [Infinite 𝔸] in
theorem iapp_one (c : 𝔸) : iapp (.lock c) (Val.num 1) = .emp := by simp [iapp]

omit [Infinite 𝔸] in
theorem iapp_other (c : 𝔸) {x : Val 𝔸} (h0 : x ≠ Val.num 0) (h1 : x ≠ Val.num 1) :
    iapp (.lock c) x = .bot := by simp [iapp, h0, h1]

omit [Infinite 𝔸] in
theorem iapp_counter (n : ℕ) : iapp (IFam.counter : IFam 𝔸) (Val.num n) = .emp := rfl

omit [Infinite 𝔸] in
theorem iapp_msg_one (x : 𝔸) : iapp (.msg x) (Val.num 1) = .pts x (Val.num 37) := by simp [iapp]

omit [Infinite 𝔸] in
theorem iapp_msg_other (x : 𝔸) {v : Val 𝔸} (h : v ≠ Val.num 1) : iapp (.msg x) v = .emp := by
  simp [iapp, h]

/-- The meaning of the formulas of the instance. -/
def isem : RSem 𝔸 (CMem 𝔸 (IFam 𝔸)) (IFml 𝔸)
  | .bit c => bitAt (IFam 𝔸) (IFml 𝔸) c
  | .pts c v => ptsTo (IFam 𝔸) (IFml 𝔸) c v
  | .emp => fun _ => {emp}
  | .bot => fun _ => ∅
  | .tok q k Q => atTok (IFml 𝔸) q k Q
  | .star A B => vstar (isem A) (isem B)

/-! ## The hypotheses of the lock and of `flip_at` -/

/-- `lock c` is the family of a lock that protects the bit at `c`. -/
theorem lockFam (c : 𝔸) :
    LockFam (isem (𝔸 := 𝔸)) iapp (IFam.lock c) (bitAt (IFam 𝔸) (IFml 𝔸) c) where
  free V := by rw [iapp_zero]; rfl
  held V := by rw [iapp_one]; rfl
  other x h0 h1 V := by rw [iapp_other c h0 h1]; rfl

/-! ## Closed programs -/

section Closed

variable {X : Type} [Nominal 𝔸 X]

instance : Nonempty (IFml 𝔸) := ⟨IFml.emp⟩

/-- The whole, for a closed program from the memory `m`: the memory, no cell and no token.  It is
the part of the environment; the part of the program is empty. -/
def wholeOf (m : Mem 𝔸) : APart 𝔸 (IFam 𝔸) (IFml 𝔸) := ((m, FMap.empty), emp)

end Closed

end Atomic.CASUse

end RAV

end SSA
