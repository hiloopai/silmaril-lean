module

public import Silmaril.SSA.LoopConversion.Reset.Defs

/-!
# Writing the loop parameter to an owned cell

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ghost.md`, lines 311–331
at `40205948d21147ae5b2b42aff969102051e0c930`. See `NOTICES/KrishnaswamiSSA`.
The address and the value can depend on the environment and the entry.
-/

@[expose] public section
namespace SSA.Designated.SC.Std.Flush
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {U : sigD16.Ty}
  (l : Tm sigD16 .pure (U :: ξ.ctx) (.base .loc)) (v : Tm sigD16 .pure (U :: ξ.ctx) (.base .val))

/-- Write the indicated value and pass the entire loop parameter on. -/
def flush : CTm (thr A) Γ ξ (.arr U) (.lab (.arr U)) :=
  .lam (.op SEOpD16.write (.pair l v) (.app .stoup (.var (.s .z))))

/-- Auxiliary parameter containing the old value alongside the original entry. -/
abbrev entry (U : sigD16.Ty) : sigD16.LTy := .arr (.prod U (.base .val))

/-- Save the old value and establish the new invariant. -/
def save : CTm (thr A) Γ ξ (entry U) (.lab (.arr U)) :=
  .lam (.op SEOpD16.read l (.op SEOpD16.write (.pair l.wk v.wk)
    (.app .stoup (.pair (.var (.s (.s .z))) (.var (.s .z))))))

/-- Recover the entry part by writing back the saved value. -/
def restore : CTm (thr A) Γ ξ (.arr U) (.lab (entry U)) :=
  .lam (.letpair (.var .z) (.op SEOpD16.write (.pair (l.ren Ren.wk.lift).wk (.var .z))
    (.app .stoup (.var (.s (.s .z))))))

/-- The proof erases the auxiliary parameter before the converted body. -/
def drop : CTm (thr A) Γ ξ (.arr U) (.lab (entry U)) :=
  .lam (.letpair (.var .z) (.app .stoup (.var (.s .z))))

abbrev address (γ : (model A).env Γ) (x : (model A).ty U) : A :=
  (model A).val (l.lg (c := ξ.c)) (γ, x)

abbrev value (γ : (model A).env Γ) (x : (model A).ty U) : Val A :=
  (model A).val (v.lg (c := ξ.c)) (γ, x)

variable (M N : LTyR (thr A).parts Γ (.arr U))

/-- Check only the input part and its point update. Tokens and obligations stay in place. -/
def Updates : Prop :=
  ∀ γ x q, q ∈ M.at γ x → address l γ x ∈ q.1.1.dom ∧
    ((q.1.1.set (address l γ x) (value v γ x), q.1.2), q.2) ∈ N.at γ x

/-- Where the old contents are needed as names after the store, they must
still be available in the environment, parameter, heap or tokens. -/
def Retains : Prop :=
  ∀ γ x q, q ∈ M.at γ x → ∀ a, q.1.1.val (address l γ x) = some a →
    supp (𝔸 := A) a ⊆ supp γ ∪ supp x ∪ supp (𝔸 := A) (q.1.1.set (address l γ x) (value v γ x), q.1.2)

/-- An auxiliary input reconstructs an admitted old part and has the new cell contents. -/
def snapshot : LTyR (thr A).parts Γ (entry U) :=
  .arr _ ⟨fun γ => {q | q.1.1.val (address l γ.1 γ.2.1) = some (value v γ.1 γ.2.1) ∧
    ((q.1.1.set (address l γ.1 γ.2.1) γ.2.2, q.1.2), q.2) ∈ M.at γ.1 γ.2.1}, fun π γ q ⟨h, e⟩ => by
      have hl := (model A).toInterpretation.val_smul π (l.lg (c := ξ.c)) (γ.1, γ.2.1)
      have hv := (model A).toInterpretation.val_smul π (v.lg (c := ξ.c)) (γ.1, γ.2.1)
      change address l (π • γ.1) (π • γ.2.1) = π (address l γ.1 γ.2.1) at hl
      change value v (π • γ.1) (π • γ.2.1) = π • value v γ.1 γ.2.1 at hv
      change (π • q.1.1).val (address l (π • γ.1) (π • γ.2.1)) = some (value v (π • γ.1) (π • γ.2.1)) ∧
        ((((π • q.1.1).set (address l (π • γ.1) (π • γ.2.1)) (π • γ.2.2)), π • q.1.2), π • q.2) ∈ _
      rw [hl, hv, ← Heap.smul_set]
      exact ⟨by simp [h], Ref.LTyR.at_smul_mem π M _ _ _ e⟩⟩ Fx.none

end
end SSA.Designated.SC.Std.Flush
