module

import Silmaril.SSA.ThreadS7.Thms
import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.SSA.RestrictiveExits.Terminating.Thms
import Silmaril.SSA.RestrictiveExits.Allocating

/-! # Public clients for S7 in Neel Krishnaswami's threaded SSA

These tests use only public headers. See `NOTICES/KrishnaswamiSSA`.
-/

noncomputable section
namespace SSA.ThreadS7.Examples

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

local notation "𝒯" => thr ℕ
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)
local notation "N" => CDerOn (specs ℕ) (eff ℕ) (ax ℕ) CRule.NoRoInv

private abbrev ids : Ctx sig := [.base .tid, .base .tid]
private abbrev v : Tm sig .pure ids (.base .tid) := .var .z
private abbrev w : Tm sig .pure ids (.base .tid) := .var (.s .z)

-- The handle of w arrives only when v has been joined.
example : D (.reg .tot (unitExit 𝒯 ids) (.join v (.detach w (CTm.retUnit 𝒯 ids))) (input v w) Fx.none) ∧
    ∀ μ ε, ¬ D (.reg μ (unitExit 𝒯 ids) (.detach w (.join v (CTm.retUnit 𝒯 ids))) (input v w) ε) :=
  detach_join_back_fails (((), 0), 1) (by
    unfold v w
    erw [Std.val_var_s, Std.val_var_z, Std.val_var_z]
    exact Nat.zero_ne_one)

-- In the other direction a single typing suffices, including for an outer equation.
example {μ : Mode} {l : sig.LTy} {L : LTyR (thr ℕ).parts ids l}
    {r : CTm 𝒯 ids l .reg} {P : CAssn 𝒯 ids} {ε : Fx}
    (d : N (.reg μ L (.detach w (.join v r)) P ε)) :
    N (.reg μ L (.join v (.detach w r)) P ε) ∧ D (.eqReg true L (.detach w (.join v r)) (.join v (.detach w r)) P) :=
  ⟨delay (.join _ _) d, delay_eq (.join _ _) d⟩

private abbrev locs : Ctx sig := [.base .loc]

-- Empty inhale at a location may repeat the name in the context.
example : Function.Surjective (model ℕ).ofName := fun a => ⟨a, rfl⟩

example (μ : Mode) (ε : Fx) :
    ¬ D (.reg μ (.arr (.base SBase.loc) Assn.fresh Fx.one)
      (.inhale (.base .loc) Assn.emp (.app .stoup (.var .z))) (.top : CAssn 𝒯 locs) ε) :=
  (new_inhale_fails (Sg := specs ℕ) (E := eff ℕ) (Ax := ax ℕ) (Γ := locs) ((), 3) 3
    (by change ¬ Disjoint (supp (𝔸 := ℕ) (3 : ℕ)) (supp (𝔸 := ℕ) ((), (3 : ℕ)))
        simp [supp_prod, Nom.supp_name])).2 μ ε

-- Even at the closed, empty input, moving new in front of emp inhale
-- can introduce a repeated location at the exit.
example :
    let t : CTm 𝒯 [.base .loc, .base .loc] (.arr (.prod (.base .loc) (.base .loc))) .reg :=
      .app .stoup (.pair (.var (.s .z)) (.var .z))
    N (.reg .tot (apartExit []) (.inhale (.base .loc) Assn.emp (.new (t.ren Ren.swap))) .emp Fx.none) ∧
    ∀ μ ε, ¬ D (.reg μ (apartExit []) (.new (.inhale (.base .loc) Assn.emp t)) .emp ε) :=
  (new_comm_inhale_back_fails (𝔸 := ℕ) (Γ := []) ()).2

-- The pinned read-only duplication law keeps the global observation
-- check, even on the results of two copies of the same constant jump.
example :
    let A := ConcurrentSyntax.bit sig
    let c : CTm 𝒯 [] (.arr A) .reg := .app .stoup (.inl .unit)
    let r : CTm 𝒯 [A, A] (.arr .unit) .reg := agree 𝒯 (.var .z) (.var (.s .z))
    D (.reg .tot (unitExit 𝒯 []) (.slet (.lam (r.subst₁ (.var .z))) c) .top (Fx.one.both Fx.one)) ∧
    ∀ μ ε, ¬ D (.reg μ (unitExit 𝒯 []) (.slet (.lam (.slet (.lam r) c.wk)) c) .top ε) :=
  (duplicate_expand_fails (specs ℕ) (eff ℕ) (ax ℕ)).2

-- A closed fresh cell meets the schema but fails total expansion.
example :
    let Q := (pt (𝔸 := ℕ) (.var .z) (numT (Γ := []) 7).wk).wk (A := .unit)
    let s := CTm.new (.inhale .unit Q (.exhale .unit Q.wk (CTm.retUnit 𝒯 []).wk.wk.wk))
    D (.reg .part (unitExit 𝒯 []) s .emp Fx.one) ∧ ∀ ε, ¬ D (.reg .tot (unitExit 𝒯 []) s .emp ε) :=
  (fresh_cell (𝔸 := ℕ) (numT (Γ := []) 7) ()).2.2.2

-- An allocation returning immediately is total even on the empty heap.
example :
    let L := unitExit 𝒯 []
    let s := CTm.op SEOp.alloc (numT 4) (CTm.retUnit 𝒯 [.base .loc])
    D (.reg .tot L s .emp (Fx.detNb.both Fx.one)) := by
  intro L s
  rw [← emp_star (Assn.emp : CAssn 𝒯 []), ← liftA_emp (T := thr ℕ)]
  exact .op .tot _ .unit (.conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial))

-- Free is total on a single cell, unlike its expansion by cell havoc.
example (a : Tm sig .pure locs (.base .loc)) :
    D (.reg .tot (unitExit 𝒯 locs) (.op SEOp.free a (CTm.retUnit 𝒯 locs).wk)
      ((liftA 𝒯 (ptAny a)).star .emp) (Fx.detNb.both Fx.one)) :=
  .op .tot _ .unit (.conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial))

-- Measured feedback still has the same total entry refinement after unfolding.
example {Γ : Ctx sig} {l k m : sig.LTy} {L : LTyR (thr ℕ).parts Γ l}
    {s : CTm 𝒯 Γ l (.lab m)} {t : CTm 𝒯 Γ (.prod m k) (.lab k)}
    {M : LTyR (thr ℕ).parts Γ k} (d : N (.lab .tot L (.fix s t) M)) :
    D (.lab .tot L (t.ssubst (.pair s (.fix s t))) M) :=
  fix_beta (CLaw.substClosed ax_substClosed) d

-- In the embedded language both modes use existing, unrestricted results.
example {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr ℕ).parts Γ l} {r s : Reg sig Γ l}
    {P : CAssn 𝒯 Γ} {ε : Fx} (a : ConcurrentSyntax.BasicEq r s)
    (d : D (.reg .part L (r.emb 𝒯) P ε)) : D (.reg .part L (s.emb 𝒯) P ε) :=
  (Silmaril.SSA.RestrictiveExits.Allocating.rewrite_heap (b := false) a d).2

example {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr ℕ).parts Γ l} {r s : Reg sig Γ l}
    {P : CAssn 𝒯 Γ} {ε : Fx} (a : LEqv r s)
    (d : D (.reg .tot L (r.emb 𝒯) P ε)) : D (.reg .tot L (s.emb 𝒯) P ε) :=
  Silmaril.SSA.RestrictiveExits.Terminating.same_reg a d

end SSA.ThreadS7.Examples
