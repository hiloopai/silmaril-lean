module

public import Silmaril.SSA.BaseInsertion.Signature.VectorRules.Defs
public import Silmaril.SSA.Conservativity.Sequential

/-! # Two real ways to return a private pointer

An S2 test for Neel Krishnaswami’s *ssa-v2*, base §§1.1, 4.10 and
6.1. See `NOTICES/KrishnaswamiSSA`. Only the second program uses
the extra action of `BaseInsertion.Signature`.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Weakening
open Ref Conservativity.Sequential

variable {Γ : Ctx sig}

/-- Read a temporary cell, free it and return the value. -/
def loadFree (x : Var Γ loc) : LTm sig Γ (.arr value) .reg :=
  .op (.builtin .read) (.var x) (.op (.builtin .free) (.var (.s x)) (.app .stoup (.var (.s .z))))

/-- Allocate, free and return a pointer to the now dangling private address. -/
def direct : LTm sig Γ (.arr value) .reg :=
  .op (.builtin .alloc) (.pop (S := sig) (Std.SPOp.num 0) .unit)
    (.op (.builtin .free) (.var .z) (.app .stoup (ptr (.s .z))))

/-- Copy the pointer through another cell before returning it. The
additional allocator has the same machine step but a weaker specification. -/
def indirect : LTm sig Γ (.arr value) .reg :=
  .op (.builtin .alloc) (.pop (S := sig) (Std.SPOp.num 0) .unit)
    (.op (.builtin .free) (.var .z) (.op .reserve (ptr (.s .z)) (loadFree .z)))

/-- Choose the indirect or direct producer by the standard scheduler. -/
def scheduled : LTm sig Γ (.arr value) .reg :=
  .op (.builtin .ch) .unit (.case (.var .z) indirect direct)

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The order and all three effect predicates are substitution-invariant. -/
def effectSubst : BaseStructure.EffectSubst (effects N) where
  map _ a := a
  map_id _ := rfl
  map_comp _ _ _ := rfl
  of_wk _ := rfl
  wk _ _ := rfl
  fx _ _ := rfl
  le_subst _ := fun h => h
  act _ _ _ := rfl
  seq _ _ _ := rfl
  join _ _ _ := rfl
  one _ := rfl
  inhale _ := rfl
  exhale _ := rfl
  observe _ := rfl
  new _ := rfl
  par _ := rfl

/-- The two producers are compared on an empty owned heap and must leave it empty. -/
def equation : Judg (model N) (effects N) :=
  .eqReg (Γ := []) (.arr value .emp .one) (embed (model N) indirect) (embed (model N) direct) .emp

/-- Abstract each producer over an unused unit argument. -/
def labelEquation (φ : Fx) : Judg (model N) (effects N) :=
  .eqLab (Γ := []) (.arr value .emp .one) (.lam (embed (model N) indirect))
    (.lam (embed (model N) direct)) (.arr .unit .emp φ)

/-- Determinism of the scheduled region is derived by equality. -/
def regionTyping (m : Mode) (ε : Fx) : Judg (model N) (effects N) :=
  .reg (Γ := []) m (.arr value .emp .one) (embed (model N) scheduled) .emp ε

/-- Entry typing of the constant unit label for the scheduled region. -/
def labelTyping (m : Mode) (ε : Fx) : Judg (model N) (effects N) :=
  .lab (Γ := []) m (.arr value .emp .one) (.lam (embed (model N) scheduled)) (.arr .unit .emp ε)

/-- Fixing the witness specifies one pointer and the empty heap. -/
def chosen : Assn (model N) (value :: loc :: Γ) :=
  (Assn.eqTop (ptr .z)).and .emp

/-- Hide the witness, requiring it fresh for the entire original context. -/
def privateReturn : Assn (model N) (value :: Γ) :=
  Assn.ex (((chosen N).ren Ren.swap).and Assn.fresh₂)

/-- Sharpen only the additional instruction to its actual implementation
contract. No equation is added and the machine is unchanged. -/
def exactSpecs : Specs (model N) :=
  { specs N with sp := fun f =>
      let c := (Std.specs N).sp f.impl
      ⟨c.G, c.pre, c.post, c.pre_smul, c.post_smul⟩ }

end SSA.BaseInsertion.Signature.Weakening
