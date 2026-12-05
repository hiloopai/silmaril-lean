module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs

/-! # Reparameterizing every row along a retraction

Each row `k` of a closed flat graph gets a new parameter type `R₂ k`, with
operation-free terms
- `enc k` (reading an `R k` value at the newest slot, producing `R₂ k`);
- `dec k` (reading an `R₂ k` value, producing `R k`).

**Reparameterized code** (`Flat.reparam enc`). Every jump `br k a` into a row
becomes `let x := a; br k (enc k x)`: the operand is evaluated once, then
encoded. Exits are unchanged, with the same ordinal and payload.

**The reparameterized graph** (`FiniteCFG.reparam enc dec`).
- The entry is reparameterized.
- Row `k` decodes its new parameter and runs its reparameterized block:
  `let x := dec k p; block k`.

`Witness.reparam` types the result from the original witness and typings of
`enc` and `dec`. The graph is derivably equivalent to the original when
`dec k ∘ enc k` is derivably the identity (`Reparam/Thms`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {n exits : Nat}

/-- Read a one-variable term at the newest slot of a deeper context. -/
def atTop {m : Nat} (t : LetCase.LocallyNameless.Tm Empty Φ 1) : LetCase.LocallyNameless.Tm Empty Φ (m + 1) :=
  t.bsubst fun _ => .bv 0

/-- **Reparameterized code**: each jump into a row encodes its operand. -/
def Flat.reparam (enc : Fin n → LetCase.LocallyNameless.Tm Empty Φ 1) :
    {m : Nat} → Flat Φ (n + exits) m → Flat Φ (n + exits) m
  | _, .br i a => if h : i.val < n then .let₁ a (.br i (atTop (enc ⟨i.val, h⟩))) else .br i a
  | _, .let₁ a b => .let₁ a (reparam enc b)
  | _, .let₂ a b => .let₂ a (reparam enc b)
  | _, .case e l r => .case e (reparam enc l) (reparam enc r)

/-- **The reparameterized graph**: row `k` decodes, then runs its block. -/
def FiniteCFG.reparam (g : FiniteCFG Φ n exits 0) (enc dec : Fin n → LetCase.LocallyNameless.Tm Empty Φ 1) :
    FiniteCFG Φ n exits 0 :=
  ⟨g.entry.reparam enc, fun k => .let₁ (dec k) (((g.block k).reparam enc).bsubst fun _ => .bv 0)⟩

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LetCase.LocallyNameless (Derivation DerivSubst)

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

omit [HasTy Φ (Ty α)] in
theorem append_lt {R : Fin n → Ty α} {D : Fin exits → Ty α} (i : Fin (n + exits)) (h : i.val < n) :
    append R D i = R ⟨i.val, h⟩ := by
  have e : i = Fin.castAdd exits ⟨i.val, h⟩ := Fin.ext rfl
  exact (congrArg (append R D) e).trans (SSA.FiniteSum.append_left R D ⟨i.val, h⟩)

omit [HasTy Φ (Ty α)] in
theorem append_ge {R R₂ : Fin n → Ty α} {D : Fin exits → Ty α} (i : Fin (n + exits)) (h : ¬ i.val < n) :
    append R D i = append R₂ D i := by
  have e : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
  rw [e, SSA.FiniteSum.append_right, SSA.FiniteSum.append_right]

/-- The newest slot, typed. -/
def topDS {m : Nat} (A : Ty α) (γ : BoundCtx (Ty α) m) :
    DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (γ.snoc A)
      (fun _ => (.bv 0 : LTm (m + 1))) :=
  fun i => match i with
    | ⟨0, _⟩ => Derivation.bv (ι := 0)

omit [HasTy Φ (Ty α)] in
theorem reparam_br_lt (enc : Fin n → LTm 1) {m : Nat} (i : Fin (n + exits)) (a : LTm m) (h : i.val < n) :
    Flat.reparam enc (.br i a) = .let₁ a (.br i (atTop (enc ⟨i.val, h⟩))) := by
  simp [Flat.reparam, h]

omit [HasTy Φ (Ty α)] in
theorem reparam_br_ge (enc : Fin n → LTm 1) {m : Nat} (i : Fin (n + exits)) (a : LTm m) (h : ¬ i.val < n) :
    Flat.reparam enc (.br i a) = .br i a := by
  simp [Flat.reparam, h]

/-- **Typing survives reparameterization.** -/
def Body.reparam {R R₂ : Fin n → Ty α} {D : Fin exits → Ty α} (enc : Fin n → LTm 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k)) :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (n + exits) m} →
      Body Φ (append R D) γ f → Body Φ (append R₂ D) γ (f.reparam enc)
  | _, γ, _, .br i a =>
      if h : i.val < n then
        (congrArg (Body Φ (append R₂ D) γ) (reparam_br_lt enc i a.1 h)).mpr
          (.let₁ ⟨a.1, castLD (append_lt i h) a.2⟩
            (.br i ⟨_, castLD (append_lt i h).symm ((encD ⟨i.val, h⟩).bsubst (topDS (R ⟨i.val, h⟩) γ))⟩))
      else
        (congrArg (Body Φ (append R₂ D) γ) (reparam_br_ge enc i a.1 h)).mpr
          (.br i ⟨a.1, castLD (append_ge i h) a.2⟩)
  | _, _, _, .let₁ a tail => .let₁ a (Body.reparam enc encD tail)
  | _, _, _, .let₂ a tail => .let₂ a (Body.reparam enc encD tail)
  | _, _, _, .case e left right => .case e (Body.reparam enc encD left) (Body.reparam enc encD right)

/-- **The reparameterized graph's typing witness.** -/
def Witness.reparam {g : FiniteCFG Φ n exits 0} {R R₂ : Fin n → Ty α} {D : Fin exits → Ty α}
    (w : Witness g BoundCtx.nil R D) (enc dec : Fin n → LTm 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k)) :
    Witness (g.reparam enc dec) BoundCtx.nil R₂ D where
  entry := w.entry.reparam enc encD
  block k := .let₁ ⟨dec k, decD k⟩
    (Body.bsubst (topDS (R k) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k))) ((w.block k).reparam enc encD))

/-! ### The one-register packet

A versioned row whose argument is `unit` and whose packet carries one
register has parameter type `unit × (T × unit)`. It retracts onto `T`. -/

/-- Read the register from the packet: `let (u, q) := p; let (t, w) := q; t`. -/
def packEnc : LTm 1 := .let₂ (.bv 0) (.let₂ (.bv 0) (.bv 1))

/-- Rebuild the packet: `((), (t, ()))`. -/
def packDec : LTm 1 := .pair .unit (.pair (.bv 0) .unit)

/-- The packet type `unit × (T × unit)`. -/
abbrev packTy (T : Ty α) : Ty α := .product .unit (.product T .unit)

def packEncD (T : Ty α) : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packTy T)) packEnc T :=
  .let₂ .bv (.let₂ .bv .bv)

def packDecD (T : Ty α) : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) packDec (packTy T) :=
  .pair .unit (.pair .bv .unit)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
