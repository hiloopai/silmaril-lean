module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs

/-! # Inlined rows that read captures

A block of an open flat graph with `c` captures runs at depth `c + 1`: the
captures are the oldest variables, and the block parameter is the newest
(`bv 0`).

**Capture-aware inlining** (`Flat.inlineC K θ s`). Every jump to label `0`
in the segment `s` binds its argument and continues with `K`. `K` reads:
- its parameter, as the new newest variable;
- each capture `j`, as `θ j`.

`θ` is weakened under every binder of `s` (`Tm.lift`), so a tail reads the
captures directly at whatever depth it is inlined. Labels `1 + j` of `s`
become exit `j`. At a row's top level the captures are `capσ`, the variables
just below the block parameter.

**Open row certificates** (`ORowChain Φ β R D A`). These have the shape of
`RowChain`, with every segment typed in `β.snoc A`, the captures followed by
the segment's input. `code` inlines the segments with `inlineC`.

**Specialization** (`ORowChain.spec σ s`). Each segment's typing is
substituted along `s.up A`, which keeps the newest parameter, giving a
closed `RowChain`. For a closed valuation this is the certificate of the
specialized block (`OpenRow.Thms`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u}

/-- **Capture-aware inlining** at a jump to label `0`. -/
def Flat.inlineC {blocks exits c : Nat} (K : Flat Φ (blocks + exits) (c + 1)) :
    {m : Nat} → (Fin c → LetCase.LocallyNameless.Tm Empty Φ m) → Flat Φ (1 + exits) m →
      Flat Φ (blocks + exits) m
  | _, θ, .br i a =>
      if h : i.val = 0 then .let₁ a (K.bsubst (LetCase.LocallyNameless.Tm.upSub θ))
      else .br ⟨blocks + (i.val - 1), by omega⟩ a
  | _, θ, .let₁ a b => .let₁ a (inlineC K (fun j => (θ j).lift) b)
  | _, θ, .let₂ a b => .let₂ a (inlineC K (fun j => (θ j).lift.lift) b)
  | _, θ, .case e l r => .case e (inlineC K (fun j => (θ j).lift) l) (inlineC K (fun j => (θ j).lift) r)

/-- The captures read at a row's top level, below the block parameter. -/
def capσ (c : Nat) : Fin c → LetCase.LocallyNameless.Tm Empty Φ (c + 1) := fun j => (LetCase.LocallyNameless.Tm.bv j).lift

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LetCase.LocallyNameless (DerivSubst Derivation)

variable {α Φ : Type} [HasTy Φ (Ty α)] {exits c : Nat}

/-- Weaken a typed capture substitution under one binder. -/
def liftDS {m : Nat} {β : BoundCtx (Ty α) c} {γ : BoundCtx (Ty α) m}
    {θ : Fin c → LetCase.LocallyNameless.Tm Empty Φ m} (s : DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β γ θ)
    (A : Ty α) : DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β (γ.snoc A) (fun j => (θ j).lift) :=
  fun j => (s j).lift

/-- The top-level captures, typed. -/
def capDS (β : BoundCtx (Ty α) c) (A : Ty α) :
    DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β (β.snoc A) (capσ (Φ := Φ) c) :=
  fun j => Derivation.lift (B := A) (Derivation.bv (β := β) (ι := j))

/-- **Typing survives capture-aware inlining.** -/
def Body.inlineC {blocks : Nat} {M : Ty α} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}
    {β : BoundCtx (Ty α) c} {K : Flat Φ (blocks + exits) (c + 1)} (bK : Body Φ (append R D) (β.snoc M) K) :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {θ : Fin c → LetCase.LocallyNameless.Tm Empty Φ m} →
      DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β γ θ → {f : Flat Φ (1 + exits) m} →
      Body Φ (append ![M] D) γ f → Body Φ (append R D) γ (Flat.inlineC K θ f)
  | _, γ, θ, s, _, .br i a =>
      if h : i.val = 0 then
        (congrArg (Body Φ (append R D) γ) (by simp only [Flat.inlineC, h, ↓reduceDIte] :
            Flat.inlineC K θ (.br i a.1) = .let₁ a.1 (K.bsubst (LetCase.LocallyNameless.Tm.upSub θ)))).mpr
          (Body.let₁ (A := M) ⟨a.1, castLD (append_head i h) a.2⟩ (Body.bsubst (LetCase.LocallyNameless.DerivSubst.up s M) bK))
      else
        (congrArg (Body Φ (append R D) γ) (by simp only [Flat.inlineC, h, ↓reduceDIte] :
            Flat.inlineC K θ (.br i a.1) = .br ⟨blocks + (i.val - 1), by omega⟩ a.1)).mpr
          (Body.br _ ⟨a.1, castLD (append_exit_shift (R := R) i h) a.2⟩)
  | _, _, _, s, _, .let₁ (A := A) a tail => .let₁ a (Body.inlineC bK (liftDS s A) tail)
  | _, _, _, s, _, .let₂ (A := A) (B := B) a tail => .let₂ a (Body.inlineC bK (liftDS (liftDS s A) B) tail)
  | _, _, _, s, _, .case (A := A) (B := B) e left right =>
      .case e (Body.inlineC bK (liftDS s A) left) (Body.inlineC bK (liftDS s B) right)

variable (Φ) {blocks : Nat} (β : BoundCtx (Ty α) c) (R : Fin blocks → Ty α) (D : Fin exits → Ty α) in
/-- **An open row certificate**: a typed chain of request segments over the
captures `β`, from input `A`. -/
inductive ORowChain : Ty α → Type where
  | last {A : Ty α} {s : Flat Φ (blocks + exits) (c + 1)} (w : Body Φ (append R D) (β.snoc A) s) : ORowChain A
  | cons {A : Ty α} (M : Ty α) {s : Flat Φ (1 + exits) (c + 1)}
      (w : Body Φ (append ![M] D) (β.snoc A) s) (rest : ORowChain M) : ORowChain A

namespace ORowChain

variable {blocks : Nat} {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- **The inlined row**: each segment's continuation runs the rest, reading
the captures directly. -/
def code {A : Ty α} : ORowChain Φ β R D A → Flat Φ (blocks + exits) (c + 1)
  | @last _ _ _ _ _ _ _ _ _ _ s _ => s
  | @cons _ _ _ _ _ _ _ _ _ _ _ s _ rest => Flat.inlineC rest.code (capσ c) s

def codeW {A : Ty α} : (o : ORowChain Φ β R D A) → Body Φ (append R D) (β.snoc A) o.code
  | last w => w
  | cons _ w rest => Body.inlineC rest.codeW (capDS β _) w

/-- The intermediate segments. -/
def mids {A : Ty α} : ORowChain Φ β R D A → List (Flat Φ (1 + exits) (c + 1))
  | last _ => []
  | @cons _ _ _ _ _ _ _ _ _ _ _ s _ rest => s :: rest.mids

/-- The last segment, a graph block. -/
def lastSeg {A : Ty α} : ORowChain Φ β R D A → Flat Φ (blocks + exits) (c + 1)
  | @last _ _ _ _ _ _ _ _ _ _ s _ => s
  | cons _ _ rest => rest.lastSeg

/-- Every intermediate type is an enumeration type. -/
def Enum {A : Ty α} : ORowChain Φ β R D A → Prop
  | last _ => True
  | cons M _ rest => IsEnum M ∧ rest.Enum

/-- Every segment is a syntactic one-request block. -/
def OneRequest {A : Ty α} (o : ORowChain Φ β R D A) : Prop :=
  (∀ s ∈ o.mids, oneRequestBlock s = true) ∧ oneRequestBlock o.lastSeg = true

/-- **Specialize** along typed images of the captures; every segment keeps
its parameter as the newest variable. -/
def spec {σ : Fin c → LetCase.LocallyNameless.Tm Empty Φ 0}
    (s : DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β BoundCtx.nil σ) {A : Ty α} :
    ORowChain Φ β R D A → RowChain Φ R D A
  | last w => .last (w.bsubst (s.up A))
  | cons M w rest => .cons M (w.bsubst (s.up A)) (rest.spec s)

end ORowChain

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
