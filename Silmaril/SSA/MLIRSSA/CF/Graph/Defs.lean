module

public import Silmaril.SSA.MLIRSSA.CF.Blocks.Thms

/-! Close a finite MLIR CFG with Krishnaswami's recursive lexical where-block.
No topological ordering or termination hypothesis is needed. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env Var)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Frame Cfg)

variable {O : OpSignature} {D : List (List Width)} {I R A B : List Width}
  {X Y J : SSA.Ctx (vocab O)}

abbrev Graph (O : OpSignature) (D : List (List Width)) (I R : List Width) :=
  Cfg O (Label D) I R

def consRef {w : Width} (x : SSA.Var X (.base w)) (ρ : Refs O A X) : Refs O (w :: A) X
  | _, .here => x
  | _, .there y => ρ y

def noRefs : Refs O [] X := fun x => nomatch x

def appendRefs : {A : List Width} → Refs O A X → Refs O B X → Refs O (A ++ B) X
  | [], _, σ => σ
  | _ :: _, ρ, σ => consRef (ρ .here) (appendRefs (fun x => ρ (.there x)) σ)

/-- Destructure a packet in slot order. The continuation receives the renaming
of the captured scope as well as references to the new fields. -/
def unpack : (A : List Width) → {X : SSA.Ctx (vocab O)} → SSA.Var X (layout A) →
    (∀ {Y}, SSA.Ren X Y → Refs O A Y → SSA.Rgn (vocab O) Y J) → SSA.Rgn (vocab O) X J
  | [], X, _, k => k (SSA.Ren.id X) noRefs
  | [_], X, v, k => k (SSA.Ren.id X) (consRef v noRefs)
  | _ :: w :: ws, _, v, k => .letpair (ε := .pure) (.var v)
      (unpack (w :: ws) .z fun τ ρ =>
        k (fun _ x => τ (.s (.s x))) (consRef (τ (.s .z)) ρ))

/-- Enter with one tuple. Successors receive the edge packet at zero
and the invariant entry packet at one. -/
def entry (g : Graph O D I R) : SSA.Rgn (vocab O) [layout I] (targets O D R) :=
  unpack I .z fun _ ρ => (lower ρ g.entry).2.rgn

def succBlock (g : Graph O D I R) (l : Label D A) :
    SSA.Rgn (vocab O) [layout A, layout I] (targets O D R) :=
  unpack I (.s .z) fun τ σ => unpack A (τ .z) fun υ ρ =>
    (lower (appendRefs ρ (fun x => υ (σ x))) (g.block l)).2.rgn

abbrev internal (O : OpSignature) (D : List (List Width)) : SSA.Ctx (vocab O) := D.map layout

def slot (O : OpSignature) : {D : List (List Width)} → {A : List Width} →
    Label D A → SSA.Var (internal O D) (layout A)
  | _, _, .head => .z
  | _, _, .tail l => .s (slot O l)

/-- Tabulation preserves positions when two label profiles are equal. -/
def tabulate (P : (vocab O).Ty → Type) :
    (D : List (List Width)) → (∀ {A}, Label D A → P (layout A)) →
      ∀ ⦃T⦄, SSA.Var (internal O D) T → P T
  | [], _, _, l => nomatch l
  | _ :: _, f, _, .z => f .head
  | _ :: D, f, _, .s l => tabulate P D (fun x => f (.tail x)) l

def successors (g : Graph O D I R) :
    SSA.Blocks (vocab O) [layout I] [layout R] (internal O D) :=
  tabulate (fun T => SSA.Rgn (vocab O) [T, layout I] (targets O D R)) D (succBlock g)

def lexical (g : Graph O D I R) : SSA.Rgn (vocab O) [layout I] [layout R] :=
  .wh (internal O D) (entry g) (successors g)

def initial (ev : Eval O) (x : Env I) : (interp ev).ctx [layout I] := (PUnit.unit, payload x)

def resultTag (ev : Eval O) (y : Env R) : (interp ev).ty (SSA.lty [layout R]).erase :=
  .inr (payload y)

def frameTag (ev : Eval O) (fr : Frame (Label D)) : (interp ev).ty (SSA.lty (internal O D)).erase :=
  tag (interp ev) (slot O fr.label) (payload fr.args)

end Silmaril.MLIRSSA.CF
