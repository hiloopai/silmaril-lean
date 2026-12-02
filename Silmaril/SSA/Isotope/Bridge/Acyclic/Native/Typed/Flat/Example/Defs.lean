module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Defs

/-! # Ranked flat tables with an unreachable cycle

The requests `k1, k2 : atom → atom` of `EffectExample`, over one input `x`,
one exit of type `atom`.
- `jump12`: the entry jumps to row `1` with `k2(x)`; row `1` exits with `k1`
  of its packet; row `0` jumps to itself and is unreachable. Its entry is
  ranked (`entryCheck`), but the whole table is not.
- `jump21`: the same table with the two requests swapped.
- `straight12`: no rows; the entry binds `k2(x)` and exits with `k1` of it.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.FlatExample

open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Finite.Stop.PureAtom.EffectExample (EOp oneAtom)

abbrev B : Ty Unit := .base ()
abbrev L : Fin 3 → Ty Unit := SSA.FiniteSum.append (fun _ : Fin 2 => B) (fun _ : Fin 1 => B)

def rows12 : Fin 2 → Flat EOp 3 2
  | 0 => .br 0 (.bv 0)
  | 1 => .br 2 (.op .k1 (.bv 0))

def rows21 : Fin 2 → Flat EOp 3 2
  | 0 => .br 0 (.bv 0)
  | 1 => .br 2 (.op .k2 (.bv 0))

def jump12 : FiniteCFG EOp 2 1 1 := ⟨.br 1 (.op .k2 (.bv 0)), rows12⟩
def jump21 : FiniteCFG EOp 2 1 1 := ⟨.br 1 (.op .k1 (.bv 0)), rows21⟩
def straight12 : FiniteCFG EOp 0 1 1 := ⟨.let₁ (.op .k2 (.bv 0)) (.br 0 (.op .k1 (.bv 0))), Fin.elim0⟩

def w12 : Witness jump12 oneAtom (fun _ => B) (fun _ => B) where
  entry := .br 1 ⟨_, .op (f := EOp.k2) (.bv (ι := 0))⟩
  block
    | 0 => .br (L := L) 0 ⟨_, .bv (ι := 0)⟩
    | 1 => .br 2 ⟨_, .op (f := EOp.k1) (.bv (ι := 0))⟩

def w21 : Witness jump21 oneAtom (fun _ => B) (fun _ => B) where
  entry := .br 1 ⟨_, .op (f := EOp.k1) (.bv (ι := 0))⟩
  block
    | 0 => .br (L := L) 0 ⟨_, .bv (ι := 0)⟩
    | 1 => .br 2 ⟨_, .op (f := EOp.k2) (.bv (ι := 0))⟩

def ws : Witness straight12 oneAtom Fin.elim0 (fun _ => B) where
  entry := .let₁ ⟨_, .op (f := EOp.k2) (.bv (ι := 0))⟩ (.br 0 ⟨_, .op (f := EOp.k1) (.bv (ι := 0))⟩)
  block i := i.elim0

theorem r12 : entryCheck jump12 = true := by decide +kernel
theorem r21 : entryCheck jump21 = true := by decide +kernel
theorem rs : entryCheck straight12 = true := by decide +kernel

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.FlatExample
