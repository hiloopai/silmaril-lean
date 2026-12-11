module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Defs
public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Queries

/-! # Direct meaning of the additional source expression rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Elaboration Expression

variable {D : TypeModel} {n : Nat} {ps : List String} {δ : TyEnv ps.length}
  {g : Store} {ns : Namespace} {sizes : List (String × Nat)} {foreign : Bool}

/-- Expressions and patterns use the same scalar, vector and field
operations. No operation takes an arbitrary syntax tree or Core term. -/
structure Inputs (δ : TyEnv n) where
  patterns : @Patterns.Ops D n δ
  records : Constructors (D := D) δ

def backendModel (E : TokenEnv D) (g : Store) : Model (tokens g) :=
  fun s r => E r.val s

def Atoms.meaning (E : TokenEnv D) (v : @Patterns.Ops D _ δ) :
    Handler (Atoms g ns ps sizes foreign) (Site.Value δ)
  | _, _, _, .unit, _, _ => v.unit
  | _, _, _, .char (k := k) _, _, _ => v.char k.toUInt8
  | _, _, _, .string (s := s), _, _ => v.string (Surface.Literal.stringBytes s)
  | _, _, _, .number (k := k) _ _, cs, ρ => cs 0 ρ (v.numeral k)
  | _, _, _, .size (v := m) _, _, _ => m
  | _, _, _, .typed _, cs, ρ => cs 0 ρ
  | _, _, _, .backend r _, _, _ => r.eval (backendModel E g) δ

theorem bit_eq : (Library.Scalar.bit : Ty n) = Numeric.Vector.bit :=
  congrArg (fun sizes => Ty.named Numeric.bitHead sizes (fun _ => .bool)) (funext fun i => i.elim0)

def Vectors.meaning (v : @Patterns.Ops D _ δ) :
    Handler (Vectors ps sizes) (Site.Value δ)
  | _, _, _, .bit (b := b), _, _ => cast (congrArg (Val δ) bit_eq) (v.bit b)
  | _, _, _, .literal (xs := xs) (a := a), cs, ρ => v.vector a xs.length (fun i => cs i ρ)
  | _, _, _, .index (a := a) (w := w) i _, cs, ρ => v.get a w (cs 0 ρ) i
  | _, _, _, .slice (a := a) (w := w) (count := c) lo _ _ fits, cs, ρ => v.slice a w lo c fits (cs 0 ρ)

noncomputable def meaning (M : @Model D g.frag) (E : TokenEnv D) (v : @Inputs D _ δ) :
    Handler (Form g ns ps sizes foreign) (Site.Value δ) :=
  Handler.sum (Handler.sum (Atoms.meaning E v.patterns) (Vectors.meaning v.patterns))
    (Handler.sum (Records.meaning v.patterns.field v.records) (Binders.meaning M v.patterns))

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
