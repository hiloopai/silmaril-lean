module

public import Silmaril.Logic.Lem.Library.Word.Operations
public import Silmaril.Logic.Lem.Classes.Dictionary.Defs

/-! # Machine_word externals with the output index constrained by Size -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word
open Core

def sizeClass : Classes.Class := ⟨["Machine_word", "Size"], [("size", .nat)], false⟩

inductive SizeOp where
  | fromNatural | fromBitlist | fromNumeral | zeroExtend | signExtend
  deriving DecidableEq, Repr

def sizeOps : List SizeOp := [.fromNatural, .fromBitlist, .fromNumeral, .zeroExtend, .signExtend]

def SizeOp.name : SizeOp → String
  | .fromNatural => "wordFromNatural" | .fromBitlist => "wordFromBitlist"
  | .fromNumeral => "wordFromNumeral"
  | .zeroExtend => "zeroExtend" | .signExtend => "signExtend"

def SizeOp.key (o : SizeOp) : Elaboration.Key := ["Machine_word", o.name]

/-- On Isabelle wordFromNatural has an ordinary inline body. Both targets
select a Lem body for wordFromInteger, which is absent from this list. -/
def SizeOp.enabled (t : Surface.Target) (o : SizeOp) :=
  t == .hol || (t == .isabelle && o != .fromNatural)

def SizeOp.qualified : SizeOp → Classes.Qualified
  | .fromNatural => ⟨⟨1, .arr Scalar.natural (mword (.param 0))⟩, [⟨sizeClass, 0⟩]⟩
  | .fromBitlist => ⟨⟨1, .arr (.list .bool) (mword (.param 0))⟩, [⟨sizeClass, 0⟩]⟩
  | .fromNumeral => ⟨⟨1, .arr Scalar.numeral (mword (.param 0))⟩, [⟨sizeClass, 0⟩]⟩
  | .zeroExtend | .signExtend =>
    ⟨⟨2, .arr (mword (.param 0)) (mword (.param 1))⟩, [⟨sizeClass, 1⟩]⟩

/-- Prover casts and injections use the result *type*. The Size dictionary
is required for source applications, but no method is called by these targets. -/
def SizeOp.meaning (P : Profile) (D : TypeModel) : (o : SizeOp) →
    (δ : TyEnv o.qualified.lower.arity) → @Val _ (P.types D) δ o.qualified.lower.body
  | .fromNatural, δ | .fromNumeral, δ => fun _ => BitVec.ofNat (P.width (δ (0 : Fin 1)))
  | .fromBitlist, δ => fun _ => ofBl (P.width (δ (0 : Fin 1)))
  | .zeroExtend, δ => fun _ => BitVec.setWidth (P.width (δ (1 : Fin 2)))
  | .signExtend, δ => fun _ => BitVec.signExtend (P.width (δ (1 : Fin 2)))

theorem SizeOp.zeroExtend_value (P : Profile) (D : TypeModel) (δ : TyEnv 2)
    (dict : Nat × Bool) (x : BitVec (P.width (δ 0))) :
    SizeOp.zeroExtend.meaning P D δ dict x = BitVec.ofNat (P.width (δ 1)) x.toNat :=
  (BitVec.ofNat_toNat _ x).symm

theorem SizeOp.signExtend_value (P : Profile) (D : TypeModel) (δ : TyEnv 2)
    (dict : Nat × Bool) (x : BitVec (P.width (δ 0))) :
    SizeOp.signExtend.meaning P D δ dict x = BitVec.ofInt (P.width (δ 1)) x.toInt := rfl

/-- HOL4's coordinate equation for sw2sw, including narrowing. -/
theorem SizeOp.signExtend_bit (P : Profile) (D : TypeModel) (δ : TyEnv 2)
    (dict : Nat × Bool) (x : BitVec (P.width (δ 0))) (i : Nat) (hi : i < P.width (δ 1)) :
    BitVec.getLsbD (SizeOp.signExtend.meaning P D δ dict x) i =
      if i < P.width (δ 0) ∨ P.width (δ 1) < P.width (δ 0) then x.getLsbD i else x.msb := by
  change (x.signExtend (P.width (δ 1))).getLsbD i = _
  rw [BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and]
  simp only [show (i < P.width (δ 0) ∨ P.width (δ 1) < P.width (δ 0)) ↔ i < P.width (δ 0) by omega]

end Silmaril.Logic.Lem.Library.Word
