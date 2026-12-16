module

public import Silmaril.Calculi.MLIRSSA.Ordered.Native
public import Silmaril.SSA.CalculusInstitution.Translations

/-! # Ordered MLIR equations over port-preserving dialect maps -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Institution

open CategoryTheory Opposite
open Silmaril.SSA.CalculusInstitution
open Silmaril.SSA.RVSDG.Institution.Signature (opcodeMap)

/-- Value sorts are fixed. Each opcode map preserves both ordered profiles. -/
abbrev Signature (V : Type) := Silmaril.SSA.RVSDG.Institution.Signature.{0,0} V PUnit

variable {V : Type} {S T : Signature V}

def rename (f : S ⟶ T) : Prim S.op → Prim T.op
  | .read w => .read w
  | .step x => .step (opcodeMap f x)
  | .resume g a => .resume g a
  | .select w => .select w

def sigMap (f : S ⟶ T) : SigMap (sig S.op) (sig T.op) where
  base := SSA.Ty.base
  pop := rename f
  eop := id
  psrc p := (substTy_id _).trans (by cases p <;> rfl)
  ptrg p := (substTy_id _).trans (by cases p <;> rfl)
  esrc e := nomatch e
  etrg e := nomatch e

def signatures (V : Type) : Signature V ⥤ SSA.Sig where
  obj S := sig S.op
  map := sigMap
  map_id _ := SigMap.ext rfl (funext fun p => by cases p <;> rfl) rfl
  map_comp _ _ := SigMap.ext rfl (funext fun p => by cases p <;> rfl) rfl

def reduct (f : S ⟶ T) (M : Model T.op) : Model S.op where
  value := M.value
  State := M.State
  Fault := M.Fault
  step x := M.step (opcodeMap f x)

def models (V : Type) : (Signature V)ᵒᵖ ⥤ Type 1 where
  obj S := Model S.unop.op
  map f := ↾(reduct f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev blocks (V : Type) : Language (Signature V) where
  Judgment _ := Scope V × Row V
  Term {S} j := Block S.op j.1 j.2

/-- The entire typed λ_iter language at effect pure over the generated vocabulary. -/
abbrev programs (V : Type) : Language (Signature V) where
  Judgment S := (direct .pure).Judgment (sig S.op)
  Term {S} j := (direct .pure).Term (S := sig S.op) j

def source (V : Type) : Semantics (blocks V) where
  models := models V ⋙ typeToCat
  Den M j := Env M.as j.1 → EStateM M.as.Fault M.as.State (Data M.as j.2)
  eval M _ := run M.as

/-- Standard wiring, arbitrary fallible primitive functions. Use the
existing relation model to evaluate the target syntax independently. -/
def target (V : Type) : Semantics (programs V) where
  models := models V ⋙ typeToCat
  Den M j := (interpretation M.as).ctx j.1 → Set ((interpretation M.as).ty j.2)
  eval M _ := (interpretation M.as).interp

def translate (S : Signature V) (e : Equation (blocks V) S) : Equation (programs V) S :=
  ⟨([frame e.judgment.1], outcome e.judgment.2), lower e.lhs, lower e.rhs⟩

/-- Same terms, in the existing institution over arbitrary intrinsic signatures. -/
def nativeEquation (S : Signature V) (e : Equation (blocks V) S) :
    Equation (direct .pure) (sig S.op) :=
  let a := translate S e
  ⟨a.judgment, a.lhs, a.rhs⟩

def linked (p : Sentence (blocks V) S) : Sentence (direct .pure) (sig S.op) :=
  ⟨_, sigMap p.link, nativeEquation p.source p.equation⟩

def world (_ : Unit) : World.{0,0,1} := ⟨Type, SSA.TypeModel.rel⟩
abbrev native := (Freyd.iter .pure).inFamily world

def standard (M : Model S.op) : (native.room (sig S.op)).Mod :=
  ⟨⟨(), interpretation M⟩⟩

end Silmaril.MLIRSSA.Ordered.Institution
