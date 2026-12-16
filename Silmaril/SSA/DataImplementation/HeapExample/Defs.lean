module

public import Silmaril.SSA.DataImplementation.Validity.Thms
public import Silmaril.SSA.DataImplementation.Rules.Heap
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
public import Silmaril.SSA.HeapTypicality.Blocks.Defs

/-! # A data and logical sort over Krishnaswami's standard heap -/

@[expose] public section
noncomputable section

namespace SSA.Ref.DataImplementation.HeapExample

open Nom SepAlg
open Silmaril.SSA.CalculusInstitution (substTy)

/-- Extend the standard signature by two base sorts and one action. -/
abbrev liftTy := substTy (fun x : Std.SBase => Ty.base (Sum.inl x : Std.SBase ⊕ Bool))

abbrev source : Sig where
  Base := Std.SBase ⊕ Bool
  POp := Std.SPOp
  EOp := Option Std.SEOp
  psrc p := liftTy (Std.sig.psrc p)
  ptrg p := liftTy (Std.sig.ptrg p)
  esrc f := f.elim (.base (.inr false)) (fun g => liftTy (Std.sig.esrc g))
  etrg f := f.elim (.base (.inr false)) (fun g => liftTy (Std.sig.etrg g))

abbrev data : source.Ty := .base (.inr false)
abbrev witness : source.Ty := .base (.inr true)
abbrev payload : Std.sig.Ty := .sum (.base .val) .unit

/-- Both new sorts are represented by optional heap values, which can carry names. -/
abbrev image : Image source Std.sig where
  base := Sum.elim Ty.base (fun _ => payload)
  pop
    | .num n => Tm.pop (S := Std.sig) (.num n) (.var .z)
    | .ptr => Tm.pop (S := Std.sig) .ptr (.var .z)

def retain (g : Std.SEOp) : Retained image (some g) :=
  ⟨g, by cases g <;> rfl, by cases g <;> rfl⟩

abbrev target := Std.model ℕ

/-- The user instruction returns its argument. All other calls are primitive. -/
def calls : Calls image target
  | none => .code (.app .stoup (.var .z))
  | some g => (retain g).call

def choice : image.Choice target calls where
  ch := ⟨some .ch, ()⟩
  fixed _ := rfl
  reply := image.read target (source.etrg (some .ch))
  equivariant := image.read_smul target (source.etrg (some .ch))
  retained := rfl

abbrev model := image.reduct target calls (.inl .loc) rfl (choice.scheduler Std.equivariant)
abbrev values := image.values target calls (.inl .loc) rfl (choice.scheduler Std.equivariant)

/-- The caller names the input by a ghost of a separate logical sort.
The reply must be that same value. The body cannot inspect the ghost. -/
def echo : Spec model none where
  G := witness
  pre x y := {w | x = y ∧ w = emp}
  post _ y z := {w | z = y ∧ w = emp}
  pre_smul π _ _ _ h := ⟨congrArg (π • ·) h.1, (congrArg (π • ·) h.2).trans (NomSepAlg.smul_emp π)⟩
  post_smul π _ _ _ _ h := ⟨congrArg (π • ·) h.1, (congrArg (π • ·) h.2).trans (NomSepAlg.smul_emp π)⟩

/-- Retain the standard contract, including the specification ghost for read. -/
def standard (f : Std.SEOp) : Spec model (some f) := by
  let t := (Std.specs ℕ).sp f
  cases f <;> exact ⟨liftTy t.G, t.pre, t.post, t.pre_smul, t.post_smul⟩

def returning : RTm model [data] (.arr data) .reg := .app .stoup (.var .z)

def calling : RTm model [data] (.arr data) .reg :=
  .op none (.var .z) (.app .stoup (.var .z))

/-- A client equation. It can be used at other arguments by substitution. -/
inductive Law : {Γ : Ctx source} → {l : source.LTy} → LTyR model Γ l →
    RTm model Γ l .reg → RTm model Γ l .reg → Assn model Γ → Prop
  | echo : Law (.arr data .emp Fx.one) calling returning .emp

def specs : Specs model where
  sp
    | none => echo
    | some f => standard f
  fresh f := f = some .alloc
  ax := Law

end SSA.Ref.DataImplementation.HeapExample
