module

public import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedFile

open Core CoreVariadic

variable {M : MemoryModel} {a : Type}

/-- Fields of the selected defined procedure and singleton object annotation.
Keep the actual binder, type annotations, and body without rewriting them. -/
structure Selection (M : MemoryModel) (a : Type) where
  binder : Sym
  objectAnnots : List Annot
  body : E M a

def Selection.parameter (source : Selection M a) : ScalarParamInit.Parameter :=
  ⟨source.binder, .object .pointer, .mk source.objectAnnots (.basic (.integer (.signed .int)))⟩

/-- The checked file boundary. Lookups use the real Core maps, not display
names. The source type is the C parameter object's type, not an `int *`
annotation. The return type, prototype flag and attributes are not interpreted. -/
def Matches (file : File M BaseType a) (fn : Sym) (source : Selection M a) : Prop :=
  file.callingConvention = .normal ∧ file.globs = [] ∧
    (∃ loc marker result, file.funs.lookup fn =
      some (.procedure loc marker result [(source.binder, source.parameter.type)] source.body)) ∧
    ∃ loc attrs result name proto, file.funInfo.lookup fn =
      some (loc, attrs, result, [(some name, source.parameter.objectType)], false, proto) ∧
      name.key = source.binder.key

/-- Select from an already typed Core file, not from startup or from the
untyped wire document. Reject all global entries, even declarations. -/
def select (file : File M BaseType a) (fn : Sym) : Option (Selection M a) :=
  match file.callingConvention, file.globs, file.funs.lookup fn, file.funInfo.lookup fn with
  | .normal, [], some (.procedure _ _ _ [(binder, .object .pointer)] body),
      some (_, _, _, [(some name, .mk ann (.basic (.integer (.signed .int))))], false, _) =>
    if name.key = binder.key then some ⟨binder, ann, body⟩ else none
  | _, _, _, _ => none

/-- Allocation, target and payload observations still come from the caller,
indexed by the binder/type actually found by `select`. -/
abbrev Observations := (param : ScalarParamInit.Parameter) → ScalarParamInit.ScalarInputs param

structure Compiled (σ : Type) (file : File M BaseType a) (fn : Sym)
    (keys : CoreDirectData.InputKeys) (observe : Observations) where
  source : Selection M a
  checked : select file fn = some source
  profile : InitializedCandidate.Profile σ source.parameter (observe source.parameter) keys source.body

/-- File selection followed by the unchanged initialized body compiler. -/
def compile (σ : Type) (file : File M BaseType a) (fn : Sym)
    (keys : CoreDirectData.InputKeys) (observe : Observations) : Option (Compiled σ file fn keys observe) :=
  match h : select file fn with
  | none => none
  | some source =>
    (InitializedCandidate.compile σ source.parameter (observe source.parameter) keys source.body).map
      (fun p => ⟨source, h, p⟩)

end Silmaril.Cerberus.Bmc.InitializedFile
