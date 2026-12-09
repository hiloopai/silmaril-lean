module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # Packing a reached keyword mapping

Keyword names are supplied in call order. Duplicate bindings are not
mapping overwrites: the caller must reject them before packing. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector

open Core.Module.Dictionary (Entry Object)

/-- Represent the reached keyword values without collapsing equal names
or reordering the inputs. The caller owns argument diagnostics. -/
def entries? (values : List (String × Value)) : Option (List Entry) :=
  values.mapM fun (name, value) =>
    (value.tupleElement?).map fun atom => (Class.Prepared.key name, atom)

/-- A fresh dictionary even for zero keywords. The address is a reference;
only the new heap cell stores the ordered entries. -/
def allocateWith {H : Type} (ops : Preparation H) (heap : H) (entries : List Entry) : Object × H :=
  (⟨(ops.project heap).next⟩, ops.allocate heap (.dictionaryData entries))

def readArgument (read : String → Except Failure Value) : Core.Module.Dictionary.Argument → Except Failure Value
  | .literal atom => .ok (Value.ofTupleElement atom)
  | .global key => read key

def readInputs (read : String → Except Failure Value)
    (inputs : List (String × Core.Module.Dictionary.Argument)) : Except Failure (List (String × Value)) :=
  inputs.mapM fun (name, operand) => (readArgument read operand).map (name, ·)

/-- Prepare checked explicit keywords from left to right. The source
checker excludes repeated explicit keywords (a Python syntax error).
Do not allocate the collector until all actual reads succeed. -/
def prepareWith {H : Type} (ops : Preparation H) (read : H → String → Except Failure Value)
    (inputs : List (String × Core.Module.Dictionary.Argument)) (heap : H) :
    EStateM.Result Failure H Object :=
  match readInputs (read heap) inputs with
  | .error error => .error error heap
  | .ok values =>
    if !(decide ((values.map Prod.fst).Nodup) : Bool) then .error .unsupportedPreparedCall heap
    else match entries? values with
      | none => .error .unsupportedDictionaryOperand heap
      | some entries =>
        let (object, after) := allocateWith ops heap entries
        .ok object after

/-- Pack the already checked overflow once, leaving the empty tuple canonical. -/
def packTailWith {H : Type} (ops : Preparation H) (heap : H) (present : Bool)
    (contents : List Core.Module.Value) : List Value × H :=
  if present then
    let (tuple, payload) := Dispatch.Positionals.pack (ops.project heap).next (.flat (contents.map .scalar))
    ([tuple], payload.elim heap (ops.allocate heap))
  else ([], heap)

open Call.FixedKeywordCollector (Signature Actuals) in
/-- Check the complete frame vector before packing the positional tail or
allocating the ordered remainder. The mapping-free return still uses its
integer-only shallow-tuple profile. -/
def prepareFixedWith {H : Type} (ops : Preparation H) (heap : H) (signature : Signature) (actuals : Actuals) :
    EStateM.Result Failure H (List Value) :=
  match Call.FixedKeywordCollector.bind signature actuals with
  | .error error => .error error heap
  | .ok bound =>
    if (bound.fixed ++ bound.keywordOnly).all (·.scalar?.isSome) &&
        (signature.collectKeywords || (bound.positionalTail ++ bound.keywordOnly).all (fun | .int _ => true | _ => false)) then
      match bound.positionalTail.mapM Value.scalar? with
      | none => .error .unsupportedTupleElement heap
      | some tail =>
        match entries? bound.excess with
        | none => .error .unsupportedDictionaryOperand heap
        | some entries =>
          let (rest, packed) := packTailWith ops heap signature.collectPositionals tail
          let locals := bound.fixed ++ rest ++ bound.keywordOnly
          if signature.collectKeywords then
            let (object, after) := allocateWith ops packed entries
            .ok (locals ++ [.dictionary object]) after
          else .ok locals packed
    else .error .unsupportedTupleElement heap

end Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector
