module

public import Silmaril.Logic.Lem.Datatype.Indexed.Source

/-! # Identity of a prepared simultaneous family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed
open Core

structure Schema where
  header : Header
  group : Group header
  heads : header.Index → TypeCtor
  labels : Labels group heads

def Batch.schema {path E ds} (b : Batch path E ds) : Schema := ⟨_, b.group, head, b.labels⟩

def Schema.protectedHeads (s : Schema) : List TypeCtor := List.ofFn s.heads ++ s.header.old

structure Family where
  first : Elaboration.Key
  before : Source.Env
  schema : Schema
  prior : Prior

private local instance {n} {A : Fin n → Type} [∀ i, DecidableEq (A i)] :
    DecidableEq ((i : Fin n) → A i) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm

deriving instance DecidableEq for Header
deriving instance DecidableEq for Field
deriving instance DecidableEq for Layout
deriving instance DecidableEq for Body
deriving instance DecidableEq for Group
deriving instance DecidableEq for Positive.Wrapper
deriving instance DecidableEq for Label
deriving instance DecidableEq for Labels

end Silmaril.Logic.Lem.Datatype.Indexed
