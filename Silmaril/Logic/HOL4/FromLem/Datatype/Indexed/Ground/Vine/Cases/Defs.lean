module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Equations

/-! # Constructor equations for the linked Vine reader

Abstract over the implementation in each test, then apply the test
to the qualified constant. No pattern helper occurs in these terms. -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases

open Lem
open Table
open scoped Lem.Core


/-- All `Leaf b` inputs return false. -/
def onLeaf : Client.Probe Table.read :=
  ⟨.arr .bool .bool, .lam (.lam (.app (.var 1) (.app (.global (ref 0 ground)) (.var 0)))), .lam (.bool false)⟩

/-- On `Rise (b, Load (c, x))` return the payload, independently of both flags. -/
def onLoad : Client.Probe Table.read :=
  ⟨.arr .bool (.arr .bool (.arr .bool .bool)),
   .lam (.lam (.lam (.lam (.app (.var 3) (.app (.global (ref 1 ground))
     (lem_app% (.global (pair kType)) [.var 2,
       .app (.global (ref 2 ground)) (lem_app% (.global (pair .bool)) [.var 1, .var 0])])))))),
   .lam (.lam (.lam (.var 0)))⟩

/-- On `Rise (b, Back xs)` return false for every list. -/
def onBack : Client.Probe Table.read :=
  ⟨.arr .bool (.arr (.list vType) .bool),
   .lam (.lam (.lam (.app (.var 2) (.app (.global (ref 1 ground))
     (lem_app% (.global (pair kType)) [.var 1, .app (.global (ref 3 ground)) (.var 0)]))))),
   .lam (.lam (.bool false))⟩

def probes := [onLeaf, onLoad, onBack]

abbrev w := Named.world
noncomputable abbrev model : @Core.Model w.types Table.frag := letI := w.types; w.runtime.reduct erase

def primitives := [Table.pair Table.kType, Table.pair .bool, Table.cons, Table.nil]
def inputs := Table.constructors ++ primitives

variable {O : TypeOps} (L : Library O) (K : KernelModel O)

/-- Five sentences about the three clients in the same signature. -/
noncomputable def sentences : List (Sentence (Table.sig L)) :=
  [(Table.budRow L).equation, (Table.fallenRow L).equation] ++
    probes.map fun p => p.branch.hol4 (Table.link L).globals

def Laws := ∀ t ∈ sentences L, (kernelRoom O).Sat (.mk K) t.lower

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases
