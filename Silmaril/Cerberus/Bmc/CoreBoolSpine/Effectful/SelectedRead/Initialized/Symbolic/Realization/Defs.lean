module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Defs
public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic

open Core Core.Dynamics Core.MemoryTrace Initialized.Operational PreexecCat
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

def raw (ρ : Model) : Int := WitnessSmt.readInt ρ readName

def readyLoad (p : Profile Unit) (m : Mem.Concrete.State) (k : List Frame) : State :=
  (IntSlot.Op.read.ready p.input.allocation p.input.base.index [] k).at m

/-- The lexical trace uses the caller's actual environment. The initialized
carrier retains the static load at path [0] even when its guard is false.
RF is guarded and translated from vertex indices to generated action IDs. -/
structure Agreement (p : Profile Unit) (b : Bool) (ρ : Model) (f : Program) (ls : Labels)
    (env : Env) (m : Mem.Concrete.State) (k : List Frame) : Prop where
  cell : ρ readName = .int (raw ρ)
  matching : p.atInput (raw ρ) b ρ
  source : SourceFacts p f 1 b ρ
  lexical : ∃ r, CheckedMetadata.generate [p.flag] 0 p.source.expr deps = some r ∧
    Readout p.source r f env 1 b ρ
  decoded : ∃ hr : @WitnessSmt.InRange 2 ρ,
    let w := WitnessSmt.decode ρ hr
    Initialized.Outcome p (raw ρ) b ρ w ∧
    ∀ i j : Fin 2, let x := (p.metadata (raw ρ)).fixed (Selected.decodeTags 1 ρ)
      ((x.witness w).rf.guard x.active) i j = true ↔ b = true ∧
        actionId p.generated.preexec i = 0 ∧ actionId p.generated.preexec j = 2
  projection : observed ρ = if b then some p.input.specifiedInteger else none
  body : Run f ls ⟨.effectExpr (erased p) env, k, m⟩ (if b then ["Load"] else [])
    (resultAt p b (raw ρ) m k)
  load : b = true →
    Run f ls ⟨.effectExpr (erased p) env, k, m⟩ [] (readyLoad p m k) ∧
    Dynamics.Step f ls (readyLoad p m k) (.memory "Load") (resultAt p b (raw ρ) m k)

open Installed

/-- Split a single LTS path at the caller's actual Store and the optional
Load. No memory label intervenes. The two driver labels precede creation of
the caller slot, and the exact return suffix includes the terminal label. -/
def linked (v : Signed) (b : Bool) (ρ : Model) (s : State) (ls : Labels)
    (m : Mem.Concrete.State) : Prop :=
  let f := file v b
  let l := lts f ls
  let endBody := resultAt (profile v) b (raw ρ) m (stack v b)
  let next := if b then readyLoad (profile v) m (stack v b) else endBody
  let reads : List Label := if b then [.memory "Load"] else []
  ∃ a k k' pre gap, l.MTr s pre ⟨writeControl v, k, a⟩ ∧
    events pre = ["Create", "Store", "Create"] ∧
    Dynamics.Step f ls ⟨writeControl v, k, a⟩ (.memory "Store") ⟨.value .unit, k', m⟩ ∧
    l.MTr ⟨.value .unit, k', m⟩ gap next ∧ events gap = [] ∧
    l.MTr next reads endBody ∧ l.MTr endBody (Return.suffix v b) (Return.halted v b m) ∧
    l.MTr s (pre ++ .memory "Store" :: (gap ++ reads ++ Return.suffix v b)) (Return.halted v b m)

/-- The supplied interpretation is indexed separately from the existential
model of the earlier completion theorem. Only its active read is observed. -/
structure Realization (v : Signed) (b : Bool) (ρ : Model) (s : State) (ls : Labels)
    (env : Env) (m : Mem.Concrete.State) : Prop where
  completion : Completion v b s ls env m
  agreement : Agreement (profile v) b ρ (file v b) ls env m (stack v b)
  returned : Return.value v b = match observed ρ with
    | some z => .loaded (.specified (.integer z))
    | none => .loaded (.unspecified intTy)
  path : linked v b ρ s ls m

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic
