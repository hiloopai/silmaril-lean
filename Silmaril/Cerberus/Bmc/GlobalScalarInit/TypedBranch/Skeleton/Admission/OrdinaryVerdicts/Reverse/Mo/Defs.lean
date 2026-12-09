module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo

open Cat
open CatSource (mo coMap gated bool)
open ExactRf (eq)

def withClocks (x : Extension) (clocks : V → Int) : Extension :=
  {x with coClock := some ∘ clocks}

/-- Strict, ordered primitive CO. This is independent of activity and of
all Common clock constraints (zero/positive and distinctness assertions). -/
def ordered {n : Nat} (η : Env n) (clock : Fin n → Int) (a b : Fin n) : Bool :=
  decide (clock a < clock b) && η.set .w a && η.set .w b && η.rel .loc a b

/-- Check the source Load/Store cut and the raw primitive CO interpretation.
No installed root, queue, snapshot or readout is an input. -/
def checkOrdering {n : Nat} (η : Env n) (clock : Fin n → Int) : Bool :=
  (vertices n).all (fun a => η.set .r a != η.set .w a) &&
  (vertices n).all fun a => (vertices n).all fun b => ordered η clock a b == η.rel .co a b

def tree (readA readB : Bool) (a b : V) : ExactRf.Tree :=
  eq (mo a.val b.val) (if readA || readB then bool false else gated a.val b.val (coMap a.val b.val))

def roots (c : CatSource.Capture) := c.entries.filter (fun r => r.key == "mo")

/-- Complete attached grid with the exact CO-map child on writer pairs and
literal false on the complement. The ordered endpoints are not exchanged. -/
def indexed (c : CatSource.Capture) (en : Enumerator.Capture) : Bool :=
  MemoryAssertions.tablesOk c.rf.ast && Enumerator.check en && Enumerator.agreesCat en c &&
  ((roots c).map (fun r => (r.fromAid,r.toAid))).isPerm Fr.grid && (roots c).all fun r =>
    ((do
      let a ← eventOf r.fromAid
      let b ← eventOf r.toAid
      let readA ← Fr.readAt c a
      let readB ← Fr.readAt c b
      return r.slots.isSome && ExactRf.matchesTree c.rf.ast 56 r.term (tree readA readB a b) &&
        CatSource.EcoRows.moWired c r) : Option Bool) == some true

/-- Satisfaction of just the installed MO defining roots. -/
def Holds (c : CatSource.Capture) (x : Extension) : Prop :=
  ∀ r ∈ roots c, ExactRf.Semantics.evalWith (algebra x) c.rf.ast 56 r.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo
