module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics

structure ArmSpine where
  seqAnn : List Annot
  boundAnn : List Annot
  bindAnn : List Annot
  arenaAnn : List Annot
  patternAnn : List Annot
  pointerPatAnn : List Annot
  valuePatAnn : List Annot
  pointerEffectAnn : List Annot
  pointerAnn : List Annot
  literalEffectAnn : List Annot
  literalAnn : List Annot
  joinAnn : List Annot
  joinPatAnn : List Annot
  storeAnn : List Annot
  typeAnn : List Annot
  objectAnn : List Annot
  ptrAnn : List Annot
  resultAnn : List Annot
  unitAnn : List Annot
  unitPureAnn : List Annot
  globalRef : Sym
  pointerBinder : Sym
  valueBinder : Sym
  ptr : Sym
  literal : Int
  loc : Loc
  storeValue : PE
  resultValue : PE

def ArmSpine.binding (a : ArmSpine) : Pattern Sym := .mk a.patternAnn (.ctor .tuple [
  .mk a.pointerPatAnn (.base (some a.pointerBinder,.object .pointer)),
  .mk a.valuePatAnn (.base (some a.valueBinder,.loaded .integer))])
def ArmSpine.pointerOperand (a : ArmSpine) : EE := .mk a.pointerEffectAnn (.pure (.mk a.pointerAnn () (.sym a.globalRef)))
def ArmSpine.literalOperand (a : ArmSpine) : EE := Interleave.literal a.literalEffectAnn a.literalAnn (.loaded (.specified (.integer a.literal)))
def ArmSpine.ty (a : ArmSpine) : PE := .mk a.typeAnn () (.val (.ctype (Mem.Concrete.intType a.objectAnn)))
def ArmSpine.ptrExpr (a : ArmSpine) : PE := .mk a.ptrAnn () (.sym a.ptr)
def ArmSpine.action (a : ArmSpine) : PolarizedAction Codec.wireModel Unit Unit Sym :=
  .mk .neg (.mk a.loc () (.store false a.ty a.ptrExpr a.storeValue .na))
def ArmSpine.store (a : ArmSpine) : EE := .mk a.storeAnn (.action a.action)
def ArmSpine.result (a : ArmSpine) : EE := .mk a.resultAnn (.pure a.resultValue)
def ArmSpine.joinPat (a : ArmSpine) : Pattern Sym := .mk a.joinPatAnn (.base (none,.unit))
def ArmSpine.join (a : ArmSpine) : EE := .mk a.joinAnn (.wseq a.joinPat a.store a.result)
def ArmSpine.arena (a : ArmSpine) : EE := .mk a.arenaAnn (.unseq [a.pointerOperand,a.literalOperand])
def ArmSpine.bind (a : ArmSpine) : EE := .mk a.bindAnn (.wseq a.binding a.arena a.join)
def ArmSpine.tail (a : ArmSpine) : EE := Interleave.literal a.unitAnn a.unitPureAnn .unit

def ArmSpine.body (a : ArmSpine) (discardAnn : List Annot) : EE :=
  .mk a.seqAnn (.sseq (.mk discardAnn (.base (none,.loaded .integer))) (.mk a.boundAnn (.bound a.bind)) a.tail)

def checkedLoaded (callee binder : Sym) : PE → Bool
  | .mk _ () (.call (.sym f) [.mk _ () (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))),
      .mk _ () (.sym z)]) => f.key == callee.key && z.key == binder.key
  | _ => false

structure CheckedArm {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e) (taken : Bool) where
  arm : ArmSpine
  discardAnn : List Annot
  actual : arm.body discardAnn = (if taken then s.spine.yes else s.spine.no)
  literal : arm.literal = (if taken then c.reader.yes else c.reader.no).literal
  globalKey : arm.globalRef.key = c.projection.global.name.key
  notCondition : arm.globalRef.key ≠ s.spine.condition.key
  notTest : arm.globalRef.key ≠ s.spine.guardSym.key
  pointerKey : arm.ptr.key = arm.pointerBinder.key
  distinct : arm.pointerBinder.key ≠ arm.valueBinder.key
  storeOK : checkedLoaded c.projection.converter arm.valueBinder arm.storeValue = true
  resultOK : checkedLoaded c.projection.converter arm.valueBinder arm.resultValue = true

def selectArm {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e) (taken : Bool) : Option (CheckedArm s taken) :=
  match h : (if taken then s.spine.yes else s.spine.no) with
  | .mk sa (.sseq (.mk da (.base (none,.loaded .integer))) (.mk ba (.bound
      (.mk wa (.wseq (.mk pa (.ctor .tuple [.mk ppa (.base (some pb,.object .pointer)),
        .mk vpa (.base (some vb,.loaded .integer))]))
        (.mk aa (.unseq [.mk pea (.pure (.mk pra () (.sym g))),
          .mk lea (.pure (.mk lpa () (.val (.loaded (.specified (.integer n))))))]))
        (.mk ja (.wseq (.mk jpa (.base (none,.unit)))
          (.mk sta (.action (.mk .neg (.mk loc () (.store false
            (.mk ta () (.val (.ctype (.mk oa (.basic (.integer (.signed .int)))))))
            (.mk ptra () (.sym ptr)) sv .na))))) (.mk ra (.pure rv))))))))
      (.mk ua (.pure (.mk upa () (.val .unit))))) =>
    if ok : n = (if taken then c.reader.yes else c.reader.no).literal ∧ g.key = c.projection.global.name.key ∧
        g.key ≠ s.spine.condition.key ∧ g.key ≠ s.spine.guardSym.key ∧ ptr.key = pb.key ∧ pb.key ≠ vb.key ∧
        checkedLoaded c.projection.converter vb sv = true ∧ checkedLoaded c.projection.converter vb rv = true then
      some ⟨⟨sa,ba,wa,aa,pa,ppa,vpa,pea,pra,lea,lpa,ja,jpa,sta,ta,oa,ptra,ra,ua,upa,
        g,pb,vb,ptr,n,loc,sv,rv⟩, da, h.symm, ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,
        ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2⟩
    else none
  | _ => none

def armRoot (taken : Bool) : List Nat := [0,0,1,1,if taken then 0 else 1]

def storePath {c : ReaderContext} (taken : Bool) : List Nat :=
  if taken then c.reader.yesPath else c.reader.noPath

/-- The selected lift commits its signed slot with the real exclusion-tagged
write access. The arena has already computed the discarded assignment result. -/
def ArmCommit (addr value : Int) (before after : State) : Prop :=
  ∃ token : Nat,
    before.control = .commitMemory "Store" after.memory after.control ∧
    after.control = .interleave [(1, specified value, [])]
      [(0, .value .unit, [.annotations [⟨some token, [], true, addr, 4⟩], .excluded token])] ∧
    after.stack = before.stack

/-- End just after the chosen arm completes, before consuming the post-branch frame. -/
def SelectedPrefix.afterArm {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e)
    (base : Env) (m : Mem.Concrete.State) (id addr old : Int) : Dynamics.State :=
  {s.armEntry base m id addr old with control := .value .unit}

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
