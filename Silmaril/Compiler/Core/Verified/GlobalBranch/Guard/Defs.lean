module

public import Silmaril.Compiler.Core.Verified.ConvInt.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Defs
public import Silmaril.Cerberus.Core.Interleave.Defs
public import Silmaril.Cerberus.Core.SeqReach.Defs
public import Silmaril.Cerberus.Mem.IntSlots.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics
open Core.PureEval (Eval)

abbrev Evals (file : Program) (tags : Mem.Concrete.Tags) (env : Env) (e : PE) (v : Val) :=
  Eval file tags env (.inl e) (.inl v)

def specified (z : Int) : Val := .loaded (.specified (.integer z))

def signedCall (ci binder : Sym) : PE → Bool
  | .mk _ () (.call (.sym f) [.mk _ () (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))),
      .mk _ () (.sym z)]) => f.key == ci.key && z.key == binder.key
  | _ => false

def loadedBit (n : Int) : PE → Bool
  | .mk _ () (.ctor .specified [.mk _ () (.val (.object (.integer z)))]) => z == n
  | _ => false

def eqTail (ci l r : Sym) : PE → Bool
  | .mk _ () (.if_ (.mk _ () (.op .eq a b)) yes no) =>
    signedCall ci l a && signedCall ci r b && loadedBit 1 yes && loadedBit 0 no
  | _ => false

def eqCase (ci l r : Sym) : PE → Bool
  | .mk _ () (.case_ (.mk _ () (.ctor .tuple [.mk _ () (.sym lref), .mk _ () (.sym rref)]))
      [(.mk _ (.ctor .tuple [.mk _ (.ctor .specified [.mk _ (.base (some x, .object .integer))]),
          .mk _ (.ctor .specified [.mk _ (.base (some y, .object .integer))])]), body),
       (.mk _ (.base (none, .tuple [.loaded .integer, .loaded .integer])),
        .mk _ () (.val (.loaded (.unspecified (.mk _ (.basic (.integer (.signed .int))))))))]) =>
      lref.key == l.key && rref.key == r.key && x.key != y.key && eqTail ci x y body
  | _ => false

def truthValue (binder : Sym) : PE → Bool
  | .mk _ () (.if_ (.mk _ () (.not (.mk _ () (.op .eq (.mk _ () (.sym ref))
      (.mk _ () (.val (.object (.integer 1)))))))) (.mk _ () (.val .true)) (.mk _ () (.val .false))) =>
    ref.key == binder.key
  | _ => false

structure PairStage (ci : Sym) where
  sequenceAnn : List Annot
  arenaAnn : List Annot
  binding : Pattern Sym
  left : EE
  right : EE
  pureAnn : List Annot
  tail : PE
  lhs : Sym
  rhs : Sym
  tailOK : eqCase ci lhs rhs tail = true
  matchPair : ∀ u v, matchPattern binding (.tuple [u,v]) = some [(lhs,u),(rhs,v)]
  distinct : rhs.key ≠ lhs.key

def PairStage.body {ci : Sym} (s : PairStage ci) : EE :=
  .mk s.sequenceAnn (.wseq s.binding (.mk s.arenaAnn (.unseq [s.left,s.right]))
    (.mk s.pureAnn (.pure s.tail)))

def pair (ci : Sym) : EE → Option (PairStage ci)
  | .mk a (.wseq (.mk patAnn (.ctor .tuple [.mk pa (.base (some l, .loaded .integer)),
      .mk pb (.base (some r, .loaded .integer))])) (.mk arenaAnn (.unseq [x,y])) (.mk pureAnn (.pure p))) =>
    if h : eqCase ci l r p = true then
      if ne : r.key ≠ l.key then
        some ⟨a, arenaAnn, .mk patAnn (.ctor .tuple [.mk pa (.base (some l, .loaded .integer)),
          .mk pb (.base (some r, .loaded .integer))]), x, y, pureAnn, p, l, r, h, fun _ _ => rfl, ne⟩
      else none
    else none
  | _ => none

theorem pair_body {ci : Sym} {e : EE} {s : PairStage ci} (selected : pair ci e = some s) : s.body = e := by
  unfold pair at selected
  split at selected
  · split at selected
    · split at selected
      · cases selected; rfl
      · cases selected
    · cases selected
  · cases selected

structure TruthStage where
  ann : List Annot
  refAnn : List Annot
  ref : Sym
  binder : Sym
  branches : List (Pattern Sym × EE)
  pureAnn : List Annot
  tail : PE
  tailOK : truthValue binder tail = true
  selects : ∀ z, selectCase (specified z) branches =
    some ([(binder, .object (.integer z))], .mk pureAnn (.pure tail))

def TruthStage.body (s : TruthStage) : EE :=
  .mk s.ann (.case_ (.mk s.refAnn () (.sym s.ref)) s.branches)

def truthCase (condition : Sym) : EE → Option TruthStage
  | .mk a (.case_ (.mk ra () (.sym ref))
      [(.mk sa (.ctor .specified [.mk za (.base (some z, .object .integer))]),
        .mk pa (.pure p)), (.mk ua (.ctor .unspecified [.mk ca (.base (none, .ctype))]),
        .mk da (.nd [.mk y (.pure (.mk ya () (.val .true))), .mk n (.pure (.mk na () (.val .false)))]))]) =>
    if ref.key == condition.key then
      if ok : truthValue z p = true then
        some ⟨a, ra, ref, z, [(.mk sa (.ctor .specified [.mk za (.base (some z, .object .integer))]),
          .mk pa (.pure p)), (.mk ua (.ctor .unspecified [.mk ca (.base (none, .ctype))]),
          .mk da (.nd [.mk y (.pure (.mk ya () (.val .true))), .mk n (.pure (.mk na () (.val .false)))]))],
          pa, p, ok, fun _ => rfl⟩
      else none
    else none
  | _ => none

theorem truth_body {cond : Sym} {e : EE} {s : TruthStage} (selected : truthCase cond e = some s) :
    s.body = e := by
  unfold truthCase at selected
  split at selected
  · split at selected
    · split at selected
      · cases selected; rfl
      · cases selected
    · cases selected
  · cases selected

/-- The positive signed load operand as an unsequenced task. No standalone
procedure frame is inserted; action and pure diagnostics occur in the task. -/
def loadTaskExpr (s : BodyRead.Load) : EE :=
  .mk s.bodyAnn (.wseq s.pattern (.mk s.pureAnn (.pure (.mk s.globalAnn () (.sym s.globalRef))))
    (.mk s.loadAnn (.action (.mk .pos (.mk s.actionLoc ()
      (.load (.mk s.ctypeAnn () (.val (.ctype (Mem.Concrete.intType s.objectAnn))))
        (.mk s.pointerAnn () (.sym s.pointer)) .na))))))

def parseLoad : EE → Option BodyRead.Load
  | .mk ann (.wseq (.mk pa (.base (some bind, .object .pointer)))
      (.mk ea (.pure (.mk ga () (.sym g))))
      (.mk aa (.action (.mk .pos (.mk al () (.load
        (.mk ta () (.val (.ctype (.mk ca (.basic (.integer (.signed .int)))))))
        (.mk sa () (.sym ptr)) .na)))))) =>
    some ⟨al, none, ann, pa, ea, ga, aa, g, bind, al, ta, ca, sa, ptr⟩
  | _ => none

def loadFocused (s : BodyRead.Load) (m : Mem.Concrete.State) : Mem.Concrete.State :=
  SeqReach.focusMemory s.loadAnn (SeqReach.focusMemory s.pureAnn m)

structure SelectedLoad {ci : Sym} (s : PairStage ci) (global : Sym) where
  load : BodyRead.Load
  operand : parseLoad s.left = some load
  literal : Int
  effectAnn : List Annot
  pureAnn : List Annot
  right_eq : s.right = Interleave.literal effectAnn pureAnn (.loaded (.specified (.integer literal)))
  pointerKey : load.pointer.key = load.binder.key
  globalKey : load.globalRef.key = global.key

def selectLoad {ci : Sym} (s : PairStage ci) (global : Sym) : Option (SelectedLoad s global) :=
  match hl : parseLoad s.left with
  | none => none
  | some load =>
    if h : load.pointer.key = load.binder.key ∧ load.globalRef.key = global.key then
      match hr : s.right with
      | .mk ea (.pure (.mk pa () (.val (.loaded (.specified (.integer z)))))) =>
        some ⟨load, hl, z, ea, pa, hr, h.1, h.2⟩
      | _ => none
    else none

structure Prefix {ci global : Sym} {inner : PairStage ci} (load : SelectedLoad inner global) where
  outer : PairStage ci
  left_eq : outer.left = inner.body
  zeroEffectAnn : List Annot
  zeroPureAnn : List Annot
  right_eq : outer.right = Interleave.literal zeroEffectAnn zeroPureAnn (.loaded (.specified (.integer 0)))
  truth : TruthStage
  condition : Sym
  conditionKey : truth.ref.key = condition.key
  guardSym : Sym
  guardRef : Sym
  guardKey : guardRef.key = guardSym.key
  yes : EE
  no : EE
  ret : EE
  save : EE
  procedureAnn : List Annot
  procedurePat : Pattern Sym
  afterBranchAnn : List Annot
  afterBranchPat : Pattern Sym
  conditionSeqAnn : List Annot
  conditionPatAnn : List Annot
  boundAnn : List Annot
  testSeqAnn : List Annot
  testPatAnn : List Annot
  branchAnn : List Annot
  guardAnn : List Annot

def Prefix.conditionPat {ci global : Sym} {inner : PairStage ci} {load : SelectedLoad inner global}
    (p : Prefix load) : Pattern Sym := .mk p.conditionPatAnn (.base (some p.condition, .loaded .integer))

def Prefix.testPat {ci global : Sym} {inner : PairStage ci} {load : SelectedLoad inner global}
    (p : Prefix load) : Pattern Sym := .mk p.testPatAnn (.base (some p.guardSym, .boolean))

def Prefix.testBody {ci global : Sym} {inner : PairStage ci} {load : SelectedLoad inner global}
    (p : Prefix load) : EE := .mk p.branchAnn (.if_ (.mk p.guardAnn () (.sym p.guardRef)) p.yes p.no)

def Prefix.testSeq {ci global : Sym} {inner : PairStage ci} {load : SelectedLoad inner global}
    (p : Prefix load) : EE := .mk p.testSeqAnn (.sseq p.testPat p.truth.body p.testBody)

def Prefix.conditionSeq {ci global : Sym} {inner : PairStage ci} {load : SelectedLoad inner global}
    (p : Prefix load) : EE := .mk p.conditionSeqAnn (.sseq p.conditionPat
      (.mk p.boundAnn (.bound p.outer.body)) p.testSeq)

def Prefix.body {ci global : Sym} {inner : PairStage ci} {load : SelectedLoad inner global}
    (p : Prefix load) : EE := .mk p.procedureAnn (.sseq p.procedurePat
      (.mk p.afterBranchAnn (.sseq p.afterBranchPat p.conditionSeq p.ret)) p.save)

def Prefix.armSites {ci global : Sym} {inner : PairStage ci} {load : SelectedLoad inner global}
    (p : Prefix load) (taken : Bool) : Option (List SourceRow) :=
  sites 128 [0,0,1,1,if taken then 0 else 1] (if taken then p.yes else p.no)

/-- Parse the actual erased entry, retaining the equation to the body rather
than merely checking that some reconstructed prefix would have these effects. -/
structure SelectedPrefix {c : ReaderContext} (e : Erased c) where
  inner : PairStage c.reader.integerConverter
  load : SelectedLoad inner c.projection.global.name
  spine : Prefix load
  actual : spine.body = e.body
  comparison : load.literal = c.reader.compare
  guardSite : sites 128 [0,0,0,0,0,0,0,0] inner.left = some [(c.reader.guardPath, .pos, .load .na)]
  yesSite : spine.armSites true = some [(c.reader.yesPath, .neg, .store .na)]
  noSite : spine.armSites false = some [(c.reader.noPath, .neg, .store .na)]

/-- The exact arm-entry state, retaining the original post-branch and saved
return continuations. The selected arm has not yet performed an action. -/
def SelectedPrefix.armEntry {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e)
    (base : Env) (m : Mem.Concrete.State) (id addr value : Int) : State :=
  let p := s.spine
  let env := extendEnv [(c.projection.global.name, .object (.pointer (.allocated id addr)))] base
  let taken := value == c.reader.compare
  let env₁ := extendEnv [(p.condition, specified (if taken then 0 else 1))] env
  let env₂ := extendEnv [(p.guardSym, Dynamics.boolean taken)] env₁
  let k := [.strongBind p.afterBranchPat p.ret env, .strongBind p.procedurePat p.save env,
    .procedureReturn (Map.ofList (saves e.body).reverse)]
  ⟨.effectExpr (if taken then p.yes else p.no) env₂, k, m⟩

def selectPrefix {c : ReaderContext} (e : Erased c) : Option (SelectedPrefix e) := do
  match hb : e.body with
  | .mk a (.sseq ap (.mk b (.sseq bp (.mk ca (.sseq (.mk cpa (.base (some condition, .loaded .integer)))
      (.mk ba (.bound o)) (.mk ta (.sseq (.mk tpa (.base (some guardSym, .boolean))) truth
        (.mk br (.if_ (.mk ga () (.sym guardRef)) yes no)))))) ret)) save) =>
    match ho : pair c.reader.integerConverter o with
    | none => none
    | some outer =>
      match hi : pair c.reader.integerConverter outer.left with
      | none => none
      | some inner =>
        let ready ← selectLoad inner c.projection.global.name
        match hz : outer.right with
        | .mk za (.pure (.mk zpa () (.val (.loaded (.specified (.integer 0)))))) =>
          match ht : truthCase condition truth with
          | none => none
          | some t =>
            if hk : t.ref.key = condition.key ∧ guardRef.key = guardSym.key ∧ ready.literal = c.reader.compare then
              let p : Prefix ready := ⟨outer, (pair_body hi).symm, za, zpa, hz, t, condition, hk.1,
                guardSym, guardRef, hk.2.1, yes, no, ret, save, a, ap, b, bp, ca, cpa, ba, ta, tpa, br, ga⟩
              if hs : sites 128 [0,0,0,0,0,0,0,0] inner.left = some [(c.reader.guardPath, .pos, .load .na)] ∧
                  p.armSites true = some [(c.reader.yesPath, .neg, .store .na)] ∧
                  p.armSites false = some [(c.reader.noPath, .neg, .store .na)] then
                some ⟨inner, ready, p, by
                  rw [hb]
                  simp only [p, Prefix.body, Prefix.conditionSeq, Prefix.conditionPat,
                    Prefix.testSeq, Prefix.testPat, Prefix.testBody, pair_body ho, truth_body ht],
                  hk.2.2, hs.1, hs.2.1, hs.2.2⟩
              else none
            else none
        | _ => none
  | _ => none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
