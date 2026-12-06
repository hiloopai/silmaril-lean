module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Store.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics

open BodyRead.Wrapper in
def returnBody (ctl : BodyRead.Wrapper.Control) (l : EE) : EE :=
  let a := ctl.ann
  .mk a.epilogueSeq (.sseq (discard a.epilogueDiscard)
    (.mk a.resultSeq (.sseq ctl.resultPattern (.mk a.bound (.bound l)) (ctl.transfer () ())))
    (ctl.epilogue ()))

structure SelectedReturn {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e) where
  ctl : BodyRead.Wrapper.Control
  inner : EE
  load : BodyRead.Load
  parses : parseLoad inner = some load
  actual : returnBody ctl inner = s.spine.ret
  save : ctl.save () = s.spine.save
  truthNoSave : savesCases s.spine.truth.branches = []
  afterPat : s.spine.afterBranchPat = BodyRead.Wrapper.discard (match s.spine.afterBranchPat with | .mk a _ => a)
  resultKey : ctl.argument.key = ctl.result.key
  labelKey : ctl.runLabel.key = ctl.saveLabel.key
  savedKey : ctl.returned.key = ctl.saved.key
  converterKey : ctl.converter.key = c.projection.converter.key
  pointerKey : load.pointer.key = load.binder.key
  globalKey : load.globalRef.key = c.projection.global.name.key
  site : sites 128 [0,1,0,0,0] inner = some [(c.reader.resultPath,.pos,.load .na)]

def selectReturn {c : ReaderContext} {e : Erased c} (s : SelectedPrefix e) : Option (SelectedReturn s) :=
  match hpat : s.spine.afterBranchPat, hret : s.spine.ret, hsave : s.spine.save with
  | .mk _ (.base (none,.unit)),
    .mk epiSeq (.sseq (.mk epiDiscard (.base (none,.unit)))
      (.mk resSeq (.sseq (.mk resPat (.base (some result,.loaded .integer))) (.mk bnd (.bound inner))
        (.mk transfer (.run () rlabel [.mk call () (.call (.sym conv)
          [.mk dest () (.val (.ctype (.mk destTy (.basic (.integer (.signed .int)))))), .mk argAnn () (.sym arg)])]))))
      (.mk epi (.pure (.mk unit () (.val .unit))))),
    .mk save (.save (slabel,.loaded .integer)
      [(saved, ((.loaded .integer, some (.mk savedTy (.basic (.integer (.signed .int))), .value)),
        .mk fallback () (.undef fallbackLoc .UB088_reached_end_of_function)))]
      (.mk savedBody (.pure (.mk savedValue () (.sym returned))))) =>
    match parse : parseLoad inner with
    | none => none
    | some load =>
      if h : arg.key = result.key ∧ rlabel.key = slabel.key ∧ returned.key = saved.key ∧
          conv.key = c.projection.converter.key ∧ load.pointer.key = load.binder.key ∧
          load.globalRef.key = c.projection.global.name.key ∧
          sites 128 [0,1,0,0,0] inner = some [(c.reader.resultPath,.pos,.load .na)] ∧
          (savesCases s.spine.truth.branches).isEmpty = true then
        let ctl : BodyRead.Wrapper.Control := ⟨⟨[],[],epiSeq,epiDiscard,resSeq,resPat,bnd,transfer,call,dest,destTy,
          argAnn,epi,unit,save,savedTy,fallback,savedBody,savedValue⟩, result,arg,conv,rlabel,slabel,saved,returned,fallbackLoc⟩
        some ⟨ctl,inner,load,parse,hret.symm,hsave.symm,List.isEmpty_iff.mp h.2.2.2.2.2.2.2,by rw [hpat]; rfl,
          h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
      else none
  | _, _, _ => none

/-- The exact positive action in the checked final read, before any conversion. -/
def finalAction (l : BodyRead.Load) : PolarizedAction Codec.wireModel Unit Unit Sym :=
  .mk .pos (.mk l.actionLoc () (.load (.mk l.ctypeAnn () (.val (.ctype (Mem.Concrete.intType l.objectAnn))))
    (.mk l.pointerAnn () (.sym l.pointer)) .na))

def definedReturn (value : Int) (m : Mem.Concrete.State) : State :=
  ⟨.halt (.defined (specified value)),[],m⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
