module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Leaves.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open Core CoreAdapter

/-- Evidence at the virtual child, before the syntactic epilogue replaces
its result atoms with unit. Retain the real pure result and environment. -/
structure ReturnTaint (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (b : Body) (id : Nat) where
  entry : Taint.Env
  resultBinder : Sym
  payload : TypedProfile.Pure
  value : Taint.Value
  boundRead : entry resultBinder.key = some [id]
  registered : ∃ ann, s.source.expansion (p ++ [0,1]) = some (.mk ann (.pure payload))
  virtualEq : Taint.pureWith (expand (p ++ [0,1,0])) (n-4) [] entry payload = some value
  resultRead : value.atoms = [id]
  walkEq : Taint.walkWith s expand n p env b = some ⟨value.env,[],Taint.noDeps⟩

/-- Check the typed load and the actual substituted virtual `Erun` child.
The source argument and registered argument must both name the result
binder and the same typed converter. The pure evaluation uses the virtual
path (and therefore its own supplied inline/rename table), not the run
owner's path or the fallback save. Check the converter's local atom result,
not the result of replaying the whole return cut. -/
def checkReturnTaint (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (b : Body) (id : Nat) : Option (ReturnTaint s expand n p env b id) :=
  match n,b with
  | k+6, .mk _ (.sseq (.mk _ (.base (none,.unit)))
      (.mk _ (.sseq pat@(.mk _ (.base (some result,.loaded .integer)))
        (.mk _ (.bound load)) (.mk _ (.run _ _
          [.mk _ (.loaded .integer) (.call (.sym conv) [ty,.mk _ (.loaded .integer) (.sym arg)])]))))
      (.mk _ (.pure (.mk _ .unit (.val .unit))))) => do
    let q := p ++ [0,1]
    let ⟨entry,ex⟩ ← (s.source.expansion q).attach
    match shape : entry with
    | .mk ann (.pure payload@(.mk _ (.loaded .integer) (.call (.sym fn) [ty',.mk _ (.loaded .integer) (.sym arg')]))) => do
      if key : arg.key = result.key ∧ arg'.key = result.key ∧ fn.key = conv.key ∧
          intTypeExpr ty = true ∧ intTypeExpr ty' = true then
        let ⟨l,hl,la,ld⟩ ← checkGlobalLoad s expand (k+3) (p ++ [0,0,0]) env load id
        let e := Taint.bind l.env [id] pat
        let ⟨v,hv⟩ ← (Taint.pureWith (expand (p ++ [0,1,0])) (k+2) [] e payload).attach
        if h : v.atoms = [id] then
          have ve : Taint.pureWith (expand (p ++ [0,1,0])) (k+6-4) [] e payload = some v := by
            simpa using hv
          some ⟨e,result,payload,v,by subst pat; simp [e,Taint.bind,Taint.put],
            ⟨ann,by subst payload; exact ex.trans (congrArg some shape)⟩,ve,h,by
            simp only [q] at ex
            subst pat; subst payload
            simp [Taint.walkWith,Taint.pureWith,Taint.bind,Taint.append,Taint.noDeps,child,List.append_assoc,
              hl,la,ld,ex,shape,e] at hv ⊢
            simp [hv]⟩
        else none
      else none
    | _ => none
  | _,_ => none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
