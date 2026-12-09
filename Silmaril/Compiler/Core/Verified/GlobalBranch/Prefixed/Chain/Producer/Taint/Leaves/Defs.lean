module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open Core CoreAdapter

abbrev Expansions := Path → Path → TypedProfile.Pure → Option TypedProfile.Pure

/-- The typed lvalue binder receives the actual clean pointer contribution.
The read result names the emitted action at this occurrence, not a path ID
or a label. The complete post-load environment is retained. -/
def checkGlobalLoad (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (b : Body) (id : Nat) : Option {o : Taint.Output //
      Taint.walkWith s expand n p env b = some o ∧ o.atoms = [id] ∧ o.deps = Taint.noDeps} :=
  match n,b with
  | _+3, .mk _ (.wseq (.mk _ (.base (some ptr,.object .pointer)))
      (.mk _ (.pure (.mk _ (.object .pointer) (.sym global))))
      (.mk _ (.action (.mk .pos (.mk _ _ (.load
        (.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))))
        (.mk _ (.object .pointer) (.sym ref)) .na)))))) =>
    if h : ref.key = ptr.key ∧ ptr.key ≠ global.key ∧ env global.key = some [] ∧ s.source.leaf (child p 1) = some id then
      some ⟨⟨Taint.put env ptr [],[id],Taint.noDeps⟩,by
        simp [Taint.walkWith,Taint.pureWith,Taint.bind,Taint.put,Taint.append,Taint.noDeps,cartesian,h.1,h.2.2.1,h.2.2.2],rfl,rfl⟩
    else none
  | _,_ => none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
