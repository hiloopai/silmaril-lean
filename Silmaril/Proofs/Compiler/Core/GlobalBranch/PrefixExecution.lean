module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics Core.MemoryTrace Core.MemoryTrace.IntSlot
open Mem.Concrete hiding State

private def storeExpr (a b c d e ann : List Annot) (loc : Loc) (g : Sym) (z : Int) : EE :=
  .mk a (.bound (.mk b (.action (.mk .pos (.mk loc () (.store false
    (.mk c () (.val (.ctype (Mem.Concrete.intType ann)))) (.mk d () (.sym g))
    (.mk e () (.val (.loaded (.specified (.integer z))))) .na))))))

private theorem storeErased {body : Body} {raw : EE} {global : Sym} {z : Int} {budget : Nat}
    (checked : storeValue global body = some z) (erased : erase budget body = some raw) :
    ∃ a b c d e ann loc g, g.key = global.key ∧ IntRange z ∧ raw = storeExpr a b c d e ann loc g z := by
  unfold storeValue at checked
  split at checked
  · rename_i a b loc c ann d g e value
    split at checked
    · rename_i h
      obtain rfl := Option.some.inj checked
      refine ⟨a,b,c,d,e,ann,loc,g,h.1,h.2,?_⟩
      rcases budget with _ | _ | _ | budget
      · contradiction
      · contradiction
      · contradiction
      · exact (Option.some.inj erased).symm
    · contradiction
  · contradiction

private theorem storeLink {file : Program} {labels : Labels} {m : Mem.Concrete.State} {old id addr value : Int}
    (a b c d e ann : List Annot) (loc : Loc) (g : Sym) (env : Env) (k : List Frame)
    (lookup : env.lookup g = some (.object (.pointer (.allocated id addr))))
    (bounds : IntRange value) (init : InitializedInt.Holds m id addr old) :
    ∃ mid, LinkedStep file labels id addr (.write value bounds) old
      ⟨.effectExpr (storeExpr a b c d e ann loc g value) env,k,m⟩ ⟨.value .unit,k,mid⟩ ∧
      InitializedInt.Holds mid id addr value := by
  let op : Op := .write value bounds
  let focused := SeqReach.focusMemory b m
  have focusedInit : InitializedInt.Holds focused id addr old := by
    unfold focused
    rw [SeqReach.focusMemory_shape]
    exact init.location _
  obtain ⟨mid,step,held⟩ := Op.step (file := file) (labels := labels) op ann (.bound :: k) focusedInit
  refine ⟨mid,⟨_,_,?_,.primitive focusedInit step held,?_⟩,held⟩
  · let ty : Val := .ctype (Mem.Concrete.intType ann)
    let ptr : Val := .object (.pointer (.allocated id addr))
    let z : Val := .loaded (.specified (.integer value))
    let t : PE := .mk c () (.val (.ctype (Mem.Concrete.intType ann)))
    let p : PE := .mk d () (.sym g)
    let v : PE := .mk e () (.val (.loaded (.specified (.integer value))))
    let code := Prim.memory .store
    let bound := Frame.bound :: k
    let kt := Frame.arguments code [] [p,v] env :: bound
    let kp := Frame.arguments code [ty] [v] env :: bound
    let kv := Frame.arguments code [ty,ptr] [] env :: bound
    let action : EE := .mk b (.action (.mk .pos (.mk loc () (.store false t p v .na))))
    have plainE (e : EE) : Interleave.Plain (.effectExpr e env) :=
      ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
    have plainP (e : PE) : Interleave.Plain (.pureExpr e env) :=
      ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
    have plainV (x : Val) : Interleave.Plain (.value x) :=
      ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
    refine .head (t := ⟨.effectExpr action env,bound,m⟩) (ev := none) (.next ?_ (plainE _)) ?_
    · simp [storeExpr,action,t,p,v,bound,requestAux.eq_def,awaitsScheduling]
    have enterArgs : Local file labels false ⟨.effectExpr action env,bound,m⟩ []
        ⟨.pureExpr t env,kt,focused⟩ := by
      apply Guard.localFocus file labels b (plainP _)
      simp [action,bound,kt,code,requestAux.eq_def,awaitsScheduling,arguments,SeqReach.focusMemory]
      rfl
    refine enterArgs.trans ?_
    refine .head (t := ⟨.value ty,kt,focused⟩) (ev := none) (.next ?_ (plainV _)) ?_
    · simp [t,ty,requestAux.eq_def,awaitsScheduling,runtimeValue]
    refine .head (t := ⟨.pureExpr p env,kp,focused⟩) (ev := none) (.next ?_ (plainP _)) ?_
    · simp [kt,kp,requestAux.eq_def,awaitsScheduling]
    refine .head (t := ⟨.value ptr,kp,focused⟩) (ev := none) (.next ?_ (plainV _)) ?_
    · simp [p,ptr,requestAux.eq_def,awaitsScheduling,lookup]
    refine .head (t := ⟨.pureExpr v env,kv,focused⟩) (ev := none) (.next ?_ (plainP _)) ?_
    · simp [kp,kv,requestAux.eq_def,awaitsScheduling]
    refine .head (t := ⟨.value z,kv,focused⟩) (ev := none) (.next ?_ (plainV _)) ?_
    · simp [v,z,requestAux.eq_def,awaitsScheduling,runtimeValue,runtimeLoaded,runtimeObject]
    refine .single (.next ?_ ?_)
    · simp [Op.ready,kv,bound,code,ty,ptr,z,requestAux.eq_def,awaitsScheduling]
    · exact ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
  · refine .single (.next ?_ ?_)
    · simp [Op.returned,requestAux.eq_def,awaitsScheduling]
    · exact ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩

theorem storeFitsProof {body : Body} {raw : EE} {global : Sym} {value : Int} {budget : Nat}
    (checked : storeValue global body = some value) (erased : erase budget body = some raw) : IntRange value := by
  obtain ⟨_,_,_,_,_,_,_,_,_,fits,_⟩ := storeErased checked erased
  exact fits

theorem typedStoreProof {file : Program} {labels : Labels} {m : Mem.Concrete.State} {old id addr value : Int}
    {global : Sym} {body : Body} {raw : EE} {budget : Nat} {env : Env} {k : List Frame}
    (checked : storeValue global body = some value) (erased : erase budget body = some raw)
    (lookup : env.lookup global = some (.object (.pointer (.allocated id addr))))
    (init : InitializedInt.Holds m id addr old) :
    ∃ mid, ∃ fits : IntRange value,
      LinkedStep file labels id addr (.write value fits) old
        ⟨.effectExpr raw env,k,m⟩ ⟨.value .unit,k,mid⟩ ∧ InitializedInt.Holds mid id addr value := by
  obtain ⟨a,b,c,d,e,ann,loc,g,key,fits,rawEq⟩ := storeErased checked erased
  have found : env.lookup g = some (.object (.pointer (.allocated id addr))) := by
    change Finmap.lookup g.key env = _
    rw [key]
    exact lookup
  obtain ⟨mid,link,held⟩ := storeLink (file := file) (labels := labels) a b c d e ann loc g env k found fits init
  exact ⟨mid,fits,by rwa [rawEq],held⟩

variable {p : TypedProfile.FileProjection}

theorem linkPrefixProof (q : Selected p) {file : Program} {labels : Labels} {env : Env}
    {m : Mem.Concrete.State} {id addr old : Int}
    (lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))))
    (init : InitializedInt.Holds m id addr old) :
    ∃ mid, ∃ fits : IntRange q.value,
      LinkedStep file labels id addr (.write q.value fits) old
        ⟨.effectExpr q.node.rawLeft env,.strongBind q.node.pat q.node.rawRight env :: q.stack,m⟩
        ⟨.value .unit,.strongBind q.node.pat q.node.rawRight env :: q.stack,mid⟩ ∧
      InitializedInt.Holds mid id addr q.value := by
  exact typedStoreProof q.store q.node.leftErased lookup init

theorem executeProof (q : Selected p) {file : Program} {labels : Labels} {env : Env}
    {m : Mem.Concrete.State} {id addr old : Int}
    (lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))))
    (init : InitializedInt.Holds m id addr old) :
    ∃ mid, ∃ fits : IntRange q.value,
      RoutedPlan file labels id addr (q.entry env m) old [.write q.value fits] (q.suffixEntry env mid) ∧
      InitializedInt.Holds mid id addr q.value := by
  obtain ⟨mid,fits,link,held⟩ := linkPrefixProof (file := file) (labels := labels) q lookup init
  exact ⟨mid,fits,q.handoff fits init held link,held⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed
