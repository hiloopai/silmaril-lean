module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Reader.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open Core CoreAdapter Continuation ActionCache

private theorem ifVisits (s : Scope) (n : Nat) (p : Path) (a : List Annot)
    (q : TypedProfile.Pure) (l r : Body) (xs : List Visit)
    (h : visits s (n+1) p (.mk a (.if_ q l r)) = some xs) :
    (⟨n,child p 0,l⟩ : Visit) ∈ xs ∧ (⟨n,child p 1,r⟩ : Visit) ∈ xs := by
  simp only [visits,children,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,List.mapM_cons,List.mapM_nil] at h
  obtain ⟨_,⟨_,hl,_,⟨_,hr,eq₁⟩,eq₂⟩,eq₃⟩ := h
  cases Option.some.inj eq₁
  cases Option.some.inj eq₂
  cases Option.some.inj eq₃
  exact ⟨by simp [visits_root hl],by simp [visits_root hr]⟩

theorem armVisitsProof (s : Scope) (n : Nat) (p : Path) (f : Frame) (xs : List Visit)
    (h : visits s (n+6) p f.body = some xs) :
    (⟨n+1,p ++ [0,0,1,1,0],f.yes⟩ : Visit) ∈ xs ∧
    (⟨n+1,p ++ [0,0,1,1,1],f.no⟩ : Visit) ∈ xs := by
  unfold Frame.body at h
  obtain ⟨_,_,ha,_,rfl⟩ := visits_strong s _ _ _ _ _ _ _ h
  obtain ⟨_,_,hb,_,rfl⟩ := visits_strong s _ _ _ _ _ _ _ ha
  obtain ⟨_,_,_,hc,rfl⟩ := visits_strong s _ _ _ _ _ _ _ hb
  obtain ⟨_,_,_,hd,rfl⟩ := visits_strong s _ _ _ _ _ _ _ hc
  obtain ⟨l,r⟩ := ifVisits s _ _ _ _ _ _ _ hd
  simp only [child,List.append_assoc,List.cons_append,List.nil_append] at l r
  simp [l,r]

theorem taintFrameProof (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path) (e : Taint.Env)
    (f : Frame) (g l r : Nat) (c : TaintCuts s expand n p e f g)
    (lid : s.ids (p ++ [0,0,1,1,0]) = some [l]) (rid : s.ids (p ++ [0,0,1,1,1]) = some [r])
    (out : Taint.Output) (h : Taint.walkWith s expand (n+6) p e f.body = some out) :
    out.deps.ctrl = [(g,r),(g,l)] := by
  have cond := c.cond
  dsimp only at cond
  simp only [Frame.body,Taint.walkWith,child,List.append_assoc,List.cons_append,List.nil_append,
    c.cmpEq,c.testEq,cond,c.yesEq,c.noEq,lid,rid,c.retEq,c.saveEq,Option.bind_eq_bind,Option.pure_def,
    Option.bind_some] at h
  cases Option.some.inj h
  simp [Taint.append,c.quiet.1,c.quiet.2.1,c.quiet.2.2.1,c.quiet.2.2.2.1,c.quiet.2.2.2.2.1,
    c.quiet.2.2.2.2.2,cartesian]

theorem memoryFrameProof (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path) (e : Taint.Env)
    (f : Frame) (g : Nat) (c : TaintCuts s expand n p e f g) (clean : c.MemoryClean)
    (out : Taint.Output) (h : Taint.walkWith s expand (n+6) p e f.body = some out) :
    out.deps.addr = [] ∧ out.deps.data = [] := by
  have cond := c.cond
  dsimp only at cond
  cases hl : s.ids (p ++ [0,0,1,1,0]) <;> cases hr : s.ids (p ++ [0,0,1,1,1]) <;>
    simp only [Frame.body,Taint.walkWith,child,List.append_assoc,List.cons_append,List.nil_append,
      c.cmpEq,c.testEq,cond,c.yesEq,c.noEq,hl,hr,c.retEq,c.saveEq,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some,Option.bind_none,reduceCtorEq] at h
  cases Option.some.inj h
  have cmp := clean c.cmp (by simp)
  have test := clean c.test (by simp)
  have yes := clean c.yes (by simp)
  have no := clean c.no (by simp)
  have ret := clean c.ret (by simp)
  have save := clean c.save (by simp)
  simp [Taint.append,cmp,test,yes,no,ret,save]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
