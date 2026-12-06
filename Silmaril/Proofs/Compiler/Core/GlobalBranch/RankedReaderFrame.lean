module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open CoreAdapter Continuation

theorem splitProof (body : Body) (f : Frame) (h : split body = some f) : body = f.body := by
  unfold split at h
  split at h
  · cases Option.some.inj h
    rfl
  · contradiction

theorem frameProof (s : Scope) (n : Nat) (p : Path) (f : Frame) (b : Bool) (g l r t : Nat)
    (h : Admitted s n p f b g l r t) (e : Eval) (tr : Order.Tree)
    (he : eval s (n+6) p f.body = some e) (ht : Order.resolve s (n+6) p f.body = some tr) :
    e.actions = [(g,true),(l,b),(r,!b),(t,true)] ∧
    tr.plan.ids = [g,l,r,t] ∧ tr.plan.po = [(r,t),(l,t),(g,t),(g,r),(g,l)] := by
  rcases h with ⟨⟨hc,xc,ocr,ic,pc⟩,⟨hx,xx,oxr,ix,px⟩,⟨hl,xl,olr,il,pl⟩,⟨hr,xr,orr,ir,pr⟩,
    ⟨htail,xt,otr,it,pt⟩,⟨hs,xs,osr,is,ps⟩,hcond⟩
  simp only [Frame.body, eval, child, List.append_assoc,List.cons_append,List.nil_append,
    hc,hx,hl,hr,htail,hs,hcond, Option.bind_eq_bind,Option.bind_some, List.map_cons,List.map_nil,
    Eval.seq,Eval.branch,Eval.guard,List.append_nil,
    Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,Bool.not_false] at he
  constructor
  · simpa [Option.pure_def] using congrArg (Option.map Eval.actions) he.symm
  · simp only [Frame.body,Order.resolve,child,List.append_assoc,List.cons_append,List.nil_append,
      ocr,oxr,olr,orr,otr,osr,Option.bind_eq_bind,Option.pure_def,Option.bind_some,Option.bind_eq_some_iff] at ht
    obtain ⟨start,hstart,_,_,_,_,eq⟩ := ht
    obtain ⟨branch,hbranch,_,_,_,_,startEq⟩ := hstart
    obtain ⟨tests,htests,_,_,_,_,branchEq⟩ := hbranch
    obtain ⟨_,_,_,_,testEq⟩ := htests
    cases Option.some.inj testEq
    cases Option.some.inj branchEq
    cases Option.some.inj startEq
    cases Option.some.inj eq
    simp [Order.Tree.plan,ic,pc,ix,px,il,pl,ir,pr,it,pt,is,ps,cartesian]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
