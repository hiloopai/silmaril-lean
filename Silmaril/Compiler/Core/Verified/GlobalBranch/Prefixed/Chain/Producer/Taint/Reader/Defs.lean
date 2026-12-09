module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Return.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Comparison.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open Core CoreAdapter

/-- Unmasked local transitions, in the actual taint environment order.
Only comparison and truth outputs must carry the guard atom; address and
data candidates and all environment updates remain the interpreter's own.
No whole reader controls or cached arm IDs are accepted as inputs. -/
structure TaintCuts (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (f : Frame) (g : Nat) where
  cmp : Taint.Output
  test : Taint.Output
  yes : Taint.Output
  no : Taint.Output
  ret : Taint.Output
  save : Taint.Output
  cmpEq : Taint.walkWith s expand (n+3) (p ++ [0,0,0]) env f.cmp = some cmp
  testEq : Taint.walkWith s expand (n+2) (p ++ [0,0,1,0]) (Taint.bind cmp.env cmp.atoms f.branchPat) f.test = some test
  yesEq : Taint.walkWith s expand (n+1) (p ++ [0,0,1,1,0]) (Taint.bind test.env test.atoms f.testPat) f.yes = some yes
  noEq : Taint.walkWith s expand (n+1) (p ++ [0,0,1,1,1]) yes.env f.no = some no
  retEq : Taint.walkWith s expand (n+4) (p ++ [0,1])
    (Taint.bind no.env (Taint.union yes.atoms no.atoms) f.startPat) f.ret = some ret
  saveEq : Taint.walkWith s expand (n+5) (p ++ [1]) (Taint.bind ret.env ret.atoms f.wrapPat) f.save = some save
  cmpRead : cmp.atoms = [g]
  testRead : test.atoms = [g]
  cond : let e := Taint.bind test.env test.atoms f.testPat
    Taint.pureWith (expand (p ++ [0,0,1,1])) (n+1) [] e f.condition = some ⟨e,[g]⟩
  quiet : cmp.deps.ctrl = [] ∧ test.deps.ctrl = [] ∧ yes.deps.ctrl = [] ∧ no.deps.ctrl = [] ∧
    ret.deps.ctrl = [] ∧ save.deps.ctrl = []

/-- The registered fallback substitutes an undefined value into a pure
saved body. Recognize that actual expansion and derive the taint result
without testing its control candidates. Fuel covers save, pure, and undef. -/
def checkUndefSave (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (b : Body) : Option (PLift
      (Taint.walkWith s expand n p env b = some ⟨env,[],Taint.noDeps⟩)) :=
  match n, b with
  | _+3, .mk _ (.save _ _ _) => do
    let ⟨body,he⟩ ← (s.source.expansion p).attach
    match hs : body with
    | .mk _ (.pure (.mk _ _ (.undef _ _))) =>
      some ⟨by simp [Taint.walkWith,Taint.pureWith,he,hs]⟩
    | _ => none
  | _, _ => none

/-- Use the registered fallback proof when available, preserving the
local replay check for other save bodies. -/
def checkSave (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (b : Body) : Option {o : Taint.Output //
      Taint.walkWith s expand n p env b = some o ∧ o.deps.ctrl = []} :=
  match checkUndefSave s expand n p env b with
  | some ⟨h⟩ => some ⟨⟨env,[],Taint.noDeps⟩,h,rfl⟩
  | none => do
    let ⟨o,h⟩ ← (Taint.walkWith s expand n p env b).attach
    if q : o.deps.ctrl = [] then return ⟨o,h,q⟩ else none

/-- Recognize the pinned truth conversion and read the actual incoming
atom and silent-child cache entries. The pure alternatives and binder
write give the exact result without a replay of the truth subwalk. -/
def checkTruthTaint (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (body : Body) (g : Nat) : Option {o : Taint.Output //
      Taint.walkWith s expand n p env body = some o ∧ o.atoms = [g] ∧ o.deps = Taint.noDeps} :=
  match n,body with
  | _+6, .mk _ (.case_ (.mk _ (.loaded .integer) (.sym x))
      [(.mk _ (.ctor .specified [.mk _ (.base (some b,.object .integer))]),
        .mk _ (.pure (.mk _ .boolean (.if_
          (.mk _ .boolean (.not (.mk _ .boolean (.op .eq
            (.mk _ (.object .integer) (.sym ref)) (.mk _ (.object .integer) (.val (.object (.integer 1))))))))
          (.mk _ .boolean (.val .true)) (.mk _ .boolean (.val .false)))))),
       (.mk _ (.ctor .unspecified [.mk _ (.base (none,.ctype))]),
        .mk _ (.nd [.mk _ (.pure (.mk _ .boolean (.val .true))),.mk _ (.pure (.mk _ .boolean (.val .false)))]))]) =>
    if h : ref.key = b.key ∧ env x.key = some [g] ∧
        s.ids (child p 0) = some [] ∧ s.ids (child p 1) = some [] then
      some ⟨⟨Taint.put env b [g],[g],Taint.noDeps⟩,by
        simp [Taint.walkWith,Taint.pureWith,Taint.gather,Taint.values,Taint.bind,Taint.put,Taint.append,
          Taint.noDeps,Taint.union,cartesian,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,h.1,h.2.1,h.2.2.1,h.2.2.2],rfl,rfl⟩
    else none
  | _,_ => none

/-- A literal assignment reads a clean address and binds the whole clean
operand pair. Only the two conversion payloads are run through the real
pure inliner. Check their local atom/lookup obligations rather than any
returned dependencies. Both environments are the actual pure results. -/
def checkStoreArmTaint (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (body : Body) : Option {o : Taint.Output //
      Taint.walkWith s expand n p env body = some o ∧ o.deps = Taint.noDeps} :=
  match n,body with
  | k+6, .mk _ (.sseq (.mk _ (.base (none,.loaded .integer)))
      (.mk _ (.bound (.mk _ (.wseq
        pat@(.mk _ (.ctor .tuple [.mk _ (.base (some ptr,.object .pointer)),.mk _ (.base (some v,.loaded .integer))]))
        (.mk _ (.unseq [.mk _ (.pure (.mk _ (.object .pointer) (.sym g))),
          .mk _ (.pure (.mk _ (.loaded .integer) (.val (.loaded (.specified (.integer _))))))]))
        (.mk _ (.wseq (.mk _ (.base (none,.unit)))
          (.mk _ (.action (.mk .neg (.mk _ _ (.store false
            (.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))))
            (.mk _ (.object .pointer) (.sym ref))
            rhs@(.mk _ (.loaded .integer) (.call (.sym converter) [ty,.mk _ (.loaded .integer) (.sym value)])) .na)))))
          (.mk _ (.pure ret@(.mk _ (.loaded .integer) (.call (.sym retConv) [retTy,.mk _ (.loaded .integer) (.sym retVal)]))))))))))
      (.mk _ (.pure (.mk _ .unit (.val .unit))))) => do
    if links : ref.key = ptr.key ∧ value.key = v.key ∧ retVal.key = v.key ∧ retConv.key = converter.key ∧
        env g.key = some [] ∧ ptr.key ≠ v.key ∧ ptr.key ≠ g.key ∧ v.key ≠ g.key ∧
        intTypeExpr ty = true ∧ intTypeExpr retTy = true then
      let storePath := p ++ [0,0,1,0]
      let returnPath := p ++ [0,0,1,1]
      let bound := Taint.bind env [] pat
      let ⟨id,em⟩ ← (s.source.leaf storePath).attach
      let ⟨x,hx⟩ ← (Taint.pureWith (expand storePath) (k+1) [] bound rhs).attach
      let ⟨r,hr⟩ ← (Taint.pureWith (expand returnPath) (k+1) [] x.env ret).attach
      if clean : x.atoms = [] ∧ x.env ref.key = some [] ∧ r.env g.key = some [] then
        some ⟨⟨r.env,[],Taint.noDeps⟩,by
          simp only [storePath,returnPath,bound] at em hx hr
          subst pat; subst rhs; subst ret
          simp only [Taint.pureWith,Taint.bind,List.foldl_cons,List.foldl_nil,Option.bind_eq_bind,child,List.nil_append] at hx hr
          simp [Taint.walkWith,Taint.pureWith,Taint.gather,Taint.bind,Taint.append,Taint.noDeps,
            Taint.union,cartesian,child,List.append_assoc,links.2.2.2.2.1,em,hx,hr,clean.1,clean.2.1],rfl⟩
      else none
    else none
  | _,_ => none

/-- Prefer the structural truth proof; keep the supported replay for
other shapes. -/
def checkTest (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (body : Body) (g : Nat) : Option {o : Taint.Output //
      Taint.walkWith s expand n p env body = some o ∧ o.atoms = [g] ∧ o.deps.ctrl = []} :=
  match checkTruthTaint s expand n p env body g with
  | some ⟨o,h,a,d⟩ => some ⟨o,h,a,by simp [d,Taint.noDeps]⟩
  | none => do
    let ⟨o,h⟩ ← (Taint.walkWith s expand n p env body).attach
    if q : o.atoms = [g] ∧ o.deps.ctrl = [] then return ⟨o,h,q⟩ else none

/-- Prefer the structural store proof while keeping the supported replay
for other shapes or less specialized taint environments. -/
def checkArm (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (body : Body) : Option {o : Taint.Output //
      Taint.walkWith s expand n p env body = some o ∧ o.deps.ctrl = []} :=
  match checkStoreArmTaint s expand n p env body with
  | some ⟨o,h,d⟩ => some ⟨o,h,by simp [d,Taint.noDeps]⟩
  | none => do
    let ⟨o,h⟩ ← (Taint.walkWith s expand n p env body).attach
    if q : o.deps.ctrl = [] then return ⟨o,h,q⟩ else none

/-- Prefer the structural comparison proof; keep replay for other
supported shapes or pure tables. -/
def checkCmp (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (body : Body) (g : Nat) : Option {o : Taint.Output //
      Taint.walkWith s expand n p env body = some o ∧ o.atoms = [g] ∧ o.deps.ctrl = []} :=
  match checkComparisonTaint s expand n p env body g with
  | some ⟨o,h,a,d⟩ => some ⟨o,h,a,by simp [d,Taint.noDeps]⟩
  | none => do
    let ⟨o,h⟩ ← (Taint.walkWith s expand n p env body).attach
    if q : o.atoms = [g] ∧ o.deps.ctrl = [] then return ⟨o,h,q⟩ else none

/-- The branch condition must read the actual Boolean test binder. -/
def checkConditionRead (expand : Expansions) (n : Nat) (p : Path) (f : Frame) (t : Taint.Output)
    (g : Nat) (b : t.atoms = [g]) : Option (PLift (let e := Taint.bind t.env t.atoms f.testPat
        Taint.pureWith (expand (p ++ [0,0,1,1])) (n+1) [] e f.condition = some ⟨e,[g]⟩)) :=
    match f.testPat, f.condition with
    | .mk _ (.base (some x,.boolean)), .mk _ .boolean (.sym y) =>
      if h : y.key = x.key then some ⟨by simp [Taint.pureWith,Taint.bind,Taint.put,h,b]⟩ else none
    | _, _ => none

/-- Check the designated local subexpressions using the supplied
occurrence-specific expansions. `condition` must read the `test` binder,
not a supplied taint-atom expression. -/
def TaintCuts.check (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (f : Frame) (g : Nat) (resultId : Option Nat := none) : Option (TaintCuts s expand n p env f g) := do
  let ⟨c,hc,a,qc⟩ ← checkCmp s expand (n+3) (p ++ [0,0,0]) env f.cmp g
  let ⟨t,ht,b,qt⟩ ← checkTest s expand (n+2) (p ++ [0,0,1,0]) (Taint.bind c.env c.atoms f.branchPat) f.test g
  let e := Taint.bind t.env t.atoms f.testPat
  let ⟨l,hl,ql⟩ ← checkArm s expand (n+1) (p ++ [0,0,1,1,0]) e f.yes
  let ⟨r,hr,qr⟩ ← checkArm s expand (n+1) (p ++ [0,0,1,1,1]) l.env f.no
  let eRet := Taint.bind r.env (Taint.union l.atoms r.atoms) f.startPat
  let ⟨k,hk⟩ ← (resultId.bind fun id =>
    (checkReturnTaint s expand (n+4) (p ++ [0,1]) eRet f.ret id).map
      (fun h => ⟨⟨h.value.env,[],Taint.noDeps⟩,h.walkEq⟩)).orElse
        (fun _ => (Taint.walkWith s expand (n+4) (p ++ [0,1]) eRet f.ret).attach)
  let ⟨u,hu,qu⟩ ← checkSave s expand (n+5) (p ++ [1]) (Taint.bind k.env k.atoms f.wrapPat) f.save
  if h : k.deps.ctrl = [] then
    let ⟨cv⟩ ← checkConditionRead expand n p f t g b
    some ⟨c,t,l,r,k,u,hc,ht,hl,hr,hk,hu,a,b,cv,qc,qt,ql,qr,h,qu⟩
  else none

/-- Local memory-candidate checks on each cut. In particular the two arm
checks use different environments, and the return check includes the
virtual child reached through the registered save/run expansion. -/
def TaintCuts.MemoryClean {s expand n p env f g} (c : TaintCuts s expand n p env f g) : Prop :=
  ∀ o ∈ [c.cmp,c.test,c.yes,c.no,c.ret,c.save], o.deps.addr = [] ∧ o.deps.data = []

instance {s expand n p env f g} (c : TaintCuts s expand n p env f g) : Decidable c.MemoryClean := by
  unfold TaintCuts.MemoryClean
  infer_instance

/-- All six local taint proofs, without replay fallback or tests of their
returned dependency lists. Pure converter lookups/computations remain
explicit, as do UID, leaf, and child-cache bindings. -/
def TaintCuts.checkStructural (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (f : Frame) (g result : Nat) : Option {c : TaintCuts s expand n p env f g // c.MemoryClean} := do
  let ⟨c,hc,a,dc⟩ ← checkComparisonTaint s expand (n+3) (p ++ [0,0,0]) env f.cmp g
  let ⟨t,ht,b,dt⟩ ← checkTruthTaint s expand (n+2) (p ++ [0,0,1,0]) (Taint.bind c.env c.atoms f.branchPat) f.test g
  let ⟨cv⟩ ← checkConditionRead expand n p f t g b
  let ⟨l,hl,dl⟩ ← checkStoreArmTaint s expand (n+1) (p ++ [0,0,1,1,0]) (Taint.bind t.env t.atoms f.testPat) f.yes
  let ⟨r,hr,dr⟩ ← checkStoreArmTaint s expand (n+1) (p ++ [0,0,1,1,1]) l.env f.no
  let k ← checkReturnTaint s expand (n+4) (p ++ [0,1])
    (Taint.bind r.env (Taint.union l.atoms r.atoms) f.startPat) f.ret result
  let e := Taint.bind k.value.env [] f.wrapPat
  let ⟨hs⟩ ← checkUndefSave s expand (n+5) (p ++ [1]) e f.save
  let cuts : TaintCuts s expand n p env f g :=
    ⟨c,t,l,r,⟨k.value.env,[],Taint.noDeps⟩,⟨e,[],Taint.noDeps⟩,
      hc,ht,hl,hr,k.walkEq,hs,a,b,cv,by simp [dc,dt,dl,dr,Taint.noDeps]⟩
  return ⟨cuts,by simp [MemoryClean,cuts,dc,dt,dl,dr,Taint.noDeps]⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
