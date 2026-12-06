module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open Core CoreAdapter

abbrev Expansions := Path → Path → TypedProfile.Pure → Option TypedProfile.Pure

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

/-- Check the designated local subexpressions using the supplied
occurrence-specific expansions. `condition` must read the `test` binder,
not a supplied taint-atom expression. -/
def TaintCuts.check (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (env : Taint.Env) (f : Frame) (g : Nat) : Option (TaintCuts s expand n p env f g) := do
  let ⟨c,hc⟩ ← (Taint.walkWith s expand (n+3) (p ++ [0,0,0]) env f.cmp).attach
  let ⟨t,ht⟩ ← (Taint.walkWith s expand (n+2) (p ++ [0,0,1,0]) (Taint.bind c.env c.atoms f.branchPat) f.test).attach
  let e := Taint.bind t.env t.atoms f.testPat
  let ⟨l,hl⟩ ← (Taint.walkWith s expand (n+1) (p ++ [0,0,1,1,0]) e f.yes).attach
  let ⟨r,hr⟩ ← (Taint.walkWith s expand (n+1) (p ++ [0,0,1,1,1]) l.env f.no).attach
  let ⟨k,hk⟩ ← (Taint.walkWith s expand (n+4) (p ++ [0,1])
    (Taint.bind r.env (Taint.union l.atoms r.atoms) f.startPat) f.ret).attach
  let ⟨u,hu,qu⟩ ← checkSave s expand (n+5) (p ++ [1]) (Taint.bind k.env k.atoms f.wrapPat) f.save
  if a : c.atoms = [g] then
    if b : t.atoms = [g] then
      if h : c.deps.ctrl = [] ∧ t.deps.ctrl = [] ∧ l.deps.ctrl = [] ∧ r.deps.ctrl = [] ∧
          k.deps.ctrl = [] then
        let ⟨cv⟩ ← conditionRead expand n p f t g b
        some ⟨c,t,l,r,k,u,hc,ht,hl,hr,hk,hu,a,b,cv,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,qu⟩
      else none
    else none
  else none
where
  conditionRead expand n p f (t : Taint.Output) g (b : t.atoms = [g]) :
      Option (PLift (let e := Taint.bind t.env t.atoms f.testPat
        Taint.pureWith (expand (p ++ [0,0,1,1])) (n+1) [] e f.condition = some ⟨e,[g]⟩)) :=
    match f.testPat, f.condition with
    | .mk _ (.base (some x,.boolean)), .mk _ .boolean (.sym y) =>
      if h : y.key = x.key then some ⟨by simp [Taint.pureWith,Taint.bind,Taint.put,h,b]⟩ else none
    | _, _ => none

/-- Local memory-candidate checks on each cut. In particular the two arm
checks use different environments, and the return check includes the
virtual child reached through the registered save/run expansion. -/
def TaintCuts.MemoryClean {s expand n p env f g} (c : TaintCuts s expand n p env f g) : Prop :=
  ∀ o ∈ [c.cmp,c.test,c.yes,c.no,c.ret,c.save], o.deps.addr = [] ∧ o.deps.data = []

instance {s expand n p env f g} (c : TaintCuts s expand n p env f g) : Decidable c.MemoryClean := by
  unfold TaintCuts.MemoryClean
  infer_instance

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
