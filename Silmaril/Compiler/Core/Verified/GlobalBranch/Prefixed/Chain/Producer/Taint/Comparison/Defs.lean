module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Leaves.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open Core CoreAdapter

/-- The equality case writes the whole tuple taint into both specified
binders. Evaluate the two actual converter payloads at their pure paths,
in order. The local singleton checks are on those payloads, not on the
comparison: the tuple, case, equality and literal alternatives propagate
the singleton by construction. -/
def checkEqualityPure (expand : Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (e : Taint.Env) (body : TypedProfile.Pure) (id : Nat) : Option {v : Taint.Value //
      Taint.pureWith expand n [] e body = some v ∧ v.atoms = [id]} :=
  match n,body with
  | k+4, .mk _ (.loaded .integer) (.case_
      (.mk _ (.tuple [.loaded .integer,.loaded .integer]) (.ctor .tuple
        [.mk _ (.loaded .integer) (.sym lref),.mk _ (.loaded .integer) (.sym rref)]))
      [(.mk _ (.ctor .tuple
          [.mk _ (.ctor .specified [.mk _ (.base (some xl,.object .integer))]),
           .mk _ (.ctor .specified [.mk _ (.base (some xr,.object .integer))])]),
        .mk _ (.loaded .integer) (.if_ (.mk _ .boolean (.op .eq
          lhs@(.mk _ (.object .integer) (.call (.sym lfn) [lty,.mk _ (.object .integer) (.sym la)]))
          rhs@(.mk _ (.object .integer) (.call (.sym rfn) [rty,.mk _ (.object .integer) (.sym ra)]))))
          (.mk _ (.loaded .integer) (.ctor .specified [.mk _ (.object .integer) (.val (.object (.integer 1)))]))
          (.mk _ (.loaded .integer) (.ctor .specified [.mk _ (.object .integer) (.val (.object (.integer 0)))])))),
       (.mk _ (.base (none,.tuple [.loaded .integer,.loaded .integer])),
        .mk _ (.loaded .integer) (.val (.loaded (.unspecified
          (.mk _ (.basic (.integer (.signed .int))))))))]) => do
    if h : e lref.key = some [id] ∧ e rref.key = some [id] ∧ la.key = xl.key ∧ ra.key = xr.key ∧
        xl.key ≠ xr.key ∧ lfn.key = rfn.key ∧ intTypeExpr lty = true ∧ intTypeExpr rty = true then
      let bound := Taint.put (Taint.put e xl [id]) xr [id]
      let ⟨l,hl⟩ ← (Taint.pureWith expand (k+1) [1,0,0] bound lhs).attach
      let ⟨r,hr⟩ ← (Taint.pureWith expand (k+1) [1,0,1] l.env rhs).attach
      if atoms : l.atoms = [id] ∧ r.atoms = [id] then
        some ⟨⟨r.env,[id]⟩,by
          subst lhs; subst rhs
          simp only [bound,Taint.pureWith,Option.bind_eq_bind,child,List.cons_append,List.nil_append] at hl hr
          simp [Taint.pureWith,Taint.values,Taint.bind,Taint.union,child,List.eraseDups,List.eraseDupsBy,
            List.eraseDupsBy.loop,h.1,h.2.1,hl,hr,atoms.1,atoms.2],rfl⟩
      else none
    else none
  | _,_ => none

/-- A proof-bearing local read/conversion, with no address, data or
control candidates and one actual occurrence atom. -/
abbrev AtomCut (s : Taint.Scope) (expand : Expansions) (id : Nat) (n : Nat) (p : Path)
    (e : Taint.Env) (b : Body) := {o : Taint.Output //
      Taint.walkWith s expand n p e b = some o ∧ o.atoms = [id] ∧ o.deps = Taint.noDeps}

/-- The pinned tuple handoff copies the entire operand union into both
binders. The literal is clean. The equality proof consumes the actual
resulting environment, and the typed lvalue/argument check is separate. -/
def checkLiteralComparison (s : Taint.Scope) (expand : Expansions) (id : Nat)
    (left : (n : Nat) → (p : Path) → (e : Taint.Env) → (b : Body) → Option (AtomCut s expand id n p e b))
    (n : Nat) (p : Path) (e : Taint.Env) (b : Body) : Option (AtomCut s expand id n p e b) :=
  match n,b with
  | k+4, .mk _ (.wseq pat@(.mk _ (.ctor .tuple
      [.mk _ (.base (some l,.loaded .integer)), .mk _ (.base (some r,.loaded .integer))]))
      (.mk _ (.unseq [lhs,.mk _ (.pure (.mk _ (.loaded .integer) (.val (.loaded (.specified (.integer _))))))]))
      (.mk _ (.pure rhs))) => do
    if l.key ≠ r.key then
      let ⟨x,hx,ax,dx⟩ ← left (k+2) (p ++ [0,0]) e lhs
      let bound := Taint.bind x.env [id] pat
      let ⟨v,hv,av⟩ ← checkEqualityPure (expand (child p 1)) (k+2) bound rhs id
      some ⟨⟨v.env,[id],Taint.noDeps⟩,by
        subst pat
        simp only [bound,Taint.bind,List.foldl_cons,List.foldl_nil,child] at hv
        simp [Taint.walkWith,Taint.pureWith,Taint.bind,Taint.gather,Taint.union,Taint.append,Taint.noDeps,
          List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,child,List.append_assoc,hx,ax,dx,hv,av],rfl,rfl⟩
    else none
  | _,_ => none

/-- The actual guard load flows through both literal comparisons. Neither
the compound guard subwalk nor its returned atoms are compared. -/
def checkComparisonTaint (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path)
    (e : Taint.Env) (b : Body) (id : Nat) : Option (AtomCut s expand id n p e b) :=
  match n,b with
  | k+1, .mk _ (.bound body) => do
    let load := fun n p e b => checkGlobalLoad s expand n p e b id
    let ⟨x,h,a,d⟩ ← checkLiteralComparison s expand id (checkLiteralComparison s expand id load) k (child p 0) e body
    some ⟨x,by simp [Taint.walkWith,h],a,d⟩
  | _,_ => none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
