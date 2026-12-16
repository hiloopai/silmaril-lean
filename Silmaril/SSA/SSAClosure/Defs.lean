module

public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Thms

/-!
# Typed continuation labels in Neel Krishnaswami's ordinary SSA

Extension addressing `notes/ssa.md` §3.6 and §5 item 8.
See `NOTICES/KrishnaswamiSSA`. A code site has an argument class and
an ordered context of free variables. For a returning call, include a
return continuation in the argument. Classes and captures may be recursive.
-/

@[expose] public section

namespace SSA.Closure

/-- An occurrence in a finite code table. Equal signatures need not name the same code. -/
inductive At {α : Type} : List α → α → Type
  | here {s d} : At (d :: s) d
  | there {s c d} : At s d → At (c :: s) d

/-- Ordinary type formers over ground sorts and first-class label sorts. -/
abbrev SortTy (G K : Type) := Ty (G ⊕ K)

structure Schema where
  Ground : Type
  Kind : Type
  arg : Kind → SortTy Ground Kind
  sites : List (Kind × List (SortTy Ground Kind))
  POp : Type
  EOp : Type
  psrc : POp → SortTy Ground Kind
  ptrg : POp → SortTy Ground Kind
  esrc : EOp → SortTy Ground Kind
  etrg : EOp → SortTy Ground Kind

namespace Schema

variable (M : Schema)

abbrev T := SortTy M.Ground M.Kind
abbrev code (k : M.Kind) : M.T := .base (.inr k)
abbrev Site (k : M.Kind) (E : List M.T) := At M.sites (k, E)

/-- Captures use the same product order as Krishnaswami's context interpretation. -/
def frame {B : Type} : List (Ty B) → Ty B
  | [] => .unit
  | A :: E => .prod (frame E) A

/-- One tagged transfer per code site, including the argument. -/
def packet : List (M.Kind × List M.T) → M.T
  | [] => .zero
  | (k, E) :: s => .sum (.prod (frame E) (M.arg k)) (packet s)

inductive Op (M : Schema) where
  | user (p : M.POp)
  | save {k E} (i : M.Site k E)
  | request (k : M.Kind)

/-- The target has two new families of pure instructions. They construct
or inspect first-order data. All control flow stays in the emitted program. -/
abbrev sig : Sig where
  Base := M.Ground ⊕ M.Kind
  POp := M.Op
  EOp := M.EOp
  psrc
    | .user p => M.psrc p
    | .save (E := E) _ => frame E
    | .request k => .prod (M.code k) (M.arg k)
  ptrg
    | .user p => M.ptrg p
    | .save (k := k) _ => M.code k
    | .request _ => M.packet M.sites
  esrc := M.esrc
  etrg := M.etrg

end Schema

/-- Typed CPS SSA. A literal resolves the site's free variables against
the *current* scope. An indirect invocation reads only the closure and
argument. The caller need not be able to name the site or its captures. -/
inductive Body (M : Schema) (R : M.T) : Ctx M.sig → Type
  | ret {Γ} (v : Ord.Val M.sig Γ R) : Body M R Γ
  | call {Γ k} (f : Ord.Val M.sig Γ (M.code k)) (a : Ord.Val M.sig Γ (M.arg k)) : Body M R Γ
  | abort {Γ} (v : Ord.Val M.sig Γ .zero) : Body M R Γ
  | label {Γ k E} (i : M.Site k E) (scope : Ren (S := M.sig) E Γ)
      (b : Body M R (M.code k :: Γ)) : Body M R Γ
  | let_ {Γ A} (v : Ord.Val M.sig Γ A) (b : Body M R (A :: Γ)) : Body M R Γ
  | pop {Γ} (p : M.POp) (v : Ord.Val M.sig Γ (M.psrc p))
      (b : Body M R (M.ptrg p :: Γ)) : Body M R Γ
  | eop {Γ} (f : M.EOp) (v : Ord.Val M.sig Γ (M.esrc f))
      (b : Body M R (M.etrg f :: Γ)) : Body M R Γ
  | letpair {Γ A B} (v : Ord.Val M.sig Γ (.prod A B))
      (b : Body M R (B :: A :: Γ)) : Body M R Γ
  | case {Γ A B} (v : Ord.Val M.sig Γ (.sum A B))
      (l : Body M R (A :: Γ)) (r : Body M R (B :: Γ)) : Body M R Γ

/-- Mutual recursion is through site references. Main is never a site. -/
structure Program (M : Schema) (Γ : Ctx M.sig) (R : M.T) where
  main : Body M R Γ
  block : ∀ {k E}, M.Site k E → Body M R (M.arg k :: E)

end SSA.Closure
