module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Scope
public import Silmaril.Logic.Lem.Recursion.Source.Match.Thms

/-! # Written right-hand sides of simultaneous recursive equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written
open Core Reconstruction.Expression
open Elaboration (Namespace World Scope)

def baseSite (a b : Ty 0) (x : String) (u : Surface.Expr) : Site [] :=
  ⟨[x], one (.list a), u.val, b⟩

def stepSite (a b : Ty 0) (x hd tl : String) (v : Surface.Expr) : Site [] :=
  ⟨[tl, hd, x], stepCtx a, v.val, b⟩

def sites (rev : Bool) (z c : Site []) : Fin 2 → Site [] :=
  if rev then Fin.cases c (fun _ => z) else Fin.cases z (fun _ => c)

/-- A match on the one formal parameter. The parameter is still in
scope in both arms. Children are in written order. -/
inductive ListMatch (ns : Namespace) : Forms [] where
  | split {a b : Ty 0} {x hd tl : String} {body u v : Surface.Expr} (rev : Bool) :
      (∀ y ∈ [x, hd, tl], ns.constructorAt [y] = none) → hd ≠ tl →
      (∃ e n z c, body.val = .cases (some e) (if rev then [(c, v), (z, u)] else [(z, u), (c, v)]) ∧
        e.val = .ident ⟨n, []⟩ ∧ n.val = x ∧
        Pattern.Reads ns z.val (.nil (a := a)) ∧ Pattern.Reads ns c.val (.cons (a := a) hd tl)) →
      ListMatch ns (baseSite a b x body) (sites rev (baseSite a b x u) (stepSite a b x hd tl v))

variable {I : TypeModel} {δ : TyEnv 0} {ns : Namespace}

def select {a b : Ty 0} (z : Env δ (one (.list a)) → Val δ b)
    (c : Env δ (stepCtx a) → Val δ b) (ρ : Env δ (one (.list a))) : Val δ b :=
  match (show List (Val δ a) from ρ 0) with
  | [] => z ρ
  | x :: xs => c ((ρ.push x).push xs)

def ListMatch.meaning (δ : TyEnv 0) : Handler (ListMatch ns) (Site.Value δ)
  | _, _, _, .split false .., cs => select (cs 0) (cs 1)
  | _, _, _, .split true .., cs => select (cs 1) (cs 0)

variable {w : World} {env : Scope} {bs : List Binding} (h : Header w env bs)

def forms : Forms [] := Forms.sum (Scoped h) (ListMatch env.visible)

def meaning (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv 0) : Handler (forms h) (Site.Value δ) :=
  Handler.sum (Scoped.meaning N δ) (ListMatch.meaning δ)

abbrev RHS (ns : Namespace) (ls : List String) (Γ : Ctx 0 ls.length) (src : Surface.Expr) (a : Ty 0) :=
  Tree w.lookup ns [] (forms h) ls Γ src.val a

variable {h} {ls : List String} {Γ : Ctx 0 ls.length} {src : Surface.Expr} {a : Ty 0}

def value (t : RHS h ns ls Γ src a) (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv 0) : Env δ Γ → Val δ a :=
  t.denote (ps := []) (N.reduct Hom.left) δ (meaning h N δ)

/-- A source derivation in the simultaneous table, before demand
reification. The only comparison is syntactic, at the checked RHS. -/
structure Plain (h : Header w env bs) (ls : List String) (Γ : Ctx 0 ls.length)
    (e : Surface.Expr) {a : Ty 0} (t : Term h.declarations.frag Γ a) where
  tree : Tree h.declarations.lookup env.visible [] (Reconstruction.Expression.ordinary []) ls Γ e.val a
  exactTerm : tree.emit noForms = t

def Plain.rhs {t : Term h.declarations.frag Γ a} (u : Plain h ls Γ src t) : RHS h ns ls Γ src a :=
  enclose (u.tree.mapForms (Y := ListMatch env.visible) (fun op => nomatch op))

def ordered {A : Site [] → Type 1} {z c : Site []} (l : A z) (r : A c) :
    (rev : Bool) → (i : Fin 2) → A (sites rev z c i)
  | false => Fin.cases l (fun _ => r)
  | true => Fin.cases r (fun _ => l)

variable {b : Ty 0} {binding : Binding}

def matched (c : Cases h binding a b)
    (z : RHS h ns [c.param] (one (.list a)) c.base b)
    (v : RHS h ns [c.tl, c.hd, c.param] (stepCtx a) c.step b) :
    RHS h ns [c.param] (one (.list a)) binding.body b :=
  .form (.inr (.split (body := binding.body) c.consFirst c.binders c.distinct c.shape))
    (ordered (A := fun q => Tree w.lookup ns [] (forms h) q.locals q.ctx q.node q.type)
      (z := baseSite a b c.param c.base) (c := stepSite a b c.param c.hd c.tl c.step) z v c.consFirst)

/-- One occurrence of a clause, with its member, formal context,
original body and checked translation. No totality premise. -/
inductive At (h : Header w env bs) (g : Group w.frag h.sig) (src : Binding) (i : Fin h.names.length) :
    (ls : List String) → Ctx 0 ls.length → Type 1 where
  | row (p : Pattern (h.sig.dom i)) (r : Row h src p (h.sig.cod i)) :
      r.clause ∈ (g.rules i).clauses → (∀ t ∈ src.annotation, Elaboration.Annotation.Fits env.visible [] t (h.sig.cod i)) →
      Plain h p.locals p.ctx src.body r.rhs.term → At h g src i p.locals p.ctx
  | cases {a : Ty 0} (e : .list a = h.sig.dom i) (c : Cases h src a (h.sig.cod i)) :
      g.rules i = e ▸ c.rules →
      Plain h [c.param] (one (.list a)) c.base c.nil.rhs.term →
      Plain h [c.tl, c.hd, c.param] (stepCtx a) c.step c.cons.rhs.term →
      At h g src i [c.param] (one (.list a))

variable {g : Group w.frag h.sig} {i : Fin h.names.length}

def At.tree : At h g binding i ls Γ → RHS h ns ls Γ binding.body (h.sig.cod i)
  | .row _ _ _ _ u => u.rhs
  | .cases _ c _ z v => matched c z.rhs v.rhs

def At.input (δ : TyEnv 0) : At h g binding i ls Γ → Env δ Γ → Val δ (h.sig.dom i)
  | .row p .., ρ => p.term.eval builtinModel δ ρ
  | .cases e .., ρ => Cases.input e δ (ρ 0)

structure Job (h : Header w env bs) (g : Group w.frag h.sig) (src : Binding) where
  member : Fin h.names.length
  named : name src = h.names.get member
  locals : List String
  ctx : Ctx 0 locals.length
  rhs : At h g src member locals ctx

/-- Direct written equations, quantified over all pattern environments
and all members. They do not mention the evaluator or target sentences. -/
def Equations (ns : Namespace) (g : Group w.frag h.sig) (N : Model (w.frag.sum h.sig.fragment)) : Prop :=
  ∀ src ∈ bs, ∀ (j : Job h g src) (δ : TyEnv 0) (ρ : Env δ j.ctx),
    N _ (.inr (.fn j.member)) δ (j.rhs.input δ ρ) = value (j.rhs.tree (ns := ns)) N δ ρ

end Silmaril.Logic.Lem.Recursion.Source.Written
