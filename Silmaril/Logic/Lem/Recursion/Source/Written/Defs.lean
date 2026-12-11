module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Scope
public import Silmaril.Logic.Lem.Recursion.Source.Match.Thms

/-! # Written right-hand sides of simultaneous recursive equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written
open Core Reconstruction.Expression
open Elaboration (Namespace World Scope)

variable {ps : List String}

def baseSite (a b : Ty ps.length) (x : String) (u : Surface.Expr) : Site ps :=
  ⟨[x], one (.list a), u.val, b⟩

def stepSite (a b : Ty ps.length) (x hd tl : String) (v : Surface.Expr) : Site ps :=
  ⟨[tl, hd, x], stepCtx a, v.val, b⟩

def sites (rev : Bool) (z c : Site ps) : Fin 2 → Site ps :=
  if rev then Fin.cases c (fun _ => z) else Fin.cases z (fun _ => c)

/-- A match on the one formal parameter. The parameter is still in
scope in both arms. Children are in written order. -/
inductive ListMatch (ns : Namespace) : Forms ps where
  | split {a b : Ty ps.length} {x hd tl : String} {body u v : Surface.Expr} (rev : Bool) :
      (∀ y ∈ [x, hd, tl], ns.constructorAt [y] = none) → hd ≠ tl →
      (∃ e n z c, body.val = .cases (some e) (if rev then [(c, v), (z, u)] else [(z, u), (c, v)]) ∧
        e.val = .ident ⟨n, []⟩ ∧ n.val = x ∧
        Pattern.Reads ns z.val (.nil (a := a)) ∧ Pattern.Reads ns c.val (.cons (a := a) hd tl)) →
      ListMatch ns (baseSite a b x body) (sites rev (baseSite a b x u) (stepSite a b x hd tl v))

variable {I : TypeModel} {δ : TyEnv ps.length} {ns : Namespace}

def select {a b : Ty ps.length} (z : Env δ (one (.list a)) → Val δ b)
    (c : Env δ (stepCtx a) → Val δ b) (ρ : Env δ (one (.list a))) : Val δ b :=
  match (show List (Val δ a) from ρ 0) with
  | [] => z ρ
  | x :: xs => c ((ρ.push x).push xs)

def ListMatch.meaning (δ : TyEnv ps.length) : Handler (ListMatch ns) (Site.Value δ)
  | _, _, _, .split false .., cs => select (cs 0) (cs 1)
  | _, _, _, .split true .., cs => select (cs 1) (cs 0)

variable {w : World} {env : Scope} {bs : List Binding} (h : Header w env bs ps)

def forms : Forms ps := Forms.sum (Scoped h) (ListMatch env.visible)

def meaning (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length) : Handler (forms h) (Site.Value δ) :=
  Handler.sum (Scoped.meaning N δ) (ListMatch.meaning δ)

abbrev RHS (ns : Namespace) (ls : List String) (Γ : Ctx ps.length ls.length) (src : Surface.Expr) (a : Ty ps.length) :=
  Tree w.lookup ns ps (forms h) ls Γ src.val a

variable {h} {ls : List String} {Γ : Ctx ps.length ls.length} {src : Surface.Expr} {a : Ty ps.length}

def value (t : RHS h ns ls Γ src a) (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length) : Env δ Γ → Val δ a :=
  t.denote (ps := ps) (N.reduct Hom.left) δ (meaning h N δ)

/-- A source derivation in the simultaneous table, before demand
reification. The only comparison is syntactic, at the checked RHS. -/
structure Plain (h : Header w env bs ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.Expr) {a : Ty ps.length} (t : Term h.declarations.frag Γ a) where
  tree : Tree h.declarations.lookup env.visible ps (Reconstruction.Expression.ordinary ps) ls Γ e.val a
  exactTerm : tree.emit noForms = t

def Plain.rhs {t : Term h.declarations.frag Γ a} (u : Plain h ls Γ src t) : RHS h ns ls Γ src a :=
  enclose (u.tree.mapForms (Y := ListMatch env.visible) (fun op => nomatch op))

def ordered {A : Site ps → Type 1} {z c : Site ps} (l : A z) (r : A c) :
    (rev : Bool) → (i : Fin 2) → A (sites rev z c i)
  | false => Fin.cases l (fun _ => r)
  | true => Fin.cases r (fun _ => l)

variable {b : Ty ps.length} {binding : Binding}

def matched (c : Cases h binding a b)
    (z : RHS h ns [c.param] (one (.list a)) c.base b)
    (v : RHS h ns [c.tl, c.hd, c.param] (stepCtx a) c.step b) :
    RHS h ns [c.param] (one (.list a)) binding.body b :=
  .form (.inr (.split (body := binding.body) c.consFirst c.binders c.distinct c.shape))
    (ordered (A := fun q => Tree w.lookup ns ps (forms h) q.locals q.ctx q.node q.type)
      (z := baseSite a b c.param c.base) (c := stepSite a b c.param c.hd c.tl c.step) z v c.consFirst)

/-- One occurrence of a clause, with its member, formal context,
original body and checked translation. No totality premise. -/
inductive At (h : Header w env bs ps) (g : Group w.frag h.sig) (src : Binding) (i : Fin h.names.length) :
    (ls : List String) → Ctx ps.length ls.length → Type 1 where
  | row (p : Pattern (h.sig.dom i)) (r : Row h src p (h.sig.cod i)) :
      r.clause ∈ (g.rules i).clauses → (∀ t ∈ src.annotation, Elaboration.Annotation.Fits env.visible ps t (h.sig.cod i)) →
      Plain h p.locals p.ctx src.body r.rhs.term → At h g src i p.locals p.ctx
  | cases {a : Ty ps.length} (e : .list a = h.sig.dom i) (c : Cases h src a (h.sig.cod i)) :
      g.rules i = e ▸ c.rules →
      Plain h [c.param] (one (.list a)) c.base c.nil.rhs.term →
      Plain h [c.tl, c.hd, c.param] (stepCtx a) c.step c.cons.rhs.term →
      At h g src i [c.param] (one (.list a))

variable {g : Group w.frag h.sig} {i : Fin h.names.length}

def At.tree : At h g binding i ls Γ → RHS h ns ls Γ binding.body (h.sig.cod i)
  | .row _ _ _ _ u => u.rhs
  | .cases _ c _ z v => matched c z.rhs v.rhs

def At.input (δ : TyEnv ps.length) : At h g binding i ls Γ → Env δ Γ → Val δ (h.sig.dom i)
  | .row p .., ρ => p.term.eval builtinModel δ ρ
  | .cases e .., ρ => Cases.input e δ (ρ 0)

structure Job (h : Header w env bs ps) (g : Group w.frag h.sig) (src : Binding) where
  member : Fin h.names.length
  named : name src = h.names.get member
  locals : List String
  ctx : Ctx ps.length locals.length
  rhs : At h g src member locals ctx

/-- Direct written equations, quantified over all pattern environments
and all members. They do not mention the evaluator or target sentences. -/
def Equations (ns : Namespace) (g : Group w.frag h.sig) (N : Model (w.frag.sum h.sig.fragment)) : Prop :=
  ∀ src ∈ bs, ∀ (j : Job h g src) (δ : TyEnv ps.length) (ρ : Env δ j.ctx),
    N _ (.inr (.fn j.member)) δ (j.rhs.input δ ρ) = value (j.rhs.tree (ns := ns)) N δ ρ

end Silmaril.Logic.Lem.Recursion.Source.Written
