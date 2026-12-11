module

public import Silmaril.Logic.Lem.Recursion.Source.Match.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Symbols

/-! # Accepted recursive source declarations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (Scope World)

variable {w : World} {s : Scope} {bs : List Binding}

/-- Every member has a complete source derivation. Installation
requires a decreasing rank for the combined group. -/
structure Accepted (w : World) (s : Scope) (bs : List Binding) (ps : List String := []) where
  header : Header w s bs ps
  group : Group w.frag header.sig
  source : ∀ i, Rows header (header.bindings i) (group.rules i)
  checked : group.ranked = true

variable {ps : List String}

namespace Accepted

variable {I : TypeModel} (q : Accepted w s bs ps) (M : Model w.frag)

theorem total (δ : TyEnv ps.length) : q.group.Total M δ :=
  q.group.ranked_total M δ q.checked

def eval (δ : TyEnv ps.length) : Table q.header.sig δ Id :=
  q.group.evalBound M δ (q.group.ranked_decreases M δ q.checked)

theorem eval_eq (δ : TyEnv ps.length) : q.eval M δ = q.group.solution M δ (q.total M δ) :=
  q.group.evalBound_eq M δ _ _

def expand : Model (w.frag.sum q.header.sig.fragment) :=
  M.sum (q.header.sig.model (q.eval M))

theorem expand_eq : q.expand M = q.group.extend M (q.total M) :=
  congrArg (fun f => M.sum (q.header.sig.model f)) (funext (q.eval_eq M))

theorem expand_valid : q.group.Valid (q.expand M) := by
  rw [q.expand_eq]
  exact q.group.extend_valid M (q.total M)

end Accepted

def Accepted.world (q : Accepted w s bs ps) : World :=
  letI := w.types
  w.batch (symbolEq := q.header.sig.symbolEq) q.header.lookup (q.header.sig.model (q.eval w.runtime))
    (fun [_] => q.header.sig.model (q.eval w.model))

/-- Frame of a table extending the predecessor runtime. The embedding
also transports original bodies, alternate expansions and typed notes. -/
def Header.interpreted (h : Header w s bs ps) (N : @Model w.types (w.frag.sum h.sig.fragment)) :
    Elaboration.Frame :=
  letI := w.types
  (w.batch h.lookup (N.reduct Hom.right) (fun [_] ty _ δ => (ty.body.denote δ).point)).frame

/-- A source clause gives an equation for its own named symbol in the
installed world. The RHS is the linker's original term, before reification. -/
def Accepted.DefinesClause (q : Accepted w s bs ps) (src : Binding) : Prop :=
  ∃ (i : Fin q.header.names.length) (p : Pattern (q.header.sig.dom i))
    (r : Row q.header src p (q.header.sig.cod i)),
    name src = q.header.names.get i ∧
    q.world.lookup (s.key (name src)) = some (q.header.entry i) ∧
    r.clause ∈ (q.group.rules i).clauses ∧
    Elaboration.Lowers q.world s.visible ps p.locals p.ctx
      (Elaboration.annotate src.annotation src.body).val (q.header.sig.cod i) r.rhs.term.erase ∧
    ∀ (I : TypeModel) (δ : TyEnv ps.length),
      letI := I
      ∀ (old : Model w.frag), old.reduct w.data = Data.model → ∀ ρ : Env δ p.ctx,
        let N := q.expand old
        N _ (.inr (.fn i)) δ (p.term.eval builtinModel δ ρ) = r.rhs.term.eval N δ ρ

/-- Preserve both lexical arms and the value for every input. -/
def Accepted.DefinesCases (q : Accepted w s bs ps) (src : Binding) : Prop :=
  ∃ (i : Fin q.header.names.length) (a : Ty ps.length) (e : .list a = q.header.sig.dom i)
    (c : Cases q.header src a (q.header.sig.cod i)),
    name src = q.header.names.get i ∧
    q.world.lookup (s.key (name src)) = some (q.header.entry i) ∧
    q.group.rules i = e ▸ c.rules ∧
    Elaboration.Lowers q.world s.visible ps [c.param] (one (.list a)) c.base.val
      (q.header.sig.cod i) c.nil.rhs.term.erase ∧
    Elaboration.Lowers q.world s.visible ps [c.tl, c.hd, c.param] (stepCtx a) c.step.val
      (q.header.sig.cod i) c.cons.rhs.term.erase ∧
    ∀ (I : TypeModel) (δ : TyEnv ps.length),
      letI := I
      ∀ (old : Model w.frag), old.reduct w.data = Data.model → old.reduct w.lists = Lists.model →
      ∀ xs : List (Val δ a),
        let N := q.expand old
        N _ (.inr (.fn i)) δ (Cases.input e δ xs) = c.value N δ xs

def Accepted.Defines (q : Accepted w s bs ps) (src : Binding) : Prop :=
  q.DefinesClause src ∨ q.DefinesCases src

end Silmaril.Logic.Lem.Recursion.Source
