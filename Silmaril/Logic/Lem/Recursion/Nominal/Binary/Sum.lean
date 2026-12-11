module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Linked
public import Silmaril.Logic.Lem.Library.Standard.Thms

/-! # Certifying a sum over the leaves of a linked binary fold -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Core Elaboration
open Library.Lists.Inline.Check (Symbol)
variable {w : World} {k : Elaboration.Key} {a : Tree}

abbrev weight := (Tree.method .nat).prod .bool
abbrev plus := Library.Adapter.Symbol.scalar (.arithmetic .nat .add)

/-- A second, optional check. General binary folds need not use addition. -/
structure Sum (w : World) (k : Elaboration.Key) (a : Tree) (h : a.group.Realizes w.types) where
  fn : Symbol w k (weight.arr (a.self.arr .nat))
  value : ∀ δ d, fn.value δ d = a.run h δ .nat d.1 Nat.add

namespace Sum

def leaf (w : World) : Term w.frag (one weight) (Tree.method .nat) :=
  .app ((Data.fst (Tree.method .nat) .bool).map w.data) (.var 0)

def addRef (add : Symbol w plus.key plus.scheme.body) : Ref w.frag 1 := ⟨_, add.sym, Fin.elim0⟩

def node (add : Symbol w plus.key plus.scheme.body) : Term w.frag (one weight) (Tree.join .nat) :=
  .app ((Data.fst (Tree.join .nat) .bool).map w.data)
    (.app (.app ((Data.pair (Tree.join .nat) .bool).map w.data) ((addRef add).term rfl)) (.bool true))

theorem leaf_value (hw : w.rules.isSome) (δ : TyEnv 1) (d : @Val 1 w.types δ weight) :
    letI := w.types; (leaf w).eval w.runtime δ ((emptyEnv δ).push d) = d.1 := by
  let _ := w.types
  simp only [leaf, Term.eval, Term.eval_map, w.dataLaw hw, Data.eval_fst]; rfl

private theorem at_nat {D : TypeModel} (hd : w.types = D) (c : w.frag.Const plus.scheme) (δ : TyEnv 0) :
    w.runtime plus.scheme c δ = w.runtimeAt hd plus.scheme c δ := by cases hd; rfl

private theorem add_value {D : TypeModel} (add : Symbol w plus.key plus.scheme.body)
    (ok : plus.Realized D w.frame) (δ : TyEnv 0) : add.value δ = Nat.add := by
  obtain ⟨hd, c, hc, law⟩ := ok
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (add.found.symm.trans hc))).2
  exact (at_nat hd add.sym δ).trans (law δ)

theorem node_value {D : TypeModel} (hw : w.rules.isSome) (add : Symbol w plus.key plus.scheme.body)
    (ok : plus.Realized D w.frame) (δ : TyEnv 1) (ρ : @Env 1 1 w.types δ (one weight)) :
    letI := w.types; (node add).eval w.runtime δ ρ = Nat.add := by
  let _ := w.types
  simp only [node, Term.eval, Term.eval_map, w.dataLaw hw, Data.eval_fst, Data.eval_pair]
  exact (eq_of_heq ((addRef add).eval_term (a := Tree.join .nat) rfl w.runtime δ ρ)).trans (add_value add ok _)

/-- Unfold the saved dictionary once. Compare both projections and the primitive symbol.
Even an operation with the right scheme and a matching printed name can fail this check. -/
def verify? {D : TypeModel} (hw : w.rules.isSome) (ok : plus.Realized D w.frame)
    (h : a.group.Realizes w.types) (d y : Ty 1)
    (m : Term w.frag (one d) (Tree.method y)) (op : Term w.frag (one d) (Tree.join y))
    (f : Symbol w k (d.arr (a.self.arr y)))
    (eq : letI := w.types; ∀ δ x, f.value δ x = a.run h δ y
      (m.eval w.runtime δ ((emptyEnv δ).push x)) (op.eval w.runtime δ ((emptyEnv δ).push x))) :
    Option (Sum w k a h) :=
  match d, y, m, op, f, eq with
  | .prod (.arr (.param ⟨0, _⟩) .nat) .bool, .nat, m, op, f, eq => do
    let _ := w.types
    let add ← Library.Lists.Inline.Check.resolve w plus.key plus.scheme.body
    let ⟨hm⟩ ← NatMatch.sameTerm w m (leaf w)
    let ⟨ho⟩ ← NatMatch.sameTerm w (Directives.Inline.expand (Ranked.savedRules w).templates op) (node add)
    return ⟨f, fun δ x => by
      have he := Directives.Inline.eval_rules w.runtime δ _ (Ranked.saved_agrees w) op ((emptyEnv δ).push x)
      rw [eq, hm, leaf_value hw, ← he, ho, node_value hw add ok]⟩
  | _, _, _, _, _, _ => none

end Sum

def Linked.sumOf? {t r fs} {p : Standard.Prepared t} {b : DevelopmentWith r p.types fs}
    {cls : Component (Classes.Adapter.rules t) r p.types}
    (x : Linked p.groups b cls k) (ok : plus.Realized p.types b.world.frame) :
    Option (Sum b.world k x.layout.tree x.h) :=
  Sum.verify? (by rw [b.files.extension.rules_eq]; rfl) ok x.h _ _ x.ops.leaf.val x.ops.node.val x.fn x.fold_eq

def Linked.sum? {t r fs} {p : Standard.Prepared t} {b : DevelopmentWith r p.types fs}
    {cls : Component (Classes.Adapter.rules t) r p.types}
    (x : Linked p.groups b cls k) (std : Component p.rules r p.types) :
    Option (Sum b.world k x.layout.tree x.h) := do
  let ⟨ok⟩ ← Library.Adapter.verifySymbol? p std b plus
  x.sumOf? ok

end Silmaril.Logic.Lem.Recursion.Nominal.Binary
