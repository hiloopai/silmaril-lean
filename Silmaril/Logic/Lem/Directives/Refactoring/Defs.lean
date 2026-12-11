module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.History
public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Recursion.Reify.Defs
public import Silmaril.Logic.Lem.CrossTarget.Compound.Defs

/-! # Comparing a Lem program and a re-linked refactoring over common imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring

open Core Elaboration Standard.VerifiedTargets

variable {w u v : World} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Project a term back through the actual history. A reference to a fresh
symbol blocks projection, even under a lambda or at an unused type index. -/
def project? {w u : World} (e : Extension w u) : (t : Term u.frag Γ a) →
    Option {p : Term w.frag Γ a // p.map e.hom = t} :=
  match e with
  | .id .. | .note .. | .replace .. => fun t => some ⟨t, Term.map_id t⟩
  | .add .. | .install .. => fun t => do
    let ⟨x, hx⟩ ← Recursion.Reify.oldTerm Γ a t.erase
    return ⟨x, Term.erase_injective hx⟩
  | .comp f g => fun t => do
    let ⟨y, hy⟩ ← project? g t
    let ⟨x, hx⟩ ← project? f y
    return ⟨x, (Term.map_comp f.hom g.hom x).trans ((congrArg (·.map g.hom) hx).trans hy)⟩

/-- Each side uses its own original equations. An external printer, name
or preferred expansion cannot justify changing the designated meaning. -/
def Expanded (e : Extension w u) (t : Term u.frag Γ a) (p : Term w.frag Γ a) : Prop :=
  p.map e.hom = unfoldTerm e primitivesOnly t

/-- The two histories may have different declarations and symbol keys.
Compare the typed expressions over the starting vocabulary. -/
def Compared (e : Extension w u) (f : Extension w v) (x : Term u.frag Γ a) (y : Term v.frag Γ a) : Prop :=
  ∃ p q, Expanded e x p ∧ Expanded f y q ∧ Linker.beta (Inline.eta p) = Linker.beta (Inline.eta q)

/-- Normalize each term at its own type before aligning the results.
Two nominal types can agree pointwise without reducing to the same
argument vector. Eliminate their equality only in the proof. -/
def compareAt? {a' : Ty n} (e : Extension w u) (f : Extension w v) (x : Term u.frag Γ a) (y : Term v.frag Γ a')
    (h : a' = a) : Option (PLift (Compared e f x (h ▸ y))) := do
  let ⟨p, hp⟩ ← project? e (unfoldTerm e primitivesOnly x)
  let ⟨q, hq⟩ ← project? f (unfoldTerm f primitivesOnly y)
  let ⟨eq⟩ ← Linker.sameSyntaxWith w.symbolEq (Linker.beta (Inline.eta p)).erase (Linker.beta (Inline.eta q)).erase
  return ⟨by cases h; exact ⟨p, q, hp, hq, Term.erase_injective eq⟩⟩

def compare? (e : Extension w u) (f : Extension w v) (x : Term u.frag Γ a) (y : Term v.frag Γ a) :
    Option (PLift (Compared e f x y)) :=
  compareAt? e f x y rfl

/-- Agreement of the matrices, including their free type and term
contexts. For closed claims agreement of the two Boolean runs suffices. -/
inductive Corresponds (e : Extension w u) (f : Extension w v) :
    Sentence u.frag → Sentence v.frag → Prop where
  | matrix {n d : Nat} {Γ : Ctx n d} {x : Term u.frag Γ .bool} {y : Term v.frag Γ .bool} :
      Compared e f x y → Corresponds e f x.close y.close
  | represented {p q} : CrossTarget.Compound.Aligned (e.types_eq.trans f.types_eq.symm) p q →
      Corresponds e f p q
  | closed {c : Claim u} {c' : Claim v} : c.run = c'.run →
      Corresponds e f c.obligation.sentence c'.obligation.sentence

/-- Align the two contexts before comparing bodies. No default
assignment is used for a polymorphic or universally quantified goal. -/
def sentences? (e : Extension w u) (f : Extension w v) :
    (p : Sentence u.frag) → (q : Sentence v.frag) → Option (PLift (Corresponds e f p q))
  | ⟨n, d, Γ, x⟩, ⟨m, k, Δ, y⟩ =>
    if hn : m = n then
      if hd : k = d then by
        subst m; subst k
        exact if h : ∀ i, Δ i = Γ i then by
          have hctx := funext h
          subst Δ
          exact (compare? e f x y).map fun ok => ⟨.matrix ok.down⟩
        else none
      else none
    else none

end Silmaril.Logic.Lem.Directives.Refactoring
