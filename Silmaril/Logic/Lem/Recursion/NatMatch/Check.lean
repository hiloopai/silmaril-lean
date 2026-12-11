module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Terms
import Silmaril.Proofs.Logic.Lem.Recursion.NatMatch.Templates

/-! # Validate curried arms after source checking and local beta reduction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core Directives
variable {I : TypeModel} {F : Fragment} (M : Model F) (w : Elaboration.World)

theorem lift_ground (t : Input F .nat) (h : rigid t.erase) : liftKey (ground t) = t :=
  Proofs.lift_ground t h

theorem halves (t : Term w.frag (one (.nat : Ty 0)) .nat) (q : Ranked.Call t)
    (law : Ranked.Divides w q.op) (two : @Term.value _ w.types _ _ w.runtime q.den Fin.elim0 = (2 : Nat)) :
    @Halves w.frag w.types w.runtime (liftKey t) :=
  Proofs.halves w t q law two

theorem validateRepeat (e : Arms F .repeat) (l : Hom Lists.fragment F) (std : M.reduct l = Lists.model)
    (rules : Inline.Rules F) (agree : rules.Agrees M)
    (z : Inline.expand rules.templates (e.base ⟨0, by decide⟩) = empty l)
    (s : Inline.expand rules.templates e.step = extend l) :
    Program.repeat.Validates M e :=
  Proofs.validateRepeat M e l std rules agree z s

theorem validateGenerate (e : Arms F .generate) (l : Hom Lists.fragment F) (std : M.reduct l = Lists.model)
    (put : Term F Fin.elim0 combine) (z : Linker.beta (e.base ⟨0, by decide⟩) = zeroList l)
    (s : Linker.beta e.step = Linker.beta (nextList put)) : (Program.generate put).Validates M e :=
  Proofs.validateGenerate M e l std put z s

theorem validateSquare (e : Arms F .square) (d : Hom Data.fragment F)
    (std : M.reduct d = Data.model) (test : Input F .bool) (key : Input F .nat)
    (z : Linker.beta (e.base ⟨0, by decide⟩) = initial)
    (o : Linker.beta (e.base ⟨1, by decide⟩) = last)
    (s : Linker.beta e.step = advance d test key) (half : Halves M key) :
    (Program.square test).Validates M e :=
  Proofs.validateSquare M e d std test key z o s half

variable (on : w.rules.isSome)

def sameTerm {n d : Nat} {Γ : Ctx n d} {t : Ty n} (x y : Term w.frag Γ t) :
    Option (PLift (x = y)) := do
  let ⟨h⟩ ← Linker.sameSyntaxWith w.symbolEq x.erase y.erase
  return ⟨Term.erase_injective h⟩

/-- Check *all* type instances by re-instantiating the ground key,
including any phantom arguments. Observe the operator before using
the closed divisor. No call to the test or to multiplication is needed. -/
def halve (key : Input w.frag .nat) : Option (PLift (@Halves _ w.types w.runtime key)) := do
  let _ := w.types
  let t := ground key
  let ⟨same⟩ ← if h : rigid key.erase then some (PLift.up (lift_ground key h)) else none
  let q ← Ranked.call t
  let ⟨law⟩ ← Ranked.division w on 4 q.op
  let den : Nat := q.den.value w.runtime Fin.elim0
  if two : den = 2 then return ⟨same ▸ halves w t q law two⟩ else none

def input (t : Ty 1) (u : Linked w.frag 1 6) :
    Option {v : Input w.frag t // (Indreln.Binders.rename exponent v).erase = u} := do
  let ⟨v, hv⟩ ← Ranked.recover (Γ := inputs) u t
  let ⟨x, hx⟩ ← Ranked.narrow exponent v
  return ⟨x, hx ▸ hv⟩

/-- Keep the actual predicate and quotient without comparing opaque
imports to themselves. Check every other node, including the conditional. -/
def operands (t : StepTerm w.frag .square) :
    Option {p : Input w.frag .bool × Input w.frag .nat // t = advance w.data p.1 p.2} :=
  match e : t.erase with
  | .lam m (.lam a (.lam b (.lam n (.app (.app (.app f (.app (.app (.app c p) x) y)) z) k)))) => do
    if args : m = op ∧ a = elt ∧ b = elt ∧ n = .nat then
      let ⟨test, hp⟩ ← input w .bool p
      let ⟨key, hk⟩ ← input w .nat k
      let ⟨hc⟩ ← Linker.sameSyntaxWith w.symbolEq c ((Data.cond (Γ := inputs) elt).map w.data).erase
      let ⟨hf⟩ ← Linker.sameSyntax f (.app (.var 4) (.var 3))
      let ⟨hx⟩ ← Linker.sameSyntax x (.var 2)
      let ⟨hy⟩ ← Linker.sameSyntax y (.app (.app (.var 3) (.var 2)) (.var 1))
      let ⟨hz⟩ ← Linker.sameSyntax z (.app (.app (.var 3) (.var 1)) (.var 1))
      return ⟨(test, key), Term.erase_injective (by
        simp only [e, args.1, args.2.1, args.2.2.1, args.2.2.2, hc, hf, hx, hy, hz, advance, Term.erase, hp, hk])⟩
    else none
  | _ => none

/-- Propose a closed operation by passing constant functions for the
builder and the recursive oracle. This works with inline operations,
where there may be no named symbol left to extract. The checker
reconstructs the whole open term and compares it at arbitrary indices. -/
def combining (data : Hom Data.fragment F) (t : StepTerm F .generate) : Term F Fin.elim0 combine :=
  let Γ := (one elt).push (.list elt)
  let zero : Term F Γ .nat := (Data.numeral 0).map data
  let mk : Term F Γ builder := .lam (.var 2)
  let prev : Term F Γ Kind.generate.type := .lam (.lam (.var 2))
  let sub : Inline.Sub F ((one .nat).push Kind.generate.type) Γ :=
    Fin.cases prev (Fin.cases zero fun i => i.elim0)
  Linker.beta (.lam (.lam (.app (.app (Inline.subst sub t) mk) zero)))

def compile : {k : Kind} → (e : Arms w.frag k) →
    Option {p : Program w.frag k // @Program.Validates w.types _ w.runtime _ p e}
  | .repeat, e => do
    let _ := w.types
    let rules := Ranked.savedRules w
    let ⟨z⟩ ← sameTerm w (Inline.expand rules.templates (e.base (0 : Fin 1))) (empty w.lists)
    let ⟨s⟩ ← sameTerm w (Inline.expand rules.templates e.step) (extend w.lists)
    return ⟨.repeat, validateRepeat w.runtime e w.lists (w.listsLaw on) rules (Ranked.saved_agrees w) z s⟩
  | .generate, e => do
    let _ := w.types
    let ⟨z⟩ ← sameTerm w (Linker.beta (e.base (0 : Fin 1))) (zeroList w.lists)
    let put := combining w.data e.step
    let ⟨s⟩ ← sameTerm w (Linker.beta e.step) (Linker.beta (nextList put))
    return ⟨.generate put, validateGenerate w.runtime e w.lists (w.listsLaw on) put z s⟩
  | .square, e => do
    let _ := w.types
    let ⟨z⟩ ← sameTerm w (Linker.beta (e.base (0 : Fin 2))) initial
    let ⟨o⟩ ← sameTerm w (Linker.beta (e.base (1 : Fin 2))) last
    let t := Linker.beta e.step
    let ⟨(test, key), s⟩ ← operands w t
    let ⟨h⟩ ← halve w on key
    return ⟨.square test, validateSquare w.runtime e w.data (w.dataLaw on) test key z o s h⟩

end Silmaril.Logic.Lem.Recursion.NatMatch
