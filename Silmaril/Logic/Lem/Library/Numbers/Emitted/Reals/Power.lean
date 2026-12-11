module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Installed
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Native
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Installed
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Source
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Native

/-! # Check the actual methods and extend the real interpreter with the linked power -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core Recursion Standard.VerifiedTargets
variable {t ss} (d : Standard.Linked t ss)

theorem Site.solution {a} (s : Site d.development.world a) (q : s.Checked) :
    source d s.term = Signed.run (source d (s.program q).initial)
      (source d (s.program q).mul) (source d (s.program q).div) :=
  Proofs.solution d s q

private theorem atTypes {w : Elaboration.World} {T a} (h : w.types = T)
    {x y : Closed w.frag a}
    (e : @Term.value _ w.types _ _ w.runtime x Fin.elim0 = @Term.value _ w.types _ _ w.runtime y Fin.elim0) :
    @Term.value _ T _ _ (w.runtimeAt h) x Fin.elim0 = @Term.value _ T _ _ (w.runtimeAt h) y Fin.elim0 := by
  cases h; exact e

/-- Expand ordinary bodies and project the actual dictionary field. -/
def reduceAt {a : Ty 0} (keep : Selection) (x : Closed d.development.world.frag (binary a)) :
    {v : Closed d.development.world.frag (binary a) // source d v = source d x} :=
  let v := unfoldTerm d.development.files.extension keep x
  let r := Ranked.projections d.development.world (by rw [d.development.files.extension.rules_eq]; rfl) 8 v
  ⟨r.val, by exact (atTypes (types d) r.property).trans (Proofs.expand_eq keep x)⟩

def methodAt? {a : Ty 0} (keep : Selection) (x y : Closed d.development.world.frag (binary a)) :
    Option (PLift (source d x = source d y)) := do
  let r := reduceAt d keep x
  let e ← Directives.Linker.compareBodiesWith (s := ⟨0, binary a⟩) d.development.world.symbolEq r.val y
  return ⟨r.property.symm.trans (congrFun (e.down _ _) Fin.elim0)⟩

abbrev reduce := reduceAt (a := R) d retain
abbrev method? := methodAt? (a := R) d retain

def powerKey : Elaboration.Key := ["Num","realPowInteger"]

/-- Evidence in the actual link, down to the checked pre-install body.
Only the initial value is tested at a point. The method checks compare terms. -/
structure Power where
  pos : Position d.development.files.extension
  found : d.development.world.lookup powerKey = some ⟨_,pos.site.symbol⟩
  checked : pos.site.Checked
  accepted : pos.site.check = some checked
  one : (rat? d (bindings d) (pos.site.program checked).initial).map Subtype.val = some 1
  mul : Binding d (.arith .mult)
  div : Binding d .div
  product : (method? d (pos.site.program checked).mul mul.term).isSome
  quotient : (method? d (pos.site.program checked).div div.term).isSome

def power? : Option (Power d) := do
  let some pub := Shallow.value? d.development powerKey ⟨0,powTy⟩ | none
  let some mul := binding? d (.arith .mult) | none
  let some div := binding? d .div | none
  (positions d.development.files.extension).findSome? fun pos => do
    let s := pos.site
    let some same := d.development.world.symbolEq _ pub.symbol s.symbol | none
    let some q := s.check.attach | none
    let v := s.program q.val
    if h : pub.key = powerKey ∧ (rat? d (bindings d) v.initial).map Subtype.val = some 1 ∧
        (method? d v.mul mul.term).isSome ∧ (method? d v.div div.term).isSome then
      have lookup := (congrArg d.development.world.lookup h.1.symm).trans pub.found
      return ⟨pos, (by rw [same.down] at lookup; exact lookup), q.val, q.property, h.2.1,
        mul,div,h.2.2.1,h.2.2.2⟩
    else none

variable {d} (p : Power d)

theorem Power.initial : source d (p.pos.site.program p.checked).initial = (1 : ℝ) := by
  obtain ⟨z,_,e⟩ := Option.map_eq_some_iff.mp p.one
  exact (eq_of_heq z.property).trans (by rw [e, Rat.cast_one])

theorem Power.eq : source d p.pos.site.term = fun (b : ℝ) (e : Int) => b ^ e := by
  rw [Site.solution d _ p.checked, p.initial, ((method? d _ _).get p.product).down, p.mul.eq,
    ((method? d _ _).get p.quotient).down, p.div.eq]
  exact Signed.run_real

/-- The interpreted signed power in the emitted table agrees on every
real base and integer exponent, including a zero base. -/
theorem Power.native_eq :
    source d p.pos.site.term = Symbol.zpow.run (t == .isabelle) := p.eq

def Power.inputs : Inputs d :=
  ⟨bindings d, some ⟨p.pos.site.term, Symbol.zpow.image (t == .isabelle), by rw [p.eq]; exact Proofs.zpow⟩⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
