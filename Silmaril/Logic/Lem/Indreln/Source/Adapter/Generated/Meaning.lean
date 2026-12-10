module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Mode.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality.Thms

/-! # Required meanings for every generated Core value -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation
open Elaboration (Scope World Key)

variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} (b : Linked E w s rs rules)

variable {T : TypeModel} (C : Carriers b T) (M : Model w.frag)
  (δ : TyEnv b.ps.length) (eqs : EqualArgs T b.sig δ)

/-- Each constructor builds exactly its own node, including all ordered
fields. Checking returns the full tuple or failure. Function rows must
account for precisely the successful derivations at the given inputs.
This rule judgment uses neither a search procedure nor a decision procedure
for equality. -/
def Meaning : (x : Item b) → Val δ x.type → Prop
  | .ctor k hw, f =>
    let r := clause b.block k
    let result := witnessTy b r.head.rel
    ∀ ρ sub, Curried.uncurry δ (childTypes b k) result
      (Curried.uncurry δ r.locals.types (Ty.arrows (childTypes b k) result) f ρ)
      (subValues b C k hw sub) = C.wit δ _ hw (.node k ρ sub)
  | .checker i h, f =>
    let ts := (b.sig i).types
    ∀ v out, (C.results.maybeAt δ (bundleTy ts)).symm (f (C.wit δ i (b.deps.1 i h) v)) = some out ↔
      ∃ xs, Valid M v xs ∧ bundle C.results δ ts xs = out
  | .fn i j, f =>
    let m := b.mode i j
    ∃ hw : AllowedMode b i j, ∀ inputs, ∃ rows v,
      (∀ a, a ∈ rows ↔ ∃ xs u, m.project true xs = Positions.expand m true inputs ∧
        Valid M u xs ∧ m.pack xs u = a) ∧
      (∃ h, ∀ d ≥ h, m.rowsAt M b.block d (Positions.expand m true inputs) = rows) ∧
      Mode.select (decide (b.block.rules.map (fun r => r.head.rel)).Nodup) rows m.choice = .ok v ∧
      Curried.uncurry δ (Positions.types m true) (wrapTy (payloadTy b i j) m.choice) f
        inputs = encodeResult C.results (payloadTy b i j) (encodeRow b C i j hw) m.choice v

variable (level : Fin rs.length → Nat) (hm : ModesReady b)
  (hp : Totality.Checked b M level δ eqs)

def success {α} (e : Except Failure α) (h : ∃ a, e = .ok a) : α :=
  match e, h with
  | .ok a, _ => a
  | .error _, h => False.elim (h.elim fun _ eq => nomatch eq)

theorem success_ok {α} (e : Except Failure α) (h : ∃ a, e = .ok a) : e = .ok (success e h) := by
  obtain ⟨_, rfl⟩ := h
  rfl

def evaluate : (x : Item b) → Val δ x.type
  | .ctor k hw =>
    let r := clause b.block k
    Curried.curry δ r.locals.types _ fun ρ =>
      Curried.curry δ (childTypes b k) _ fun vs =>
        C.wit δ _ hw (.node k ρ (fun j => (C.wit δ _ ((b.deps.2 k j).1 hw)).symm (vs j)))
  | .checker i h =>
    fun v => C.results.maybeAt δ (bundleTy (b.sig i).types)
      ((check M eqs ((C.wit δ i (b.deps.1 i h)).symm v)).map (bundle C.results δ (b.sig i).types))
  | .fn i j =>
    let m := b.mode i j
    Curried.curry δ (Positions.types m true) _ fun xs =>
      let ys := Positions.expand m true xs
      let v := success _ (Totality.mode_total b M δ eqs level hm hp i j ys)
      encodeResult C.results (payloadTy b i j) (encodeRow b C i j (hm i j).1) m.choice v

end Silmaril.Logic.Lem.Indreln.Source.Adapter
