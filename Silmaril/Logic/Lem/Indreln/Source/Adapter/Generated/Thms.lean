module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Meaning
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Generated

/-! # Constructor, checker and function correctness in the designated model -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation
open Elaboration (Scope World Key)

variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} (b : Linked E w s rs rules)
variable {T : TypeModel} (C : Carriers b T) (M : Model w.frag)
  (δ : TyEnv b.ps.length) (eqs : EqualArgs T b.sig δ)
  (level : Fin rs.length → Nat) (hm : ModesReady b) (hp : Totality.Checked b M level δ eqs)

theorem evaluate_correct (x : Item b) :
    Meaning b C M δ x (evaluate b C M δ eqs level hm hp x) :=
  Proofs.evaluate_correct b C M δ eqs level hm hp x

/-- Once the nominal carriers are fixed, the rule semantics determines
every generated value, including optional choice and list multiplicity. -/
theorem meaning_unique (x : Item b) {f g : Val δ x.type}
    (hf : Meaning b C M δ x f) (hg : Meaning b C M δ x g) : f = g :=
  Proofs.meaning_unique b C M δ x hf hg

theorem checker_exact (i : Fin rs.length) (h : (rs.get i).check.isSome)
    {f : Val δ (Item.checker (b := b) i h).type}
    (ok : Meaning b C M δ (.checker i h) f) (xs : Args T b.sig δ i) :
    (∃ v, (C.results.maybeAt δ _).symm (f v) = some (bundle C.results δ (b.sig i).types xs)) ↔
      xs ∈ b.block.denotes M δ i :=
  Proofs.checker_exact b C M δ i h ok xs

/-- Check a specific generated constructor. For a leaf the child obligation
is empty. A true guard then returns exactly the instantiated rule head. -/
theorem checker_node (k : Slot b.block) (h : (rs.get (clause b.block k).head.rel).check.isSome)
    {make : Val δ (Item.ctor (b := b) k (b.deps.1 _ h)).type}
    {test : Val δ (Item.checker (b := b) _ h).type}
    (hm : Meaning b C M δ (.ctor k (b.deps.1 _ h)) make) (ht : Meaning b C M δ (.checker _ h) test)
    (ρ : Env δ (clause b.block k).locals.types)
    (sub : ∀ j, Witness T δ b.block (child (clause b.block k) j).rel)
    (out : Val δ (bundleTy (b.sig (clause b.block k).head.rel).types)) :
    let r := clause b.block k
    let v := Curried.uncurry δ (childTypes b k) (witnessTy b r.head.rel)
      (Curried.uncurry δ r.locals.types _ make ρ) (subValues b C k (b.deps.1 _ h) sub)
    (C.results.maybeAt δ _).symm (test v) = some out ↔
      guards M δ ρ r.premise = true ∧ (∀ j, Valid M (sub j) ((child r j).fact M δ ρ).2) ∧
        bundle C.results δ (b.sig r.head.rel).types (r.head.fact M δ ρ).2 = out :=
  Proofs.checker_node b C M δ k h hm ht ρ sub out

/-- Compare the *returned tuples* of the actual child checkers, in
premise order. The fields need not already be known to be valid. -/
theorem checker_equation (values : (x : Item b) → Val δ x.type)
    (ok : ∀ x, Meaning b C M δ x (values x)) (k : Slot b.block)
    (h : (rs.get (clause b.block k).head.rel).check.isSome)
    (ρ : Env δ (clause b.block k).locals.types) (vs : Env δ (childTypes b k))
    (out : Val δ (bundleTy (b.sig (clause b.block k).head.rel).types)) :
    let r := clause b.block k
    let v := Curried.uncurry δ (childTypes b k) (witnessTy b r.head.rel)
      (Curried.uncurry δ r.locals.types _ (values (.ctor k (b.deps.1 _ h))) ρ) vs
    (C.results.maybeAt δ _).symm (values (.checker _ h) v) = some out ↔
      guards M δ ρ r.premise = true ∧
      (∀ j, (C.results.maybeAt δ _).symm (values (.checker _ ((b.deps.2 k j).2 h)) (vs j)) =
        some (bundle C.results δ (b.sig (child r j).rel).types ((child r j).fact M δ ρ).2)) ∧
      bundle C.results δ (b.sig r.head.rel).types (r.head.fact M δ ρ).2 = out :=
  Proofs.checker_equation b C M δ values ok k h ρ vs out

theorem encodeRow_injective (i : Fin rs.length) (j : Functions rs i)
    (hw : AllowedMode b i j) (xs ys : Args T b.sig δ i) (u v : Witness T δ b.block i)
    (h : encodeRow b C i j hw ((b.mode i j).pack xs u) =
      encodeRow b C i j hw ((b.mode i j).pack ys v)) :
    (b.mode i j).pack xs u = (b.mode i j).pack ys v :=
  Proofs.encodeRow_injective b C δ i j hw xs ys u v h

/-- A single covered leaf with an applicable assignment contributes
exactly one list row, including its multiplicity, at any instance. -/
theorem list_leaf (k : Slot b.block) (j : Functions rs (clause b.block k).head.rel)
    (one : List.finRange b.block.rules.length = [k])
    (leaf : (calls (clause b.block k).premise).length = 0)
    (hl : (b.mode _ j).choice = .list) (hc : (b.mode _ j).Covered b.block)
    (hw : AllowedMode b _ j) {f : Val δ (Item.fn (b := b) _ j).type}
    (hf : Meaning b C M δ (.fn _ j) f)
    (xs : Env δ (Positions.types (b.mode _ j) true)) (ρ : Env δ (clause b.block k).locals.types)
    (ok : Applicable M (clause b.block k) ((b.mode _ j).inputs (Positions.expand (b.mode _ j) true xs)) ρ) :
    let r := clause b.block k
    let mode := b.mode _ j
    let u := Witness.node k ρ (fun a => (a.cast leaf).elim0)
    Curried.uncurry δ (Positions.types mode true) (wrapTy (payloadTy b _ j) mode.choice) f xs =
      encodeResult C.results (payloadTy b _ j) (encodeRow b C _ j hw) mode.choice
        (hl.symm ▸ [mode.pack (r.head.fact M δ ρ).2 u]) :=
  Proofs.list_leaf b C M δ k j one leaf hl hc hw hf xs ρ ok

theorem function_spec (i : Fin rs.length) (j : Functions rs i)
    {f : Val δ (Item.fn (b := b) i j).type} (h : Meaning b C M δ (.fn i j) f)
    (ys : (b.mode i j).Tuple T δ true) :
    let m := b.mode i j
    ∃ (hw : AllowedMode b i j) (v : Mode.Result (m.Payload T δ b.block) m.choice),
      Curried.uncurry δ (Positions.types m true) (wrapTy (payloadTy b i j) m.choice) f
        (Positions.pack m true ys) = encodeResult C.results (payloadTy b i j) (encodeRow b C i j hw) m.choice v ∧
      (∀ a ∈ Mode.observe m.choice v, ∃ xs ∈ b.block.denotes M δ i, ∃ u,
        m.project true xs = ys ∧ Valid M u xs ∧ m.pack xs u = a) ∧
      (Mode.observe m.choice v ≠ [] ↔ ∃ xs ∈ b.block.denotes M δ i, m.project true xs = ys) ∧
      (m.choice = .list → ∀ zs, zs ∈ (Mode.observe m.choice v).map Prod.fst ↔
        ∃ xs ∈ b.block.denotes M δ i, m.project true xs = ys ∧ m.project false xs = zs) :=
  Proofs.function_spec b C M δ i j h ys

end Silmaril.Logic.Lem.Indreln.Source.Adapter
