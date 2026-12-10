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

theorem encodeRow_injective (i : Fin rs.length) (j : Functions rs i)
    (hw : AllowedMode b i j) (xs ys : Args T b.sig δ i) (u v : Witness T δ b.block i)
    (h : encodeRow b C i j hw ((b.mode i j).pack xs u) =
      encodeRow b C i j hw ((b.mode i j).pack ys v)) :
    (b.mode i j).pack xs u = (b.mode i j).pack ys v :=
  Proofs.encodeRow_injective b C δ i j hw xs ys u v h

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
