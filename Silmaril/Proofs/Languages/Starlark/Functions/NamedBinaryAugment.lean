module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Lists.BinaryConcat.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.NamedBinaryAugment

open Silmaril.Languages.Starlark (Binding)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)

theorem finish_iff (target : Binding) (left right : Array UInt8) (reached : State) (out : Outcome Flow) :
    finishNameAugment true .add target (.bytes left) (.ok (.bytes right) reached) = out ↔
      ∃ result, BinaryConcat.Joins reached left right result ∧
        (result.resume fun joined next => .ok .next (next.write target joined)) = out := by
  change Outcome.resume (BinaryConcat.join left right reached) _ = out ↔ _
  constructor
  · intro eq
    exact ⟨_, (BinaryConcat.joins_iff ..).mpr rfl, eq⟩
  · rintro ⟨result, joined, eq⟩
    rw [(BinaryConcat.joins_iff ..).mp joined]
    exact eq

end Silmaril.Proofs.Languages.Starlark.Functions.NamedBinaryAugment
