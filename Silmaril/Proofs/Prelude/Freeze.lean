module

public import Silmaril.Prelude.Freeze.Defs
public import Mathlib.Order.Monotone.Defs
import Silmaril.Prelude.Definedness.Thms

/-! Proofs for `Silmaril.Prelude.Freeze.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.Freeze

open Silmaril Silmaril.Freeze

universe u v

variable {Src : Type u} {Dst : Type v}

theorem ext_of_laws [HasDefinedness Src] [HasUndef Src] {F G : Freeze Src Dst} {ι : Dst → Src}
    (hι : Function.Injective ι) (hU : UniqueUndefined Src) {c : Dst}
    (hFP : PreservesDefined (F := F) ι) (hGP : PreservesDefined (F := G) ι)
    (hFc : FreezesUndefTo (F := F) c) (hGc : FreezesUndefTo (F := G) c) : F = G := by
  obtain ⟨f⟩ := F
  obtain ⟨g⟩ := G
  congr
  funext s
  by_cases hs : IsDefined s
  · exact hι ((hFP s hs).trans (hGP s hs).symm)
  · have hsu : s = undef := (UniqueUndefined.isUndefined_iff hU).1 hs
    subst hsu
    exact hFc.trans hGc.symm

theorem monotone_of_undefined_isolated [HasDefinedness Src] [Preorder Src] [Preorder Dst]
    [F : Freeze Src Dst] (hi : ∀ u : Src, IsUndefined u → IsIsolated u)
    (hD : MonotoneOn (F.freeze) {s | IsDefined s}) : Monotone (F.freeze) := by
  intro a b hab
  by_cases heq : b = a
  · exact heq ▸ le_rfl
  by_cases ha : IsDefined a
  · by_cases hb : IsDefined b
    · exact hD ha hb hab
    · exact absurd hab (hi b hb a (Ne.symm heq)).2
  · exact absurd hab (hi a ha b heq).1

end Silmaril.Proofs.Prelude.Freeze
