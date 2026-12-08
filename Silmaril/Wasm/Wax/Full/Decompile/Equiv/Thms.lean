module

public import Silmaril.Wasm.Wax.Full.Decompile.Equiv.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreePipeline.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Equiv

@[expose] public section

/-! # Source equivalence, injectivity and images from production round trips

**Abstract (any fragment).** From `RoundTripOn back forth K` alone:
* `image`: every target in `K` is compiled from some source;
* `back_injOn`: the back map is injective on `K`;
* `sameOutput_refl/symm/trans`: `SameOutput` is an equivalence on the sources that compile;
* `normal_sameOutput`: a source compiling into `K` is equivalent to its normal form, a fixed
  point of `normal?`;
* `sameOutput_iff_normal`: on sources compiling into `K`, equivalence is exactly equality of
  normal forms (injectivity up to `SameOutput`);
* `back_image_iff`: the sources the back map reaches on `K` are exactly those that compile into
  `K` and are their own back image;
* `roundTripOn_or`, `roundTripOn_mono`: classes combine and restrict.

**Production instances**, from the existing pipeline theorems `Param.pipeline_ctreeMod` and
`Param.pipeline_bt` (`RoundTrip.pipeline = sourcePrefix` then `compileCore`):
* `roundTripOn_ctree`, `roundTripOn_btree`, and `roundTripOn_production` for their union.

**Scope.**
* Both classes are bounded by production fuel (`ctreeClass`, `btreeClass`), so these results
  hold only within that bound. No claim is made for larger trees.
* The equivalence is the one compilation induces. It is not sugar equivalence, and nothing
  semantic is claimed.
* The back map is `sourcePrefix` (decompile, render, parse) on Core modules. Byte entry is not
  included here.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Equiv

section Abstract

variable {α β ε ε' : Type} {back : β → Except ε α} {forth : α → Except ε' β} {K : β → Prop}

/-- Every target in `K` is compiled from some source. -/
theorem image (h : RoundTripOn back forth K) {b : β} (hb : K b) : ∃ a, forth a = .ok b :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.image h hb

/-- The back map is injective on `K`. -/
theorem back_injOn (h : RoundTripOn back forth K) {b b' : β} (hb : K b) (hb' : K b')
    (he : back b = back b') : b = b' :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.back_injOn h hb hb' he

theorem sameOutput_refl {a : α} {b : β} (ha : forth a = .ok b) : SameOutput forth a a :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.sameOutput_refl ha

theorem sameOutput_symm {a a' : α} (h : SameOutput forth a a') : SameOutput forth a' a :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.sameOutput_symm h

theorem sameOutput_trans {a a' a'' : α} (h₁ : SameOutput forth a a')
    (h₂ : SameOutput forth a' a'') : SameOutput forth a a'' :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.sameOutput_trans h₁ h₂

/-- A source compiling into `K` is equivalent to its normal form, which is a fixed point. -/
theorem normal_sameOutput (h : RoundTripOn back forth K) {a : α} {b : β}
    (ha : forth a = .ok b) (hb : K b) :
    ∃ a₀, back b = .ok a₀ ∧ normal? back forth a = some a₀ ∧ SameOutput forth a a₀ ∧
      normal? back forth a₀ = some a₀ :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.normal_sameOutput h ha hb

/-- **Injectivity up to equivalence**: on sources compiling into `K`, equivalence is exactly
equality of normal forms. -/
theorem sameOutput_iff_normal (h : RoundTripOn back forth K) {a a' : α} {b b' : β}
    (ha : forth a = .ok b) (hb : K b) (ha' : forth a' = .ok b') (hb' : K b') :
    SameOutput forth a a' ↔ normal? back forth a = normal? back forth a' :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.sameOutput_iff_normal h ha hb ha' hb'

/-- The back map's image on `K`: exactly the sources that compile into `K` and are their own
back image. -/
theorem back_image_iff (h : RoundTripOn back forth K) (a : α) :
    (∃ b, K b ∧ back b = .ok a) ↔ (∃ b, K b ∧ forth a = .ok b ∧ back b = .ok a) :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.back_image_iff h a

theorem roundTripOn_or {K₁ K₂ : β → Prop} (h₁ : RoundTripOn back forth K₁)
    (h₂ : RoundTripOn back forth K₂) : RoundTripOn back forth (fun b => K₁ b ∨ K₂ b) :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.roundTripOn_or h₁ h₂

theorem roundTripOn_mono {K₁ K₂ : β → Prop} (h : RoundTripOn back forth K₂)
    (hk : ∀ b, K₁ b → K₂ b) : RoundTripOn back forth K₁ :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.roundTripOn_mono h hk

end Abstract

/-! ## Production instances -/

/-- Constant-tree modules round-trip through production decompile and compile
(`Param.pipeline_ctreeMod`). -/
theorem roundTripOn_ctree (t : Silmaril.Wasm.IntType) :
    RoundTripOn RoundTrip.sourcePrefix RoundTrip.compileCore (ctreeClass t) :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.roundTripOn_ctree t

/-- Rotation-free `BTree` modules round-trip (`Param.pipeline_bt`). -/
theorem roundTripOn_btree (t : Silmaril.Wasm.IntType) :
    RoundTripOn RoundTrip.sourcePrefix RoundTrip.compileCore (btreeClass t) :=
  Proofs.Wasm.Wax.Full.Decompile.Equiv.roundTripOn_btree t

/-- Both production classes together. -/
theorem roundTripOn_production (t : Silmaril.Wasm.IntType) :
    RoundTripOn RoundTrip.sourcePrefix RoundTrip.compileCore
      (fun m => ctreeClass t m ∨ btreeClass t m) :=
  roundTripOn_or (roundTripOn_ctree t) (roundTripOn_btree t)

/-- **Image.** Every module of the two classes is the production compilation of a source,
namely its own decompiled, rendered and parsed form. -/
theorem compileCore_image (t : Silmaril.Wasm.IntType) {m : Silmaril.Wasm.Module}
    (hm : ctreeClass t m ∨ btreeClass t m) :
    ∃ p, RoundTrip.sourcePrefix m = .ok p ∧ RoundTrip.compileCore p = .ok m :=
  roundTripOn_production t m hm

/-- **Injectivity.** Production `sourcePrefix` is injective on the two classes. -/
theorem sourcePrefix_injOn (t : Silmaril.Wasm.IntType) {m m' : Silmaril.Wasm.Module}
    (hm : ctreeClass t m ∨ btreeClass t m) (hm' : ctreeClass t m' ∨ btreeClass t m')
    (he : RoundTrip.sourcePrefix m = RoundTrip.sourcePrefix m') : m = m' :=
  back_injOn (roundTripOn_production t) hm hm' he

/-- **Injectivity up to equivalence.** Two Wax sources whose production compilations land in
the classes are compilation-equivalent exactly when their normal forms are equal. -/
theorem sameOutput_iff_normal_production (t : Silmaril.Wasm.IntType) {p p' : Module Loc}
    {m m' : Silmaril.Wasm.Module} (hp : RoundTrip.compileCore p = .ok m)
    (hm : ctreeClass t m ∨ btreeClass t m) (hp' : RoundTrip.compileCore p' = .ok m')
    (hm' : ctreeClass t m' ∨ btreeClass t m') :
    SameOutput RoundTrip.compileCore p p' ↔
      normal? RoundTrip.sourcePrefix RoundTrip.compileCore p =
        normal? RoundTrip.sourcePrefix RoundTrip.compileCore p' :=
  sameOutput_iff_normal (roundTripOn_production t) hp hm hp' hm'

/-- The classes are not empty: the existing representative `bRight` is a member, so the
production corollaries apply to it. -/
theorem btreeClass_bRight : btreeClass .i64 (Param.bMod .i64 Param.bRight) :=
  ⟨Param.bRight, by decide, by decide, rfl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Equiv
