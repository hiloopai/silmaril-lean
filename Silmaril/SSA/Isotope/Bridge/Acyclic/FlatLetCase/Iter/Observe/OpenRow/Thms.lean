module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenRow.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenRow

/-! # Specializing open row certificates

**Commutation** (`inlineC_bsubst'`). Suppose the inlining substitution `θ`
of the captures specializes under `τ` to closed values `σ`. Then
specializing capture-aware inlined code equals closed inlining (#8050's
`Flat.inlineAt`) of the specialized continuation into the specialized
segment. The equation is syntactic. The proof composes substitutions
(`Flat.bsubst_comp`) and uses `Tm.lift` on closed terms.

**Certificates transport intact** (`ORowChain.spec_*'`). Take an open
certificate `o` and typed closed images `s` of the captures. Then
`o.spec s` is a closed `RowChain`, and:
- its code is the specialized open code (`spec_code'`), including inlined
  tails that read captures directly;
- its intermediate segments are the specialized segments, so its depth is
  `o`'s depth (`spec_mids_length'`);
- its segments stay one-request under operation-free values
  (`spec_oneRequest'`);
- its intermediate types are unchanged, so they stay enumerations
  (`spec_enum'`).

Every segment's newest variable stays its parameter (`DerivSubst.up`).

**Not covered.** Captures are read-only SSA values, not writable registers.
Silent blocks and mixed signatures are not treated.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.LocallyNameless (DerivSubst)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty

/-- **Specialization commutes with capture-aware inlining.** -/
theorem inlineC_bsubst' {Φ : Type} {blocks exits c : Nat} (K : Flat Φ (blocks + exits) (c + 1))
    (σ : Fin c → LTm Φ 0) {m m' : Nat} (τ : Fin m → LTm Φ m') (θ : Fin c → LTm Φ m) (s : Flat Φ (1 + exits) m)
    (h : ∀ j, (θ j).bsubst τ = (σ j).bsubst Fin.elim0) :
    (Flat.inlineC K θ s).bsubst τ = Flat.inlineAt (K.bsubst (LetCase.LocallyNameless.Tm.upSub σ)) (s.bsubst τ) :=
  inlineC_bsubst K σ τ θ s h

/-- Substitutions on flat code compose. -/
theorem Flat.bsubst_comp' {Φ : Type} {labels n m k : Nat} (σ : Fin n → LTm Φ m) (θ : Fin m → LTm Φ k)
    (f : Flat Φ labels n) : (f.bsubst σ).bsubst θ = f.bsubst (fun i => (σ i).bsubst θ) :=
  Flat.bsubst_comp σ θ f

namespace ORowChain

variable {α Φ : Type} [HasTy Φ (Ty α)] {exits c blocks : Nat} {β : BoundCtx (Ty α) c}
  {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {σ : Fin c → LTm Φ 0}
  (s : DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β BoundCtx.nil σ)

/-- **The specialized certificate certifies the specialized row.** -/
theorem spec_code' {A : Ty α} (o : ORowChain Φ β R D A) :
    (o.spec s).code = o.code.bsubst (LetCase.LocallyNameless.Tm.upSub σ) :=
  spec_code s o

theorem spec_mids' {A : Ty α} (o : ORowChain Φ β R D A) :
    (o.spec s).mids = o.mids.map (Flat.bsubst (LetCase.LocallyNameless.Tm.upSub σ)) :=
  spec_mids s o

/-- **Depth is preserved.** -/
theorem spec_mids_length' {A : Ty α} (o : ORowChain Φ β R D A) : (o.spec s).mids.length = o.mids.length := by
  rw [spec_mids, List.length_map]

theorem spec_oneRequest' (hσ : ∀ i, opFree (σ i) = true) {A : Ty α} (o : ORowChain Φ β R D A)
    (h : o.OneRequest) : (o.spec s).OneRequest :=
  spec_oneRequest s hσ o h

theorem spec_enum' {A : Ty α} (o : ORowChain Φ β R D A) (h : o.Enum) : (o.spec s).Enum :=
  spec_enum s o h

end ORowChain

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
