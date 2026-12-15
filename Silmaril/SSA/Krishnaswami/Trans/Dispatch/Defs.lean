module

public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Dispatch.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Dispatch and tabulation (proofs.md §2.2)

For a label type `L`, the region `d_L(v, t)` (`LTm.dispatch`, defined in `SSA/Trans/Defs.lean`)
jumps to the block of the label record `t : L` selected by the tag `v : |L|`.  Conversely a region
`ρ` with a free variable `w : |L|` is tabulated as a label record `⌊w. ρ⌋_L : L` (`LTm.tab`).

* `LTm.tab`, `LTm.pack`, `LTm.unpack`: the definitions of proofs.md §2.2.
* `LTm.Pure.dispatch`, `LTm.Pure.tab`, `LTm.Pure.pack`, `LTm.Pure.unpack`: purity.
* 2.2(b): `LTm.dispatch_ssubst`, `LTm.dispatch_subst₁` (and the general `LTm.dispatch_ren`,
  `LTm.dispatch_subst`); the analogues for tabulation are `LTm.tab_ren`, `LTm.tab_subst`,
  `LTm.tab_ssubst`.
* 2.2(c): `LEqv.dispatch_congr`, `LEqv.tab_congr` (and `LEqv.dispatch`, which also varies the
  tag, `LEqv.pack_congr`, `LEqv.unpack_congr`).
* 2.2(d): `LEqv.dispatch_tab`.
* 2.2(e): `LEqv.tab_dispatch`.
* 2.2(f): `LEqv.unpack_pack`, `LEqv.pack_unpack`.
* `LEqv.tab_case`, `LEqv.tab_dispatch_arr`: two further consequences, used for proofs.md 6.8.

The variable `w` bound by `⌊w. ρ⌋_L` and by `pack` is the newest variable of the context; "`w` is
not free in `t`" is expressed by weakening `t`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {K K₀ : S.LTy}

/-! ## Definitions -/

/-- `⌊w. ρ⌋_L`: tabulate the region `ρ`, which has a free variable `w : |L|`, as a label record
of type `L` (proofs.md §2.2). -/
def tab : {Γ : Ctx S} → (L : S.LTy) → Reg S (L.erase :: Γ) K → Lbl S Γ K L
  | _, .arr _, ρ => .lam ρ
  | _, .prod L M, ρ =>
      .pair (tab L (ρ.substTop (.inl (.var .z)))) (tab M (ρ.substTop (.inr (.var .z))))
  | _, .top, _ => .top

/-- `pack_L(t) ≡ λw. d_L(w, t)`: a label record as a single block taking the tag. -/
def pack (L : S.LTy) (t : Lbl S Γ K L) : Lbl S Γ K (.arr L.erase) :=
  .lam (dispatch L (.var .z) t.wk)

/-- `unpack_L(t') ≡ ⌊w. t'(w)⌋_L`: a block taking a tag as a label record. -/
def unpack (L : S.LTy) (t' : Lbl S Γ K (.arr L.erase)) : Lbl S Γ K L :=
  tab L (.app t'.wk (.var .z))

end LTm

end SSA
