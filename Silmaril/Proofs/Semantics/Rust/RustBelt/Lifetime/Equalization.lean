module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs

import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
variable {hlc : HasLC} [InvGS_gen hlc GF]
local bi (IProp GF)

theorem lft_incl_static (γ : GName) (κ : Lft) :
    ⊢ lft_incl (GF := GF) γ κ static := by
  iunfold lft_incl
  iintro !>
  isplitl []
  · iintro %q Htok
    imodintro
    iexists (1 : Qp)
    isplitl []
    · iapply lft_tok_static
    · iintro _
      imodintro
      iexact Htok
  · iintro Hd
    icases lft_dead_static γ $$ Hd with ⟨⟩

theorem lft_eternalize (γ : GName) (E : CoPset) (q : Qp) (κ : Lft) :
    ⊢ lft_tok (GF := GF) γ q κ ={E}=∗ lft_incl γ static κ := by
  let reserve : IProp GF := iprop(∃ r : Qp, lft_tok γ r κ)
  iintro Htok
  imod inv_alloc lftN E reserve $$ [Htok] with #Hinv
  · inext
    iunfold reserve
    iexists q
    iexact Htok
  imodintro
  iunfold lft_incl
  iintro !>
  isplitl []
  · iintro %p _
    imod inv_acc (E := ↑lftN) LawfulSet.subset_refl $$ Hinv with ⟨Hreserve, Hclose⟩
    iunfold reserve at Hreserve
    icases Hreserve with >⟨%r, Htok⟩
    have split := (lft_tok_fractional (GF := GF) γ κ).fractional r.half r.half
    rw [Qp.half_add_half] at split
    icases split.mp $$ Htok with ⟨Hlend, Hreserve⟩
    imod Hclose $$ [Hreserve] with _
    · inext
      iunfold reserve
      iexists r.half
      iexact Hreserve
    imodintro
    iexists r.half
    iframe Hlend
    iintro _
    imodintro
    iapply lft_tok_static
  · iintro Hd
    imod inv_acc (E := ↑lftN) LawfulSet.subset_refl $$ Hinv with ⟨Hreserve, _⟩
    iunfold reserve at Hreserve
    icases Hreserve with >⟨%r, Htok⟩
    icases lft_tok_dead γ r κ $$ Htok Hd with ⟨⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
