module

public import Silmaril.Dwarf.Info.GnuViews.Wide.Defs
import Silmaril.Proofs.Dwarf.Info.GnuViews.Wide

/-! # Exact companion checks with retained fixed widths -/

public section
namespace Silmaril.Dwarf.Info.GnuViews.Wide

variable {h : Header} {d : Die} {a : Attribute} {x : Pair} {us : List DebugUnit}

theorem project_iff : project h d a = some x ↔ Applies h d a x :=
  Proofs.Dwarf.Info.GnuViews.Wide.project_iff

/-- In particular, the released location projection works unchanged
on the units of the wider reader. -/
theorem project_lift {old : GnuViews.Pair} :
    project h d a = some (Pair.lift old) ↔ GnuViews.project h d a = some old :=
  Proofs.Dwarf.Info.GnuViews.Wide.project_lift

theorem pair_members (ok : Applies h d a x) :
    x.source ∈ d.attrs ∧ x.companion ∈ d.attrs ∧
      x.source.reference? = none ∧ x.companion.reference? = none :=
  Proofs.Dwarf.Info.GnuViews.Wide.pair_members ok

theorem check_iff : check us ↔ Applicable us :=
  Proofs.Dwarf.Info.GnuViews.Wide.check_iff

theorem check_extends (ok : GnuViews.check us) : check us :=
  Proofs.Dwarf.Info.GnuViews.Wide.check_extends ok

variable {e : Wire.Endian} {src : Sections} {obj : Nat} {sp : Space} {idx : Traversal.Index}

theorem decode_iff : GnuViews.Wide.decode e src obj sp = .ok idx ↔
    Traversal.decode .gnuViewsWide e src obj sp = .ok idx ∧ Applicable idx.units :=
  Proofs.Dwarf.Info.GnuViews.Wide.decode_iff

theorem complete (ok : GnuViews.Wide.decode e src obj sp = .ok idx) :
    Traversal.Complete .gnuViewsWide e src obj sp idx ∧
      ∀ alt, Traversal.Complete .gnuViewsWide e src obj sp alt → Applicable alt.units :=
  Proofs.Dwarf.Info.GnuViews.Wide.complete ok

end Silmaril.Dwarf.Info.GnuViews.Wide
