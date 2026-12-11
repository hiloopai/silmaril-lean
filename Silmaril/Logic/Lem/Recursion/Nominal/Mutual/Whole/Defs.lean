module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Positions
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching

/-! # Whole declaration contract for simultaneous nominal equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v}

/-- Evidence at one transition of the script. Public keys, schemes,
constructor imports and source readback all refer to the same group. -/
structure Group (P : Datatype.Adapter.Prepared) (t : Surface.Target) (f : Extension w v)
    (s : Scope) (d : Surface.Decl) (p : Publication) where
  enabled : ∃ r, w.rules = some r ∧ r.target = t
  layout : Layout P t s d.val
  publication : p = layout.publication
  fresh : layout.family.Available s w.frame
  imports : ∀ i, (layout.family.member i).imported w.frame
  mapping : Mapping layout.family w.frame
  terms : layout.Terms w.frag
  lowered : ∀ i c, (layout.premise terms i c).Lowered (w := w)
  realization : layout.family.G.Realizes w.types
  exports : Exports w.frame v.frame s (layout.code terms) realization
  source : Written.Capture layout w.frame terms
  heads : Heads (w := w) layout.rows source.trees

/-- The family at each occurrence is exactly the monomorphic context
determined by the checked group and the original binders. -/
def contract (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Reconstruction.Whole.Contract :=
  fun f s d p q => ∃ g : Group P t f s d p, q = plan g.layout g.heads

noncomputable def Group.installation (g : Group P t f s d p) :
    Reconstruction.Whole.Installation (contract P t) f s d p :=
  ⟨plan g.layout g.heads, ⟨g, rfl⟩, trees g.layout g.heads⟩

/-- Require the chosen trees, not just the existence of other trees
at the same types. This law also applies under a union of contracts. -/
def Matches (P : Datatype.Adapter.Prepared) (t : Surface.Target) {C : Reconstruction.Whole.Contract} :
    Reconstruction.Whole.Contract.Law C :=
  fun {_ _ f s d p} a => ∃ g : Group P t f s d p,
    a.plan = g.installation.plan ∧ HEq a.trees g.installation.trees

theorem Group.matches (g : Group P t f s d p) : Matches P t g.installation := ⟨g, rfl, .rfl⟩

/-- The equations of the original operands on candidate functions.
Read the preceding globals in the reduct along this very extension. -/
def Group.Equations (g : Group P t f s d p) (δ : TyEnv 0) (b : g.layout.family.Table (I := w.types) δ) : Prop :=
  Satisfies g.heads (@Model.reduct w.types _ _ f.hom (v.runtimeAt f.types_eq)) δ
    (g.source.meaning δ) g.realization b

def Group.published (g : Group P t f s d p) (δ : TyEnv 0) :=
  table δ (v.runtimeAt g.exports.same) g.exports.symbol

theorem Group.exact (g : Group P t f s d p) (δ : TyEnv 0) (b : g.layout.family.Table (I := w.types) δ) :
    g.Equations δ b ↔ b = g.published δ := by
  unfold Equations Group.published
  erw [satisfies_iff, f.runtime_reduct, g.exports.unique]
  exact g.source.equations_iff g.realization δ b

/-- Transport observations without changing any earlier body or binder. -/
theorem Group.after {z : World} (g : Group P t f s d p) (e : Extension v z) (δ : TyEnv 0)
    (b : g.layout.family.Table (I := w.types) δ) :
    let pub := g.exports.after e
    g.Equations δ b ↔ b = table δ (z.runtimeAt pub.same) pub.symbol := by
  dsimp only
  erw [g.exact, Group.published, g.exports.unique, (g.exports.after e).unique]

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
