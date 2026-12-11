module

public import Silmaril.Logic.Lem.Directives.Readback.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims

/-! # Discharging a source printer with an existing native operation law -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback
open Core Elaboration Standard.VerifiedTargets
variable {t : Surface.Target} {ss} {F : Fragment} {q : Names} (d : Standard.Linked t ss)
  (T : Emitted.ClaimTable d.development.world F) (x : Ref F 0)

/-- A specific linked global checked against both sides of one table entry.
This also records the original source declaration through `printer.site`. -/
structure Import where
  printer : TermUse q T.names d.development x.type (T.right x)
  source : letI := d.development.world.types
    (T.left x).value d.development.world.runtime Fin.elim0 =
      printer.source.value d.development.world.runtime Fin.elim0

/-- Reducing a partial application can expose another redex, as in
the pinned Maybe.map. Success of either comparison proves the same law. -/
def compareImplementation (cmp : F.SymbolEq) {s : Scheme} (u v : Body F s) :
    Option (PLift (∀ (D : TypeModel) (M : @Model D F), u.value M = v.value M)) :=
  Linker.compareFunctionsWith cmp u v <|>
    (Linker.compareBodiesWith cmp (s := s) (Linker.beta u) (Linker.beta v)).map fun h =>
      ⟨fun D M => (Linker.beta_value M u).symm.trans ((h.down D M).trans (Linker.beta_value M v))⟩

/-- The expected source implementation comes from the table, not the
replacement's spelling. Compare against the original definition history
before using the independently proved operation law. -/
def certify? (u : TermUse q T.names d.development x.type (T.right x)) :
    Option {c : Import (q := q) d T x // c.printer = u} := do
  let w := d.development.world
  let impl := unfoldTerm d.development.files.extension T.retain u.source
  let ⟨eq⟩ ← compareImplementation w.symbolEq (s := ⟨0, x.type⟩) (T.left x) impl
  let h := unfold_eval d.development.files.extension (Development.adaptedModel d.development).property
    T.retain u.source Fin.elim0 (fun i => i.elim0)
  return ⟨⟨u, (congrFun (eq w.types w.runtime) Fin.elim0).trans h⟩, rfl⟩

variable {d T x} (c : Import (q := q) d T x)

theorem Import.agrees : c.printer.Agrees d.development.world.runtime T.model :=
  c.source.symm.trans (T.law x)

/-- Exactly the remaining operation law in another model. -/
theorem Import.agrees_iff (K : @Model d.development.world.types F) :
    letI := d.development.world.types
    c.printer.Agrees d.development.world.runtime K ↔
      (T.right x).value K Fin.elim0 = (T.right x).value T.model Fin.elim0 :=
  ⟨fun h => h.symm.trans c.agrees, fun h => c.agrees.trans h.symm⟩

def Import.row (K : @Model d.development.world.types F) :=
  TermUse.row d.development.world.runtime K (l := T.left) (r := T.right) x c.printer c.source

theorem Import.of_agrees (K : @Model d.development.world.types F)
    (same : ∀ y ∈ ToHOL.refs (T.right x), Emitted.AgreesAt K T.model y) :
    c.printer.Agrees d.development.world.runtime K := by
  have e := Emitted.eval_expansions (l := Term.global) (M := K) (r := Term.global) (N := T.model)
    (T.right x) same (fun i => i.elim0)
  exact c.agrees.trans ((Linker.eval_beta T.model _ _ _).symm.trans (e.symm.trans (Linker.eval_beta K _ _ _)))

/-- Switch to any model satisfying the scheduled equations for the
native references in this printer. No equation on the linked client is
needed. Use this law with `TermUse.row` and `Expanded.ordered`. -/
theorem Import.transfer (K : @Model d.development.world.types F) {base}
    {rows : List (Emitted.Equation (Emitted.AgreesAt K T.model))}
    (ck : Emitted.Equation.check T.compare base rows (ToHOL.refs (T.right x)))
    (inputs : ∀ y ∈ base, Emitted.AgreesAt K T.model y) (laws : ∀ row ∈ rows, row.holds) :
    c.printer.Agrees d.development.world.runtime K :=
  c.of_agrees K (Emitted.Equation.discharge ck inputs laws)

end Silmaril.Logic.Lem.Directives.Readback
