module

public import Silmaril.Logic.Lem.Library.Standard.Thms

/-! # A natural numeral in a preceding Standard world -/

public section
namespace Silmaril.Logic.Lem.Library.Standard.Numeral
open Core Elaboration

abbrev op : Library.Adapter.Symbol := .scalar (.fromNumeral .nat)

@[expose] def publishes : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key op.name = op.key ∧ p = op.publication)
  | _ => false

variable {t : Surface.Target} {ss : Sources}
private abbrev Prior (w : World) := Σ v, Extension w v

private def before {u v w : World} {js : List Job} (hit : Job → Bool) (f : Extension u w) :
    Code w js v → Option (Prior u)
  | .install (s := s) (d := d) (p := p) i _ rest =>
    if hit (.install s d p) then some ⟨w, f⟩ else before hit (f.comp i.extension) rest
  | .done _ => none
  | .defn (k := k) (ns := ns) (spec := sp) (e := e) sig val _ fresh rest =>
    if hit (.definition k ns sp e) then some ⟨w, f⟩ else
      before hit (f.comp (.add _ _ sig.scheme val.term fresh.1 _)) rest
  | .claim _ rest => before hit f rest

private def prior? {t reg out u v w fs} (hit : Job → Bool) (f : Extension u w) :
    Files t reg w fs out v → Option (Prior u)
  | .nil .. => none
  | .cons a rest => before hit f a.code <|> prior? hit (f.comp a.code.extension) rest

abbrev Prefix (d : Standard.Linked t ss) := Σ v, Extension (World.start d.prepared.rules d.prepared.types) v

/-- Propose the world preceding the first matching job. The caller
compares the observed value with the actual named body separately. -/
def locate (d : Standard.Linked t ss) (site : Job → Bool) : Option (Prefix d) :=
  prior? site (.id _) d.development.files

private def lib (d : Standard.Linked t ss) (pre : Prefix d) :
    Library.Adapter.Imports _ pre.1
      (pre.2.types_eq.trans d.prepared.scalars.eq_types.symm) :=
  let p := d.prepared
  let ext := pre.2
  let i := p.scalarPart p.expressionPart
  let j : Component (Library.Adapter.rules t p.types) p.rules (Library.Scalar.types p.types) :=
    Eq.ndrec (motive := fun D => Component (Library.Adapter.rules t p.types) p.rules D) i p.scalars.eq_types.symm
  includeThrough (j.includes ext.rules_eq (ext.types_eq.trans p.scalars.eq_types.symm))
    (Library.Adapter.ownBasis _ _)

private abbrev ctx : Ctx 0 0 := Fin.elim0

private def lit (d : Standard.Linked t ss) (pre : Prefix d) (k : Nat) :
    Term pre.1.frag ctx Library.Scalar.numeral :=
  letI := Library.Scalar.types d.prepared.types
  (Library.Scalar.payload k).map (lib d pre).scalar.hom

/-- Combine a literal payload at its installation site with the final
public conversion. The empty substitutions can differ syntactically. -/
def number (d : Standard.Linked t ss) (ref : Shallow.Value d.development op.key op.scheme)
    (pre : Prefix d) (τ δ : TyEnv 0) (k : Nat) : Nat :=
  ref.apply τ (@Term.eval _ d.prepared.types _ (pre.1.runtimeAt pre.2.types_eq)
    δ _ _ _ (lit d pre k) (fun i => Fin.elim0 i))

end Silmaril.Logic.Lem.Library.Standard.Numeral
