module

public import Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Defs
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! The numeral payload is a primitive of the world in which its
body was compiled. The imported conversion has a scalar equation in
the final world. Retain both worlds for the reduction. -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Proofs
open Core Elaboration
open scoped Shallow

noncomputable section
attribute [local irreducible] project

private abbrev op : Library.Adapter.Symbol := .scalar (.fromNumeral .nat)

private def publishes : Job → Bool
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

private abbrev Prefix (d : Standard.Linked t ss) := Prior (World.start d.prepared.rules d.prepared.types)

private def instanceSite : Job → Bool
  | .install s ⟨_, .instanceDef ..⟩ _ => s.path == ["Classes3"]
  | _ => false

private def holSite : Job → Bool
  | .definition key .. => key == ["Classes3", "inst_hol"]
  | _ => false

/-- Locate the world in which the literal was checked. -/
private def locate (d : Standard.Linked t ss) (site : Job → Bool) : Option (Prefix d) :=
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

private theorem from_eq (d : Standard.Linked t ss) (ref : Shallow.Value d.development op.key op.scheme)
    (key : ref.key = op.key) (ok : d.development.files.jobs.any publishes) (τ : TyEnv 0) :
    cast (congrArg (fun D => @Val _ D τ op.scheme.body) d.prepared.scalars.eq_types.symm)
      (ref.apply τ) = op.meaning d.prepared.types τ := by
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp ok <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact Library.Adapter.standardShallow (e := op) d mem scope ref key τ

private abbrev ctx : Ctx 0 0 := Fin.elim0

private def lit (d : Standard.Linked t ss) (pre : Prefix d) (k : Nat) :
    Term pre.1.frag ctx Library.Scalar.numeral :=
  letI := Library.Scalar.types d.prepared.types
  (Library.Scalar.payload k).map (lib d pre).scalar.hom

private theorem numeral_value {D B : TypeModel} (e : D = Library.Scalar.types B)
    (w : World) (hd : w.types = D) (i : Library.Adapter.Imports B w (hd.trans e)) (τ : TyEnv 0)
    (f : @Val _ D τ op.scheme.body)
    (hf : cast (congrArg (fun T => @Val _ T τ op.scheme.body) e) f = op.meaning B τ)
    (δ : TyEnv 0) (ρ : @Env _ _ D δ ctx) (k : Nat) :
    letI := Library.Scalar.types B
    let u := (Library.Scalar.payload (Γ := ctx) k).map i.scalar.hom
    f (@Term.eval _ D _ (w.runtimeAt hd) δ _ _ _ u ρ) = k := by
  cases e
  let _ := Library.Scalar.types B
  dsimp only
  change f = id at hf
  rw [hf, i.scalar.eval]
  rfl

private def number (d : Standard.Linked t ss) (ref : Shallow.Value d.development op.key op.scheme)
    (pre : Prefix d) (τ δ : TyEnv 0) (k : Nat) : Nat :=
  ref.apply τ (@Term.eval _ d.prepared.types _ (pre.1.runtimeAt pre.2.types_eq)
    δ _ _ _ (lit d pre k) (fun i => Fin.elim0 i))

private theorem number_eq (d : Standard.Linked t ss) (ref : Shallow.Value d.development op.key op.scheme)
    (key : ref.key = op.key) (ok : d.development.files.jobs.any publishes)
    (pre : Prefix d) (τ δ : TyEnv 0) (k : Nat) :
    number d ref pre τ δ k = k :=
  numeral_value d.prepared.scalars.eq_types.symm _ _ (lib d pre) τ _ (from_eq d ref key ok τ) δ _ k

private def instanceWorld (isa : Bool) :=
  (locate (project isa) instanceSite).get (by cases isa <;> lem_rfl)

private def ownWorld (isa : Bool) :=
  (locate (project isa) (if isa then instanceSite else holSite)).get (by cases isa <;> lem_rfl)

private def fromRef (isa : Bool) :=
  (Shallow.value? (project isa).development op.key op.scheme).get (by cases isa <;> lem_rfl)

-- HOL's second field calls a saved definition with another empty
-- type substitution. Keep the exact functions for kernel reduction.
private def empty : TyEnv 0 := fun _ => ⟨Bool, false⟩

private def ownArgs (isa : Bool) : TyEnv 0 :=
  if isa then empty else fun i => @Ty.denote 0 (project isa).prepared.types empty (Fin.elim0 i)

private theorem value (isa : Bool) (w : Prefix (project isa)) (δ : TyEnv 0) (k : Nat) :
    number (project isa) (fromRef isa) w empty δ k = k :=
  number_eq _ _ (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) _ _ _ _

theorem own_value (isa x : Bool) : own isa x = if isa then 1 else 2 := by
  calc
    own isa x = number (project isa) (fromRef isa) (ownWorld isa) empty (ownArgs isa)
        (if isa then 1 else 2) := by cases isa <;> lem_rfl
    _ = _ := value isa _ _ _

theorem common_value (isa x : Bool) : common isa x = 0 := by
  calc
    common isa x = number (project isa) (fromRef isa) (instanceWorld isa) empty empty 0 := by
      cases isa <;> lem_rfl
    _ = 0 := value isa _ _ _

end
end Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Proofs
