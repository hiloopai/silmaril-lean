module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Options
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Options

/-! # Checked access to the same Maybe group as the prepared lookup codec -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
open Structural Datatype Standard.VerifiedTargets.Emitted
open Indreln.Source.Adapter (maybeTy Results)
variable {t : Surface.Target} {ss : Sources} {profile : Standard.Profile t}

theorem allocated {fs p} (ready : Standard.prepare t fs (profile := profile) = .ok p)
    (free : unreserved fs profile) : Allocated p := Proofs.allocated ready free

theorem prepared {d : Standard.Linked t ss} (h : Standard.linkSources t ss (profile := profile) = .ok d) :
    Standard.prepare t d.source.inputs (profile := profile) = .ok d.prepared := Proofs.prepared h

variable {w : World} {old : List TypeCtor} {D : TypeModel}

def operationsAt (e : w.types = D) (h : (Maybe.group old).Realizes w.types)
    (v : @Pattern.Includes w.types _ _ w.runtime h.model) :
    @Pattern.Includes D _ _ (w.runtimeAt e) (e ▸ h).model :=
  ⟨(letI := w.types; v.hom), by cases e; let _ := w.types; exact v.agrees⟩

theorem codecAt {D' : TypeModel} (e : D' = D) (h : (Maybe.group old).Realizes D')
    (r : Option (Results D')) (eq : ∃ u, r = some (Maybe.results h u)) :
    ∃ v, (e ▸ r) = some (Maybe.results (e ▸ h) v) := by cases e; exact eq

def options? (d : Standard.Linked t ss) (ready : d.prepared.collections?.isSome) (ok : Allocated d.prepared) :
    Option (Options (inputs d ready)) := do
  let g ← (findGroup d.prepared.groups Maybe.schema).attach
  let s := Maybe.schema g.val.val
  if h : d.source.inputs.any (Standard.Variant.declares s) ∧ Standard.Variant.Unique d.prepared.groups s then
    let E := Standard.Variant.exported d s h.1 (by change ["Maybe"] ≠ ["Machine_word"]; decide) h.2
    let ops := includeThrough (datatypeInputs d).includes (Datatype.Adapter.inclusion E.layout)
    let n ← ctor? d s (0 : Fin 1) (0 : Fin 2) "Nothing"
    let j ← ctor? d s (0 : Fin 1) (1 : Fin 2) "Just"
    let i := inputs d ready
    return ⟨g.val.val, i.same ▸ E.layout, E, operationsAt i.same E.layout ops, n, j,
      codecAt (transparent d.prepared.carriers) g.val.property _ (ok _ g.property)⟩
  else none

variable {i : Input w} (o : Options i) {n l : Nat} {Γ : Ctx n l} (δ : TyEnv n)
    (ρ : @Env _ _ (types i.base) δ Γ) (a : Ty n)

theorem absent :
    letI := types i.base
    (nothing o a).eval i.model δ ρ = pack o a δ none := Proofs.absent o δ ρ a

theorem present :
    letI := types i.base
    (just o a).eval i.model δ ρ = fun v => pack o a δ (some v) := Proofs.present o δ ρ a

theorem found (v : @Val _ (types i.base) δ a) :
    letI := types i.base
    let y := pack o a δ (some v)
    (isJust o a).eval i.model δ ρ y = true ∧ (payload o a).eval i.model δ ρ y = v :=
  Proofs.found o δ ρ a v

theorem read_lookup (b : Ty n) (s : Slot i .lookup) :
    letI := types i.base
    (lookup s.val a b).eval i.model δ ρ = fun _ k m => pack o b δ (m k) := by
  obtain ⟨u, hu⟩ := o.codec
  exact lookup_eval δ ρ a b s hu

abbrev MaybeValue := Read i (a := maybeTy .bool) (pack o .bool Fin.elim0)

def absentValue : MaybeValue o :=
  ⟨nothing o .bool, none, absent o _ _ _⟩

def presentValue (b : Bool) : MaybeValue o :=
  letI := types i.base
  ⟨.app (just o .bool) (.bool b), some b, congrFun (present o Fin.elim0 (Recursion.emptyEnv _) .bool) b⟩

def fetch (s : Slot i .lookup) (d : Closed w .bool) (k : Atom i .nat) (m : Table i .bool) : MaybeValue o :=
  letI := types i.base
  ⟨lem_app% (lookup s.val .nat .bool) [d, k.term, m.term], (show Finite Bool from m.out).lookup (show Nat from k.out), by
    change (lookup s.val .nat .bool).eval i.model Fin.elim0 (Recursion.emptyEnv _) (i.v d) (i.v k.term) (i.v m.term) = _
    erw [read_lookup o, k.law, m.law]
    rfl⟩

def findBranch (u : Closed w (maybeTy .bool)) (miss : Closed w .bool) : Closed w .bool :=
  letI := types i.base
  Pattern.branch i.L.data (Pattern.branch i.L.data (.app (isJust o .bool) u) (.bool true) (.bool false))
    (.app (payload o .bool) u) miss

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
