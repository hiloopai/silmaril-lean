module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Targets

/-! # Checking claims using a table of justified operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core Directives.Inline

namespace Ground
variable {α : Type} (A : α → Ty 0)

inductive Sym : Scheme → Type where
  | op (o : α) : Sym ⟨0, A o⟩

def fragment : Fragment := ⟨Sym A⟩
def ref (o : α) : Ref (fragment A) 0 := ⟨_, .op o, Fin.elim0⟩
variable {A}

def op : {s : Scheme} → Sym A s → α
  | _, .op o => o

def symbolEq [DecidableEq α] : (fragment A).SymbolEq := fun _ x y =>
  if h : op x = op y then some ⟨by
    have e : ∀ {s t} (v : Sym A s) (w : Sym A t), op v = op w → HEq v w := by
      rintro _ _ ⟨o⟩ ⟨p⟩ eq; cases eq; rfl
    exact eq_of_heq (e _ _ h)⟩ else none

end Ground

variable {w : Elaboration.World} {F : Fragment}

/-- A table supplies the laws for the primitive rewrites. It need not
know any of the propositions to be checked. -/
structure ClaimTable (w : Elaboration.World) (F : Fragment) where
  names : ImportsTable F
  compare : F.SymbolEq
  left : Templates F w.frag 0
  right : Templates F F 0
  model : @Model w.types F
  law : ∀ x, realizes left w.runtime right model x
  retain : Selection := primitivesOnly
  proposals : Core.Linked F 0 0 → List (Core.Linked F 0 0)

/-- Agreement only on an instantiated native reference. -/
abbrev AgreesAt {D : TypeModel} (K M : Model F) (x : Ref F 0) : Prop :=
  x.eval K Fin.elim0 = x.eval M Fin.elim0

/-- Evaluate the native fields independently of source lookup. Matching
the header to the selected job is a separate part of an Observation. -/
def ImportsTable.truth? {D : TypeModel} (I : ImportsTable F) (M : @Model D F) (xs : Fields) : Option Bool :=
  (read I (xs.take 4) .bool xs).map (fun v => v.value M Fin.elim0)

namespace ClaimTable
variable {t ss} {d : Standard.Linked t ss} (T : ClaimTable d.development.world F)
  {k : Elaboration.Key} (q : Shallow.NamedClaim d.development k)

structure Observation (xs : Fields) where
  witness : Elaboration.ClosedBool F
  checked : Expanded (.claim q) T.retain T.names xs T.left T.right witness

def observe? (xs : Fields) : Option (T.Observation q xs) := do
  let v ← (Subject.claim q).decode T.names xs
  if let some c := checkExpansion (.claim q) T.retain T.names xs T.compare T.left T.right v then
    return ⟨v, c⟩
  (T.proposals v.erase).findSome? fun p => do
    let u ← p.check Fin.elim0 .bool
    let c ← checkExpansion (.claim q) T.retain T.names xs T.compare T.left T.right u
    return ⟨u, c⟩

theorem value {xs} (c : T.Observation q xs) :
    letI := d.development.world.types
    c.checked.term.value T.model Fin.elim0 = q.claim.run :=
  c.checked.value (Development.adaptedModel d.development).property (fun x _ => T.law x)

theorem observed {xs} (c : T.Observation q xs) :
    T.names.truth? T.model xs = some q.claim.run := by
  have h := c.checked.decoded
  rw [Subject.decode, c.checked.fields.1, Option.bind_some] at h
  rw [ImportsTable.truth?, h]; exact congrArg some (T.value q c)

/-- Combine a kernel certificate on a batch of native fields with a
successful expression comparison for the selected linked assertion. -/
theorem holds_of_batch {batch : List Fields} {xs n} (hit : xs ∈ batch)
    (accepted : (T.observe? q xs).isSome)
    (values : batch.map (T.names.truth? T.model) = List.replicate n (some true)) : q.Holds := by
  have h := List.mem_map_of_mem (f := T.names.truth? T.model) hit
  rw [T.observed q ((T.observe? q xs).get accepted), values] at h
  exact Option.some.inj (List.eq_of_mem_replicate h)

def result? (xs : Fields) : Option {v : Bool // v = q.claim.run} :=
  (T.observe? q xs).map fun c => ⟨_, T.value q c⟩

/-- Constructor and definition rows may determine the interpretation
of the original readback in an independent operation table. -/
theorem ordered {xs} (c : T.Observation q xs) (K : @Model d.development.world.types F)
    {base} {rows : List (Equation (AgreesAt K T.model))}
    (check : Equation.check T.compare base rows (Lem.ToHOL.refs c.checked.term))
    (imports : ∀ x ∈ base, AgreesAt K T.model x) (laws : ∀ row ∈ rows, row.holds) :
    letI := d.development.world.types
    c.checked.term.value K Fin.elim0 = q.claim.run := by
  have h := eval_expansions (l := Term.global) (M := K) (r := Term.global) (N := T.model)
    c.checked.term (Equation.discharge check imports laws) (fun i => i.elim0)
  exact (Directives.Linker.eval_beta K _ _ _).symm.trans (h.trans ((Directives.Linker.eval_beta T.model _ _ _).trans (T.value q c)))

open HOL4.FromLem

/-- Apply this to a translation of the table's kernel names. Each
named primitive needs a law only at its actual occurrences. -/
theorem hol4_iff {d : Standard.Linked .hol ss} (T : ClaimTable d.development.world F)
    {q : Shallow.NamedClaim d.development k} {xs} (c : T.Observation q xs)
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (g : Globals B F S 0) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard _ d.development.world.types B K.families)
    (ok : OnUses (Globals.AgreesAt g T.model (K.restrict S) Fin.elim0) c.checked.term) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) g c.checked.term (fun i => i.elim0)).lower ↔ q.Holds := by
  have h := c.checked.hol4 (Development.adaptedModel d.development).property std g (fun x _ => T.law x) ok
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (eq_of_heq h)))

/-- Use the existing occurrence compiler and its canonical interpretation.
This uses freshly allocated names. -/
theorem canonical_hol4_iff {xs} (c : T.Observation q xs) (V : Family.Supply) :
    Family.family.holds ⟨_, T.model⟩ (Family.sentence V c.checked.term.close) ↔ q.Holds := by
  rw [Family.sat_iff]
  exact ⟨fun h => (T.value q c).symm.trans (h Fin.elim0 _), fun h δ env => by
    cases (show δ = Fin.elim0 from funext fun i => i.elim0); cases (show env = (fun i => i.elim0) from funext fun i => i.elim0); exact (T.value q c).trans h⟩

/-- The canonical frame uses the interpretation of the table. Other
models can use Expanded.isabelle_claim with a representation. -/
theorem isabelle_iff {d : Standard.Linked .isabelle ss} (T : ClaimTable d.development.world F)
    {q : Shallow.NamedClaim d.development k} {xs} (c : T.Observation q xs) :
    Isabelle.Pure.Valid (Isabelle.HOL.expand ((ToIsabelle.frame c.checked.term).model T.model Fin.elim0))
      (ToIsabelle.fits c.checked.term).sentence ↔ q.Holds :=
  c.checked.isabelle_claim (Development.adaptedModel d.development).property (fun x _ => T.law x)
    (Isabelle.HOL.model _) ((Lem.ToHOL.binding c.checked.term).representation T.model Fin.elim0)

end ClaimTable
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
