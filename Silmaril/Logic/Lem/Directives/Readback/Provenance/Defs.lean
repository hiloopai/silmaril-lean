module

public import Silmaril.Logic.Lem.Directives.Readback.Imports
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Defs

/-! # Scoped native token queries backed by checked consumers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance
open Core Elaboration Standard.VerifiedTargets.Emitted
variable {F G : Fragment} {t : Surface.Target} {ss} {d : Standard.Linked t ss}
  (T : ClaimTable d.development.world F)

/-- Both complete expressions have been reconstructed. Keep the actual
decoded term for checking where a qualified instance was used. -/
structure Consumer where
  key : Key
  fields : Fields
  subject : Shallow.NamedClaim d.development key
  read : T.Observation subject fields

def consumer? (k : Key) (xs : Fields) : Option (Consumer T) := do
  if h : (d.development.claim? k).isSome then
    let q := Shallow.namedClaim d.development k h
    (T.observe? q xs).map fun c => ⟨k, xs, q, c⟩
  else none

abbrev Uses := List (Key × Ty 0)

def Consumer.refs (c : Consumer T) := ToHOL.refs c.read.checked.term

def uses (cs : List (Consumer T)) : Uses :=
  (cs.flatMap (Consumer.refs T)).map T.names.key

/-- One nominal operator, its reader tag and the ground type queried. -/
structure Carrier where
  text : String
  key : Key
  arity : Nat
  tag : String
  type : Ty 0

/-- A proposed native signature restricted to the instances we intend
to attribute to source directives. G retains the polymorphic schemes. -/
structure Profile (t : Surface.Target) (G : Fragment) where
  owner : Key
  theory : String
  name : Ref G 0 → Key
  order : Key → (n : Nat) → Equiv.Perm (Fin n) := fun _ _ => Equiv.refl _
  types : List Carrier
  terms : List (String × Ref G 0)

variable (p : Profile t G)

def Profile.target (_ : Profile t G) :=
  match t with | .hol => "hol" | .isabelle => "isabelle" | _ => ""

def Profile.identity (x : Ref G 0) := (p.name x, x.type)

/-- Declaration variables in the order used by the native exporter. -/
def Profile.declaration (r : Ref G 0) :=
  r.scheme.body.subst (fun i => .param (p.order (p.name r) _ i))

def Profile.arguments (r : Ref G 0) :=
  fun i => r.args ((p.order (p.name r) _).symm i)

theorem Profile.instantiated (r : Ref G 0) :
    (p.declaration r).subst (p.arguments r) = r.type := by
  rw [Profile.declaration, Ty.subst_comp]; simp only [Ty.subst, Profile.arguments, Equiv.symm_apply_apply]; rfl

def Profile.termFields (text : String) (r : Ref G 0) : Fields :=
  [p.target, p.theory, "term", text] ++ p.name r ++ typeFields r.type ++
    [toString r.scheme.arity] ++ typeFieldsAt (p.declaration r)

def Profile.carrierFields (c : Carrier) : Fields :=
  [p.target, p.theory, "type", c.text] ++ c.key ++ [toString c.arity] ++
    Standard.VerifiedTargets.Emitted.typeFields c.type

def Profile.fields : List Fields :=
  p.types.map p.carrierFields ++ p.terms.map (fun a => p.termFields a.1 a.2)

/-- A missing or ambiguous token cannot name a kernel constant. -/
def Profile.names : Names where
  term dst text A :=
    if dst == t then
      match p.terms.filter (fun x => decide (x.1 = text ∧ x.2.type = A)) with
      | [x] => some (p.name x.2)
      | _ => none
    else none
  ty dst text :=
    if dst == t then
      match p.types.filter (fun x => decide (x.text = text)) with
      | [x] => some x.tag
      | _ => none
    else none

/-- Compare declarations independently of their use. Include the
scheme body as well as the instantiated type. Reject ambiguous routes,
inconsistent declarations and tags unsupported by the reader. -/
def Profile.valid (rows : List Fields) : Prop :=
  p.target ≠ "" ∧ rows = p.fields ∧
  (p.terms.map fun a => (a.1, a.2.type)).Nodup ∧
  (p.types.map Carrier.text).Nodup ∧ (p.types.map Carrier.tag).Nodup ∧
  (p.types.map Carrier.key).Nodup ∧
  (p.terms.map fun a => p.identity a.2).Nodup ∧
  (∀ c ∈ p.types, c.key.length = 2 ∧ (typeFields c.type).head? = some c.tag ∧
    readType (typeFields c.type).length (typeFields c.type) = some (c.type, [])) ∧
  (∀ x ∈ p.terms, (p.name x.2).length = 2 ∧ "unsupported" ∉ typeFieldsAt (p.declaration x.2) ∧
    ∀ y ∈ p.terms, p.name x.2 = p.name y.2 → x.2.scheme = y.2.scheme)

instance (rows) : Decidable (p.valid rows) := by unfold Profile.valid; infer_instance

/-- Strict evidence of occurrence in the claimed block. A type must
itself occur as an import type (for Maybe, the type of Nothing). -/
def Profile.seen (seen : Uses) : Prop :=
  (∀ x ∈ p.terms, p.identity x.2 ∈ seen) ∧ (∀ c ∈ p.types, c.type ∈ seen.map Prod.snd)

instance (rs) : Decidable (p.seen rs) := by unfold Profile.seen; infer_instance

/-- There is no unused side table of trusted imports. Every table
key has one entry and must be witnessed by a native declaration row. -/
def Profile.total (I : ImportsTable F) : Prop :=
  (I.instances.map I.key).Nodup ∧
    ∀ r ∈ I.instances, I.key r ∈ p.terms.map (fun v => p.identity v.2)

instance (I : ImportsTable F) : Decidable (p.total I) := by unfold Profile.total; infer_instance

def claims := (d.development.claims.map (·.key)).filter (fun k => decide (k.dropLast = p.owner))

/-- Compare the complete ordered input, including every selected closed
claim of this owner. No trust in a separately supplied list of imports. -/
structure Batch (rows fields : List Fields) where
  valid : p.valid rows
  total : p.total T.names
  consumers : List (Consumer T)
  distinct : (claims (d := d) p).Nodup
  labels : consumers.map Consumer.key = claims (d := d) p
  exactFields : consumers.map Consumer.fields = fields
  inTheory : ∀ c ∈ consumers, c.fields[2]? = some p.theory
  seen : p.seen (uses T consumers)

def batch? (rows fields : List Fields) : Option (Batch T p rows fields) := do
  if hsig : p.valid rows ∧ p.total T.names then
    let keys := claims (d := d) p
    let cs ← (keys.zip fields).mapM (fun (k, xs) => consumer? T k xs)
    if nodup : keys.Nodup then
      if h : cs.map Consumer.key = keys ∧ cs.map Consumer.fields = fields ∧
          (∀ c ∈ cs, c.fields[2]? = some p.theory) ∧ p.seen (uses T cs) then
        return ⟨hsig.1, hsig.2, cs, nodup, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      else none
    else none
  else none

variable {T p} {rows fields : List Fields} (b : Batch T p rows fields)

/-- The same reference must occur under the checked header, with the
exact declaration and instance returned for the quoted token. -/
def Batch.origin (r : Ref F 0) :=
  ∃ text x, (text, x) ∈ p.terms ∧ p.identity x = (T.names.name r, r.type) ∧
    p.termFields text x ∈ rows ∧ T.names.find (T.names.name r) r.type = some r ∧
    ∃ c ∈ b.consumers, r ∈ c.refs T

end Silmaril.Logic.Lem.Directives.Readback.Provenance
