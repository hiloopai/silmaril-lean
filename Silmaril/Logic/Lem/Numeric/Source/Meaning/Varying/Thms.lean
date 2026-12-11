module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Occurrence
public import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.References
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Symbolic
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Literals

/-! # Recover one reading for every compatible interpretation of a lexical frame -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Elaboration (Frame Namespace World)
open Core (Model TypeModel)
open Reconstruction.Expression

variable {w : Frame} {ns : Namespace} {D T : TypeModel} {s : Signature}

theorem data_at (hd : w.types = D) (M : Incoming w) :
    @Model.reduct D _ _ w.data (atModel hd M) = @Core.Data.model D ↔ data w M :=
  Proofs.data_at hd M

theorem runtime_payloads {n k d} {cs : List (Constraint k)} {Γ : Context n k d} {a}
    (ν : Assignment k) (ok : Satisfies cs ν) (t : Expr w.frag cs Γ a) :
    payloads w w.runtime ν ok t :=
  Proofs.runtime_payloads ν ok t

/-- Full quantification pins just the inserted universal symbol, in
addition to the obligations of the original body. -/
theorem payloads_bind (M : Incoming w) {n k d} {cs : List (Constraint k)} {Γ : Context n k d}
    (ν : Assignment k) (ok : Satisfies cs ν) (q : Quantifiers.FullMap w.frag) (all : Bool)
    (a : Ty n k) (b : Expr w.frag cs (Γ.push a) .bool) :
    payloads w M ν ok (Quantifiers.bind q all a b) ↔
      M _ (q _ .all) = w.runtime _ (q _ .all) ∧ payloads w M ν ok b :=
  Meaning.Proofs.payloads_bind M ν ok q all a b

private theorem ref_payload (M : Incoming w) {n d} (r : Core.Ref w.frag n)
    {Γ : Core.Ctx n d} {a} (h : r.type = a) : payload w M (r.term (Γ := Γ) h).erase := by
  cases h; trivial

/-- No agreements at all on an ordinary or numeric family call. -/
theorem global_payloads (M : Incoming w) {n k d} {cs : List (Constraint k)} {Γ : Context n k d}
    (g : Global w.frag n cs) (ν : Assignment k) (ok : Satisfies cs ν) :
    payloads w M ν ok (g.expr (Γ := Γ)) :=
  ref_payload M _ _

variable {gs : Resolution w.frag s} {ls : Locals s} {e : Surface.ExprNode} {a k : s.params.Ty}
  {ν : Assignment s.params.sizes.length} {hd : w.types = Vector.types T} {ok : Satisfies s.scheme.ranges ν}
  {u : Expr w.frag s.scheme.ranges (ctx ls) a} {X : Forms s.params.types}
  {P : Incoming w → Prop} {μ : Incoming w → Meanings (Vector.types T) X}

theorem Reads.at (h : Reads hd ns ok P μ ls e u) (M : Incoming w)
    (valid : P M) (inputs : payloads w M ν ok u) :
    Meaning.Reads w.lookup ns (atModel hd M) ok (valuesAt (ns := ns) hd M ok (μ M)) ls e u :=
  ⟨h.choose, h.choose_spec M valid inputs⟩

/-- An extended resolution need only supply the lexical rules and justify its logical symbols.
All binders, vector operations and conversions reuse the same induction. -/
theorem read
    (globals : ∀ ls p g key, ls.findFinIdx? (fun x => x.1 == p.root.val) = none → gs.valid p g key →
      Reads hd gs.ns ok P μ ls (.ident p) g.expr)
    (inserted : ∀ ls p a t, ls.findFinIdx? (fun x => x.1 == p.root.val) = none → gs.inserted ls p a t →
      Reads hd gs.ns ok P μ ls (.ident p) t)
    (nums : ∀ ls raw n a t, gs.numeral ls raw n a t → Reads hd gs.ns ok P μ ls (.lit (.num raw n)) t)
    (h : LowersIn gs ls e u k)
    (full : ∀ q, gs.full q → Quantifiers.Faithful w.runtime q := by intro _ no; exact False.elim no) :
    Reads hd gs.ns ok P μ ls e u :=
  Meaning.Proofs.read_across globals inserted nums full h

theorem reference {p g} (free : ls.findFinIdx? (fun x => x.1 == p.root.val) = none)
    (ref : Adapter.Reference w ns p g) : Reads hd ns ok P μ ls (.ident p) g.expr :=
  Meaning.Proofs.reference hd ok free ref

theorem numeral {raw n} (h : Adapter.Lifted w ns ls raw n a u) :
    Reads hd ns ok P μ ls (.lit (.num raw n)) u :=
  Proofs.numeral hd ok h

/-- An extension keeping the standard global and numeral rules proves
uniformity of inserted references and justifies any full quantifier.
The default discharges the latter for resolutions that disable it. -/
theorem read_using
    (global : ∀ p g key, gs.valid p g key → Adapter.Reference w gs.ns p g)
    (nums : ∀ ls raw n a t, gs.numeral ls raw n a t → Adapter.Lifted w gs.ns ls raw n a t)
    (use : ∀ ls p a t, ls.findFinIdx? (fun x => x.1 == p.root.val) = none → gs.inserted ls p a t →
      Reads hd gs.ns ok P μ ls (.ident p) t)
    (h : LowersIn gs ls e u k)
    (full : ∀ q, gs.full q → Quantifiers.Faithful w.runtime q := by intro _ no; exact False.elim no) :
    Reads hd gs.ns ok P μ ls e u :=
  read (fun _ p g key free v => reference free (global p g key v))
    use (fun ls raw n a t v => numeral (nums ls raw n a t v)) h full

/-- With no inserted primitives or numerals, ordinary and numeric globals may vary
without any primitive law for the direct symbolic interpretation. -/
theorem read_plain (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν)
    (h : LowersIn (Adapter.resolution w ns s) ls e u k) :
    Reads hd ns ok (fun _ => True) (fun _ _ => noForms) ls e u :=
  read_using (gs := Adapter.resolution w ns s) (fun _ _ _ valid => valid.reference)
    (fun _ _ _ _ _ valid => valid) (fun _ _ _ _ _ impossible => False.elim impossible) h (fun _ valid => valid)

variable {v : World} {b : Adapter.Constrained.Scope v} {ds : Adapter.Constrained.Needs s}
  {z : Expr v.frag s.scheme.ranges (ctx ls) a}

/-- The same evidence forest selects dictionaries in all models.
Their values, including explicit dictionary parameters, can vary. -/
theorem read_qualified (hd : v.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν)
    (h : LowersIn (Adapter.Constrained.resolution b ds) ls e z k) :
    Reads (w := v.frame) hd b.visible ok (data v.frame)
      (fun M => Methods.value (b := b) (ds := ds) (ok := ok) (atModel (w := v.frame) hd M)) ls e z :=
  read_using (w := v.frame) (gs := Adapter.Constrained.resolution (s := s) b ds)
    (fun _ _ _ valid => valid.1.reference) (fun _ _ _ _ _ valid => valid)
    (fun _ _ _ _ free valid => Meaning.Proofs.inserted ok hd free valid) h

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
