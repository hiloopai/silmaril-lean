module

public import Silmaril.Logic.Lem.Numeric.Class.Rules
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Preservation
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Ranges

/-! # Direct interpretation of length-qualified sources at every admitted size -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Reconstruction.Expression (Site)
open Source (Signature Locals ctx)
open Source.Meaning (place env Meanings)
open Core (TypeModel Model TyEnv Val)
open Elaboration (World Namespace)
variable {s : Signature} {w : World} {notes : List Note} {ns : Namespace} {ds : List (Need s)}
  {ν : Assignment s.params.sizes.length} {T : TypeModel}

theorem admits_iff {q : Qualified} {get ty} (src : q.Specifies ns get ty)
    (ν : Assignment q.plain.params.sizes.length) :
    Satisfies q.lower.scheme.ranges ν ↔ ∀ r ∈ (ty.quant.getD ⟨[], [], []⟩).ranges,
      Source.rangeHolds (Source.Meaning.named q.plain.params.sizes ν) r := by
  have law := Source.Meaning.admits_iff src.1 ν
  cases ty with | mk quant _ => cases quant <;> exact law

/-- Only the free head is new. The source tree retains every operand.
Evidence fixes the installed family, its substitution, and each typed
lexical slot or newest factory by class and width. -/
inductive Form (w : World) (notes : List Note) (ns : Namespace) (ds : List (Need s))
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) :
    Site s.params.types → {n : Nat} → (Fin n → Site s.params.types) → Type 1 where
  | ref {ls p} (u : Head w notes ns p s) (xs : u.Args ν (ctx ls ν) (binding ds ls ν)) :
      ls.findFinIdx? (fun x => x.1 == p.root.val) = none →
      Form w notes ns ds ν ok (place ν ls (.ident p) u.result) Fin.elim0

def Form.value {ok : Satisfies s.scheme.ranges ν} (M : @Model T w.frag) :
    Meanings T (Form w notes ns ds ν ok)
  | δ, _, _, _, .ref (ls := ls) u xs _, _, ρ => u.meaning ν ok xs M δ ((env ν δ ls).symm ρ)

abbrev RHS (w : World) (notes : List Note) (ns : Namespace) (q : Qualified) :=
  Source.Meaning.RHS w.frame ns q.plain (locals [] q.needs) (Form w notes ns q.needs)

/-- Supply the written dictionaries in order without reference to
an implementation or to a particular type or size assignment. -/
def curry (ν : Assignment s.params.sizes.length) (δ : TyEnv s.params.types.length)
    (ls : Locals s) (b : s.params.Ty) :
    (ds : List (Need s)) → (@Core.Env _ _ T δ (ctx (locals ls ds) ν) → @Val _ T δ (b.erase ν)) →
      @Core.Env _ _ T δ (ctx ls ν) → @Val _ T δ ((arrows ds b).erase ν)
  | [], f, ρ => f ρ
  | a :: ds, f, ρ => fun x => curry ν δ (a.slot :: ls) b ds f (ρ.push x)

noncomputable def denote {q : Qualified} (hd : w.types = Vector.types T) (u : RHS w notes ns q)
    (ν : Assignment q.plain.params.sizes.length) (ok : Satisfies q.plain.scheme.ranges ν)
    (δ : TyEnv q.plain.params.types.length) : @Val _ (Vector.types T) δ (q.lower.scheme.body.erase ν) :=
  letI := Vector.types T
  let M := w.runtimeAt hd
  let μ := Source.Meaning.values (w := w.frame) (ns := ns) hd ok
    (Form.value (ns := ns) (notes := notes) (ds := q.needs) (ok := ok) M)
  curry ν δ [] _ q.needs (fun ρ => (u.tree ν ok).denote M δ (Source.Meaning.direct ok μ δ)
    (env ν δ _ ρ)) (fun i => i.elim0)

end Silmaril.Logic.Lem.Numeric.Class.Qualified
