module

public import Silmaril.Logic.Lem.Directives.Family.Patterns.Fields
public import Silmaril.Logic.Lem.Directives.Family.Semantics
import Silmaril.Proofs.Logic.Lem.Directives.Family.Patterns.Inverse
import Silmaril.Proofs.Logic.Lem.Directives.Family.Patterns.Fields

/-! # Certified views of declared constructor images -/

public section
namespace Silmaril.Logic.Lem.Directives.Family.Fields
open Core
variable {n k : Nat} {F : Fragment} {a : Ty n}

variable {D : TypeModel} {M : Model F} (ops : Pattern.Includes M Data.model)
    (δ : TyEnv n) (ts : Ctx n k)

theorem pack_value (xs : Env δ ts) :
    Curried.uncurry δ ts _ ((pack ops.hom ts).value M δ) xs = Datatype.Payload.encode δ ts xs :=
  Proofs.pack_value ops δ ts xs

theorem build_value (ctor : Pattern.Closed F (Ty.arrows ts a)) (xs : Env δ ts) :
    (build ops.hom ts ctor).value M δ (Datatype.Payload.encode δ ts xs) =
      Curried.uncurry δ ts a (ctor.value M δ) xs :=
  Proofs.build_value ops δ ts ctor xs

end Silmaril.Logic.Lem.Directives.Family.Fields

namespace Silmaril.Logic.Lem.Directives.Family.Checked
open Core
open Reconstruction.Expression (Lookup)

variable {n d : Nat} {F G : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {src : Surface.DeclNode} {t : Surface.Target} {Γ : Ctx n d}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) (i : Fin q.paths.length) {r : Ty n}
    {D : TypeModel} (M : Model G) (δ : TyEnv n) (ρ : Env δ Γ) (x : Term G Γ (q.atTypes σ).carrier)

/-- Test membership in one constructor image, including failure on defaults. -/
theorem tag_iff (ok : q.Realizes σ (M.reduct f) δ .bool) :
    (q.tag σ has f i x).eval M δ ρ = true ↔ ∃ xs, q.make σ (M.reduct f) δ ⟨i, xs⟩ = x.eval M δ ρ :=
  Proofs.tag_iff q σ has f i M δ ρ x ok

/-- Selection needs a field packing operation only on the successful branch. -/
theorem select_hit (ok : q.Realizes σ (M.reduct f) δ r)
    (pack : Pattern.Closed G ((q.atTypes σ).branch r i)) (miss : Term G Γ r)
    {xs} (hx : q.make σ (M.reduct f) δ ⟨i, xs⟩ = x.eval M δ ρ) :
    (q.select σ has f i pack x miss).eval M δ ρ = Curried.uncurry δ _ r (pack.value M δ) xs :=
  Proofs.select_hit q σ has f i M δ ρ x ok pack miss hx

theorem literal_iff (ok : q.Realizes σ (M.reduct f) δ .bool) (h : (q.atTypes σ).count i = 0) :
    (q.tag σ has f i x).eval M δ ρ = true ↔ x.eval M δ ρ = (q.literal σ f i h).value M δ :=
  Proofs.literal_iff q σ has f i M δ ρ x ok h

theorem view_iff (test : q.Realizes σ (M.reduct f) δ .bool) (ok : q.Realizes σ (M.reduct f) δ r)
    (pack : Pattern.Closed G ((q.atTypes σ).branch r i)) (build : Pattern.Closed G (.arr r (q.atTypes σ).carrier))
    (onto : Function.Surjective (Curried.uncurry δ _ r (pack.value M δ)))
    (mk : ∀ xs, build.value M δ (Curried.uncurry δ _ r (pack.value M δ) xs) = q.make σ (M.reduct f) δ ⟨i, xs⟩)
    (miss : Term G Γ r) (y : Val δ r) :
    x.eval M δ ρ = build.value M δ y ↔
      (q.tag σ has f i x).eval M δ ρ = true ∧ (q.select σ has f i pack x miss).eval M δ ρ = y :=
  Proofs.view_iff q σ has f i M δ ρ x test ok pack build onto mk miss y

variable [@Pattern.Observations D]

/-- A nullary directive member as a literal in the existing pattern resolver. -/
@[expose] def constant (test : ∀ δ, q.Realizes σ (M.reduct f) δ .bool) (h : (q.atTypes σ).count i = 0) :
    Pattern.Constant M (q.atTypes σ).carrier where
  value := q.literal σ f i h
  test u := q.tag σ has f i u
  law δ ρ u := literal_iff q σ has f i M δ ρ u (test δ) h

/-- Supply a field representation and a term for an unused payload.
The case function generates the test and selector with their inverse law. -/
@[expose] def view (test : ∀ δ, q.Realizes σ (M.reduct f) δ .bool) (ok : ∀ δ, q.Realizes σ (M.reduct f) δ r)
    (pack : Pattern.Closed G ((q.atTypes σ).branch r i)) (build : Pattern.Closed G (.arr r (q.atTypes σ).carrier))
    (onto : ∀ δ, Function.Surjective (Curried.uncurry δ _ r (pack.value M δ)))
    (mk : ∀ δ xs, build.value M δ (Curried.uncurry δ _ r (pack.value M δ) xs) = q.make σ (M.reduct f) δ ⟨i, xs⟩)
    (miss : Pattern.Op G (q.atTypes σ).carrier r) : Pattern.View M (.ctor build) where
  test u := q.tag σ has f i u
  select u := q.select σ has f i pack u (miss u)
  law δ ρ u y := view_iff q σ has f i M δ ρ u (test δ) (ok δ) pack build (onto δ) (mk δ) (miss u) y

variable {M} (ops : Pattern.Includes M Data.model) (test : ∀ δ, q.Realizes σ (M.reduct f) δ .bool)

abbrev payloadType := Datatype.Payload.type ((q.atTypes σ).fields i)

/-- Use the ordinary datatype payload. Standard data operations discharge both
packing laws. On a miss the payload term is arbitrary. -/
@[expose] def constructor
    (ok : ∀ δ, q.Realizes σ (M.reduct f) δ (q.payloadType σ i))
    (miss : Pattern.Op G (q.atTypes σ).carrier (q.payloadType σ i)) :
    Pattern.Constructor M (q.atTypes σ).carrier :=
  let l := q.atTypes σ
  if e : l.count i = 0 then .constant (q.constant σ has f i M test e) else
    let pack := Fields.pack ops.hom (l.fields i)
    let build := Fields.build ops.hom (l.fields i) ((q.ctor σ i).map f)
    let onto := fun δ y => ⟨Datatype.Payload.decode δ (l.fields i) y,
      (Fields.pack_value ops δ _ _).trans (Datatype.Payload.encode_decode δ _ e y)⟩
    let mk := fun δ xs => (congrArg (build.value M δ) (Fields.pack_value ops δ _ xs)).trans
      ((Fields.build_value ops δ _ _ xs).trans (congrArg (fun v => Curried.uncurry δ _ _ v xs)
        (Term.eval_map f M δ (q.ctor σ i) _)))
    .applied (l.count i - 1) _ build (q.view σ has f i M test ok pack build onto mk miss)

theorem constructor_arity
    (ok : ∀ δ, q.Realizes σ (M.reduct f) δ (q.payloadType σ i))
    (miss : Pattern.Op G (q.atTypes σ).carrier (q.payloadType σ i)) :
    (q.constructor σ has f i ops test ok miss).arity = (q.members i).fields.length := by
  change _ = (q.atTypes σ).count i
  simp only [constructor]; split <;> unfold Pattern.Constructor.arity <;> simp only <;> omega

end Silmaril.Logic.Lem.Directives.Family.Checked
