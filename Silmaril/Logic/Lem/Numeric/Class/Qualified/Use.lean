module

public import Silmaril.Logic.Lem.Numeric.Class.Call
public import Silmaril.Logic.Lem.Core.Curried.Thms

/-! # Applying a qualified family at checked symbolic sizes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Elaboration (World Key Namespace Check reject)
open Core (Term Ref TyEnv Model TypeModel Val Ctx)
variable {w : World} {notes : List Note} {ns : Namespace} {p : Surface.Path} {n k d : Nat}
  {cs : List (Constraint k)} {Γ : Ctx n d}

/-- Independent of the matcher. Both the signature and the entire
installed family at its canonical key have to be present. -/
structure Use (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path)
    (n : Nat) (cs : List (Constraint k)) where
  key : Key
  sig : Qualified
  resolves : ns.Resolves (Elaboration.components p) key
  available : ns.unavailableAt key = none ∧ w.lookup key = none
  declared : (signatures notes).lookup key = some sig
  hom : Core.Hom sig.lower.scheme.fragment w.frag
  found : w.familyAt key = some ⟨_, _, sig.lower.scheme, hom⟩
  types : Fin sig.plain.params.types.length → Ty n k
  sizes : Fin sig.plain.params.sizes.length → Core.NumExpr k
  admitted : ∀ ν, Satisfies cs ν → Satisfies sig.plain.scheme.ranges (fun j => (sizes j).eval ν)
  clear : ∀ ν, TupleShape.clear ((sig.plain.scheme.body.subst types sizes).erase ν)

def select (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path)
    (cs : List (Constraint k)) (ex : Source.Expected (Ty n k)) : Check (Use w notes ns p n cs) := do
  let sp := p.root.span
  let ⟨x, hx⟩ ← ns.resolve sp (Elaboration.components p)
  match hq : (signatures notes).lookup x, hf : w.familyAt x with
  | some q, some f =>
    if available : ns.unavailableAt x = none ∧ w.lookup x = none then do
      let some ⟨hom, eq⟩ := f.atProfile q.lower.profile | reject sp "length class profile mismatch"
      let m ← Adapter.select q.plain.scheme cs (Adapter.observe q.plain.scheme.body ex) sp
      let a := q.plain.scheme.body.subst m.types m.sizes
      if clear : TupleShape.clear (a.erase (fun _ => 0)) then
        return ⟨x, q, hx, available, hq, hom, hf.trans (congrArg some eq), m.types, m.sizes, m.admitted,
          fun ν => (TupleShape.Symbolic.clear_erase a ν _).trans clear⟩
      else reject sp "ambiguous grouping at length class use"
    else reject sp "unavailable or conflicting length class family"
  | _, _ => reject sp "no preceding length class family"

theorem erase_arrows {s : Source.Signature} (ds : List (Need s)) (b : s.params.Ty)
    (τ : Fin s.params.types.length → Ty n k) (σ : Fin s.params.sizes.length → Core.NumExpr k)
    (ν : Assignment k) :
    ((arrows ds b).subst τ σ).erase ν =
      Core.Ty.arrows (fun j => ((ds.get j).dict.subst τ σ).erase ν) ((b.subst τ σ).erase ν) := by
  induction ds with
  | nil => rfl
  | cons a ds ih => exact congrArg (Core.Ty.arr ((a.dict.subst τ σ).erase ν)) ih

namespace Use
variable (u : Use w notes ns p n cs)
abbrev Index := Fin u.sig.needs.length
def need (i : u.Index) := u.sig.needs.get i
def width (i : u.Index) := u.sizes (u.need i).index
def domain (i : u.Index) := (u.need i).dict.subst u.types u.sizes
def result := u.sig.plain.scheme.body.subst u.types u.sizes
def domains (ν : Assignment k) (i : u.Index) := (u.domain i).erase ν

variable (ν : Assignment k) (ok : Satisfies cs ν)

def ref : Ref w.frag n := ⟨_, u.hom _ (.mk _ (u.admitted ν ok)), fun i => (u.types i).erase ν⟩
theorem layout : (u.ref ν ok).type = Core.Ty.arrows (u.domains ν) (u.result.erase ν) :=
  (Ty.erase_subst u.sig.lower.scheme.body u.types u.sizes ν).symm.trans (erase_arrows ..)

def apply (xs : ∀ i, Term w.frag Γ (u.domains ν i)) : Term w.frag Γ (u.result.erase ν) :=
  Term.apps ((u.ref ν ok).term (u.layout ν ok)) xs

variable {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv n)

def value (xs : @Core.Env _ _ D δ (u.domains ν)) : @Val n D δ (u.result.erase ν) :=
  Core.Curried.uncurry δ _ _ (u.layout ν ok ▸ (u.ref ν ok).eval M δ) xs

theorem eval (xs : ∀ i, Term w.frag Γ (u.domains ν i)) (ρ : Core.Env δ Γ) :
    (u.apply ν ok xs).eval M δ ρ = u.value ν ok M δ (fun i => (xs i).eval M δ ρ) := by
  unfold apply value
  rw [Term.eval_apps, Call.value_cast]

end Use
end Silmaril.Logic.Lem.Numeric.Class.Qualified
