module

public import Silmaril.Logic.Lem.Numeric.Shallow.Standard
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

public section
namespace Silmaril.Logic.Lem.Numeric.Proofs
open Elaboration (Frame Scope Namespace Job bindingRhs publicNames)
open Shallow (FamilyValue)
variable {w : Frame} {ns : Namespace} {e : Surface.ExprNode} {sig : Source.Signature} {T : Core.TypeModel}
    (u : Adapter.Forward w ns e sig) (M : @Core.Model (Vector.types T) w.frag)

theorem denote :
    sig.scheme.denote M u.ref.expr = u.family.denote M := by
  let _ := Vector.types T
  apply congrArg (sig.scheme.valuesEquiv _)
  funext a sym δ
  cases sym with
  | mk ν ok => exact eq_of_heq (Global.eval_expr u.ref ν ok δ (fun i => i.elim0))

private theorem erase_prefix {n k} (ds : List (Ty n k)) (b : Ty n k) (ν : Assignment k) :
    (ds.foldr Ty.arr b).erase ν = Core.Ty.arrows (fun i => (ds.get i).erase ν) (b.erase ν) := by
  induction ds with
  | nil => rfl
  | cons a ds ih => exact congrArg (Core.Ty.arr (a.erase ν)) ih

theorem eval_eta (ν : Assignment sig.params.sizes.length)
    (ok : Satisfies sig.scheme.ranges ν) (δ : Core.TyEnv sig.params.types.length) :
    letI := Vector.types T
    ∃ (ds : List sig.params.Ty) (b : sig.params.Ty), ds.length = u.binders.length ∧
      ∃ eq : sig.scheme.body.erase ν = Core.Ty.arrows (fun i => (ds.get i).erase ν) (b.erase ν),
        HEq (sig.scheme.denote M u.ref.expr ν ok δ)
          (Core.Curried.curry δ _ _ (Core.Curried.uncurry δ _ _
            (Eq.ndrec (motive := Core.Val δ) (M _ (u.family.symbol ν ok) δ) eq))) := by
  let _ := Vector.types T
  obtain ⟨ds, b, len, arr, _⟩ := u.arrows
  have eq := (congrArg (fun a : sig.params.Ty => a.erase ν) arr.symm).trans (erase_prefix ds b ν)
  refine ⟨ds, b, len, eq, ?_⟩
  rw [denote u, Datatype.curry_uncurry]
  exact (u.family.denote_at M ν ok δ).trans (eqRec_heq _ _).symm

variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)

theorem forwarded {s l ts binding pub x rhs path}
    (job : Job.install s ⟨l, .value (.plain ts binding)⟩ pub ∈ d.development.files.jobs)
    (family : pub.families ≠ []) (shape : bindingRhs binding = some (x, rhs))
    (unsigned : s.familySpecs.lookup x.val = none) (bare : (Adapter.freeParams rhs).sizes = [])
    (key : (publicNames d.development.exports).Resolves path (s.key x.val)) :
    let hd := d.development.files.extension.types_eq.trans d.prepared.vectors.symm
    ∃ (sig : Source.Signature) (u : Adapter.Forward d.development.world.frame s.visible rhs.val sig)
      (v : FamilyValue d.development path sig.profile),
      (∃ ν, Satisfies sig.scheme.ranges ν) ∧ v.key = s.key x.val ∧ u.key ≠ v.key ∧
      v.atModel hd = u.family.denote (d.development.world.runtimeAt hd) := by
  let _ := Vector.types d.prepared.types
  obtain ⟨_, _, h, _, meaning⟩ := d.numeric job family
  cases Option.some.inj (h.symm.trans shape)
  rcases meaning with ⟨w, _, _, fresh, b, hd, hv, _, ⟨old, kept⟩, m, found⟩ | ⟨w, i, _, _, _, b, _⟩
  · rcases b.lowers with ⟨_, nonempty, _⟩ | ⟨_, u, term⟩
    · exact (nonempty unsigned bare).elim
    have neq : u.key ≠ s.key x.val := fun eq => by simpa [eq, fresh] using u.found
    have present := kept _ _ u.found
    let lifted : Adapter.Forward d.development.world.frame s.visible rhs.val b.sig :=
      {u with hom := u.hom.comp old.hom, found := present, exclusive := (d.development.family_key present).2}
    refine ⟨b.sig, lifted, ⟨_, key, m.hom, found⟩, b.inhabited, rfl, neq, ?_⟩
    exact m.denote.trans ((congrArg (b.sig.scheme.denote (w.runtimeAt hd)) term).trans
      ((denote u _).trans (congrArg u.family.denote old.agrees).symm))
  · obtain ⟨_, _, hs, _⟩ := b.declared
    cases unsigned.symm.trans hs

theorem family_markers {s decl pub} (job : Job.install s decl pub ∈ d.development.files.jobs) :
    let new := pub.families.map s.key
    (s.install pub decl.val).exports.symbols.families = new ++ s.exports.symbols.families ∧
    (s.install pub decl.val).visible.symbols.families = new ++ s.visible.symbols.families ∧
    ∀ k ∈ new, d.development.world.lookup k = none ∧ ∃ f, d.development.world.familyAt k = some f := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Scope.install; split <;> rfl
  · unfold Scope.install; split <;> rfl
  · intro k mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, _, _, _, supplied, _⟩ := d.development.installed job
    obtain ⟨_, _, _, found, _⟩ := supplied x hx
    exact ⟨(d.development.family_key found).2, _, found⟩

end Silmaril.Logic.Lem.Numeric.Proofs
