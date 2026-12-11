module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Thms

/-! # Ordered recursive headers in the structural source judgment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Indreln.Binders
open Recursion.HigherOrder.Mutual.Sized (Header)
variable {k : Nat} {q : Bool} (h : Header k q) (f : Fin k)
  (sizes : h.params.sizes ≠ []) (pop : Nonempty h.Index) (r : ∀ i j, h.Route i j)
  (unique : ∀ i, Function.Injective (fun d => (h.need i d).key))

/-- No solver or interpretation enters this construction. Reverse
routes are inverse by uniqueness of the *nominal* predicates. -/
def Sized.fromRoutes : Sized h.params.types k where
  names := h.params.sizes
  numeric := sizes
  ranges := h.ranges
  populated := by obtain ⟨v⟩ := pop; exact ⟨v.val, v.property⟩
  body i := (h.plain i).scheme.body
  needs := h.needs
  order.first := f
  order.pick i :=
    ⟨(r f i).pick, (r i f).pick,
      fun d => unique i (((r i f).nominal _).trans ((r f i).nominal d)),
      fun d => unique f (((r f i).nominal _).trans ((r i f).nominal d))⟩
  order.same i d := Prod.ext ((r f i).nominal d) ((r f i).layout d)

theorem Sized.fromRoutes_spec (i) : (Sized.fromRoutes h f sizes pop r unique).spec i = h.spec i := rfl

/-- Forwarding from any caller to any peer, including higher-order
occurrences, agrees with observing both in common coordinates. -/
theorem Sized.forward {D : TypeModel} (v : h.Index) (δ : TyEnv h.params.types.length)
    (i j : Fin k) :
    let a := Sized.fromRoutes h f sizes pop r unique
    ∀ ds : @Env _ _ D δ ((Members.sized a).dicts v).ctx,
      ((r i j).ren v).pull ((a.permutation v i).ren.pull ds) = (a.permutation v j).ren.pull ds := by
  intro a ds
  have eq : ((r i j).ren v).comp (a.permutation v i).ren = (a.permutation v j).ren :=
    funext fun d => Subtype.ext (Fin.ext (congrArg (fun x : h.Input f => x.val)
      (h.route_comp f (r f i) (r i j) (r f j) (unique f) d)))
  exact (pull_comp δ _ _ ds).symm.trans (congrArg (fun t => Ren.pull t ds) eq)

variable {h} {w notes s P} (o : Recursion.HigherOrder.Mutual.Sized.Ordered.Group h w notes s P)

/-- Extract the same requirements from a checked ordered matrix. -/
def Sized.ofOrdered (sizes : h.params.sizes ≠ []) : Sized h.params.types k :=
  Sized.fromRoutes h ⟨0, o.nonempty⟩ sizes o.populated o.route
    (Recursion.HigherOrder.Mutual.Sized.Ordered.key_injective o)

theorem Sized.ofOrdered_promised (sizes : h.params.sizes ≠ []) (g : Store) (log : g.numeric = notes) (i) :
    (Members.sized (Sized.ofOrdered o sizes)).Promised g s h.name i := by
  obtain ⟨_, _, _, _, _, pending, spec⟩ := (Recursion.HigherOrder.Mutual.Sized.Ordered.matrix o).signed i
  exact ⟨pending, log.symm ▸ spec⟩

section References
variable {ps : List String} {F : Fragment} {D : TypeModel} {u : Store} {scope : Elaboration.Scope}
  {name : Fin k → String} (ι : Hom (Qualified.fragment u) F) (M : @Model D F)
  (N : Model u.frag) (δ : TyEnv ps.length)

variable (a : Sized ps k) (ν : (Members.sized a).Index)
  (seen : ∀ i, (Numeric.Class.signatures u.numeric).lookup (scope.key (name i)) = some (a.spec i))

/-- These references can be used directly in `Decisions.sides`.
They reapply the public symbol at the same width in its written order. -/
def Sized.refs : Refs F ((Members.sized a).dicts ν) ((Members.sized a).types ν) :=
  fun i => (a.permutation ν i).ref (ι _ (.family _ _ (seen i) ν.val ν.property)) (Qualified.lower_eq (a.spec i) ν.val)

theorem Sized.public_refs :
    (Members.sized a).Public scope name N (M.reduct ι) δ ν (fun i => (a.refs ι ν seen i).value M δ) :=
  fun i => ⟨seen i, ((a.permutation ν i).ref_value _ (Qualified.lower_eq (a.spec i) ν.val) M δ).symm⟩

variable (b : Requirements ps k) (ts : Ctx ps.length k)
  (found : ∀ i, (Qualified.inventory u).context.qualified.lookup (scope.key (name i)) = some (b.spec ts i))

def Requirements.refs : Refs F ((Members.qualified ts b).dicts ()) ts :=
  fun i => (b.permutation ts i).ref (ι _ (.value _ _ (found i))) rfl

theorem Requirements.public_refs :
    (Members.qualified ts b).Public scope name N (M.reduct ι) δ () (fun i => (b.refs ι ts found i).value M δ) :=
  fun i => ⟨found i, ((b.permutation ts i).ref_value _ rfl M δ).symm⟩

end References
end Silmaril.Logic.Lem.Reconstruction.Language.Groups
