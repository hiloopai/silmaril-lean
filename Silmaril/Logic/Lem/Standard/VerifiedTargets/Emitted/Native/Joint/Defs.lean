module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Thms

/-! # Placing multiple native readbacks in one specialized Isabelle/HOL signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core Lem.ToHOL

variable {F G : Fragment} {D : TypeModel} {a : Ty 0}

def Branch.map (f : Hom F G) (b : Branch F) : Branch G :=
  ⟨b.type, b.left.map f, b.right.map f⟩

namespace ImportsTable

def key (I : ImportsTable F) (r : Ref F 0) := (I.name r, r.type)

/-- A change of symbols only. The type arguments, application tree
and binders of each decoded expression remain intact. -/
structure Placement (I : ImportsTable F) (J : ImportsTable G) where
  map : Hom F G
  mem : ∀ r ∈ I.instances, r.map map ∈ J.instances
  name : ∀ r ∈ I.instances, J.name (r.map map) = I.name r

namespace Placement
variable {I : ImportsTable F} {J : ImportsTable G} (p : Placement I J)

theorem key_eq {r} (hr : r ∈ I.instances) : J.key (r.map p.map) = I.key r :=
  Prod.ext (p.name r hr) rfl

def Agrees (M : @Model D F) (N : @Model D G) :=
  ∀ r ∈ I.instances, (r.map p.map).eval N Fin.elim0 = r.eval M Fin.elim0

theorem of_reduct {M : @Model D F} {N : @Model D G} (h : N.reduct p.map = M) : p.Agrees M N := by
  subst M; exact fun _ _ => rfl

theorem covered {v : Closed F a} (hr : refs v ⊆ I.instances) : refs (v.map p.map) ⊆ J.instances := by
  rw [refs_map]; intro _ h
  obtain ⟨r, hx, rfl⟩ := List.mem_map.mp h; exact p.mem r (hr hx)

noncomputable section
variable (locals : List (Ty 0))

def sentence (v : Closed F .bool) (hd : domains v ⊆ locals) (hr : refs v ⊆ I.instances) :=
  J.sentence locals (v.map p.map) (by rw [domains_map]; exact hd) (p.covered hr)

def equation (b : Branch F) (hd : b.domains ⊆ locals) (hr : b.refs ⊆ I.instances) :=
  J.equation locals (b.map p.map)
    (by simpa only [Branch.domains, Branch.map, domains_map] using hd)
    (List.append_subset.mpr ⟨p.covered (List.append_subset.mp hr).1, p.covered (List.append_subset.mp hr).2⟩)

end
end Placement
end ImportsTable

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
