module

public import Silmaril.Logic.Lem.Datatype.Indexed.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Proofs
open Core
variable {H : Header} {heads : H.Index → TypeCtor} {I J : TypeModel}
  (same : Agrees H.old I J) {s : Field H}

include same in
theorem context_eq {p : TypeCtor} (a : Label heads p s) (q : Instance p) :
    a.context I q = a.context J q := by
  induction a with
  | atom t => exact Template.denote_eq same _ _ t.1 t.2
  | child i ws ts =>
    exact congrArg (Prod.mk _) (funext fun j => Template.denote_eq same _ _ (ts j).1 (ts j).2)
  | prod x y hx hy => exact congrArg₂ Prod.mk hx hy
  | list x hx | power _ x hx | wrap _ _ _ x hx => exact hx

include same in
theorem ready_of {p : TypeCtor} (a : Label heads p s) (r : a.Ready J) : a.Ready I := by
  induction a with
  | atom | child => trivial
  | prod _ _ l t => exact ⟨l r.1, t r.2⟩
  | list _ ih | power _ _ ih => exact ih r
  | wrap w safe _ _ ih => exact ⟨w.congr r.1 (fun c hc => same c (safe hc)), ih r.2⟩

include same in
theorem payload_eq {G : Group H} (L : Labels G heads) {s : Form H} (t : L.Seed s) (q : Context heads s) :
    L.payload I t q = L.payload J t q := by
  induction t with
  | atom => rfl
  | node i c xs ih =>
    apply congrArg Labels.tuple
    funext j
    exact (ih j _).trans (congrArg (L.payload J (xs j)) (context_eq same _ _))
  | pair _ _ ha hb => exact congrArg₂ prodCarrier (ha _) (hb _)
  | many _ _ ih | power _ _ ih | wrapped _ _ _ ih => exact congrArg Labels.tuple (funext fun j => ih j q)

variable {G : Group H} (L : Labels G heads)

private theorem stable (p : L.Pool) (fixed : ∀ i, (L.step p i).isSome → (p i).isSome)
    {a : Form H} (t : L.Seed a) : (L.fill p a).isSome := by
  induction t with
  | atom | many => rfl
  | pair x y hx hy =>
    obtain ⟨_, ex⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨_, ey⟩ := Option.isSome_iff_exists.mp hy
    simp [Labels.fill, ex, ey]
  | node i c xs ih => exact fixed i ((Group.tryNodes_iff p i _ _).mpr (.inr ⟨c, ih⟩))
  | power d _ ih => simpa only [Labels.fill, Option.isSome_map] using ih d.first
  | wrapped w t _ ih => simpa only [Labels.fill, Option.isSome_map] using w.witness_complete t _ ih

theorem complete (i : H.Index) (x : L.Seed (.member i)) : (Group.search L.step H.names.length i).isSome :=
  Group.search_complete _ (fun p j h => (Group.tryNodes_iff p j _ _).mpr (.inl h))
    (fun p fixed _ t => stable L p fixed t) i x

end Silmaril.Logic.Lem.Datatype.Indexed.Proofs
