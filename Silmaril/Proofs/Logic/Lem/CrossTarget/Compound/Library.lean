module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Defs

namespace Silmaril.Logic.Lem.CrossTarget.Compound.Proofs
open Core Elaboration
variable {l r : World} {ss tt : Sources} {m : Bool}

private theorem finds {allowed : Key → Prop}
    (eq : (Development.runtime l).reduct (toHOL : Hom (dependencies l r allowed) _) =
      (Development.runtime r).reduct toIsa)
    {s : Scheme} (c : Binding l r allowed s) {k : Key} (key : c.key = k) (ok : allowed k) :
    (registered? eq k ok).isSome := by
  subst k
  unfold registered?
  split
  next a x b y h i =>
    have : b = a :=
      (congrArg Sigma.fst (Option.some.inj (i.symm.trans c.right))).trans
        (congrArg Sigma.fst (Option.some.inj (c.left.symm.trans h)))
    simp only [dite_eq_left this, Option.isSome_some]
  next h => exact (h _ _ _ _ c.left c.right).elim

public theorem number?_iff (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle tt)
    (types : h.prepared.types = i.prepared.types)
    (on : h.prepared.reals?.isSome = i.prepared.reals?.isSome)
    (k : Key) : (number? h i types on k).isSome ↔ Library.Numbers.Agreement.admitted h i k := by
  unfold number?
  split
  next ok =>
    obtain ⟨s, c, e⟩ := Library.Numbers.Agreement.binding h i types on ok
    exact iff_of_true (finds _ c e _) ok
  next bad => exact iff_of_false Bool.false_ne_true bad

public theorem collection?_iff (d : Linked ss m) (run : linkSources ss m (profile := Standard.mathematical) = .ok d)
    (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts) (o : Library.Collections.Op) :
    (collection? d run layouts o).isSome ↔ d.uniformCollection o := by
  unfold collection?
  split
  next ok =>
    obtain ⟨c, e⟩ := d.collection_binding ok
    exact iff_of_true (finds _ c e _) ok
  next bad => exact iff_of_false Bool.false_ne_true bad

end Silmaril.Logic.Lem.CrossTarget.Compound.Proofs
