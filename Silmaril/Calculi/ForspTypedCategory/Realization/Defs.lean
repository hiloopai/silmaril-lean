module

public import Silmaril.Calculi.ForspTypedCategory.Thms

/-! # Typed semantic inputs together with concrete representatives -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory ForspTyped Forsp.Reference

/-- Keeping both components avoids choosing a closure for an arbitrary
mathematical function or discarding the allocation state of a real store. -/
structure Realization (A : Interface) where
  point : A.Space
  store : State
  related : Related A.ctx A.stack point store

variable {A B C : Interface} {body : Value}

/-- Transport a realization along a typed program. The store is uniquely
specified by the partial semantics for the given labelling of its code. -/
noncomputable def transport (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A) :
    Realization B :=
  let h := adequacy f hb z.related
  ⟨semantics.map f z.point, h.choose, h.choose_spec.2.1⟩

theorem transport_silent (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A) :
    Silent z.store.world (transport f hb z).store.world :=
  (adequacy f hb z.related).choose_spec.1

theorem transport_iff (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A)
    (r : Partial.Outcome String Int64 Prim World) :
    Partial.denote rules (Forsp.graph handler) body z.store r ↔
      r = .ok (transport f hb z).store :=
  (adequacy f hb z.related).choose_spec.2.2 r

/-- Use the canonical labelling for composition. -/
noncomputable def lift (f : A ⟶ B) : Realization A → Realization B :=
  transport f (.refl _)

end Silmaril.Calculi.ForspTypedCategory
