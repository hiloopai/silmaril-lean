module

public import Silmaril.SSA.Krishnaswami.Ord.Example.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Example.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord.Example

open Flow

theorem proof_rooted : Rooted par := by
  rintro ⟨⟨_, x⟩, _⟩
  match x with
  | .z => exact .step (.refl _)
  | .s .z => exact .step (.step (.refl _))

theorem proof_not_derives_flat : ¬ iface.Derives all flat := by
  intro h
  have hder := Iface.derives_iff.1 h
  have hi : (⟨nat, .bnd (some loop) .z⟩ : (A : sig.Ty) × iface.VarName A) ∈
      (iface.flowOn all).use (some ⟨body, trivial⟩) :=
    mem_names.2 ⟨.s .z, rfl⟩
  rcases hder.scope _ hi with hinp | ⟨a, ha, hb⟩
  · obtain ⟨x, hx⟩ := mem_names.1 hinp
    cases hx
  · obtain rfl : a = none := Anc.eq_main ha
    have hb' : (∃ y : Var (bnd none) nat, (GVar.bnd none y : iface.VarName nat) =
        .bnd (some loop) .z) ∨
        ∃ e : Var (ent (none : Option (Lab N))) nat, iface.entName none e =
          .bnd (some loop) .z := hb
    rcases hb' with ⟨y, hy⟩ | ⟨e, -⟩
    · cases hy
    · cases e

end SSA.Ord.Example
