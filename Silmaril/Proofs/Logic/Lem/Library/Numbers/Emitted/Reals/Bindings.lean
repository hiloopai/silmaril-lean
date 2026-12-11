module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Defs
import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Standard.Carriers
import all Init.Data.String.Defs

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
open Core
open scoped Shallow
variable {t ss} {d : Standard.Linked t ss}

private noncomputable def entry (d : Standard.Linked t ss) (p : Prim) : Op (D d.prepared.types) :=
  ⟨"Num", p.name, p.ty, p.run d.prepared.types (t == .isabelle)⟩

private theorem lookup {p} (b : Binding d p) :
    d.prepared.numbers.lookup ["Num",p.name] =
      some (Standard.numberAt (d.prepared.realTypes.trans d.prepared.rationals.eq_types.symm) (entry d p)) := by
  have on : t = .hol ∨ t = .isabelle := by
    have ht := b.on; cases t <;> first | exact Or.inl rfl | exact Or.inr rfl | cases ht
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp b.reals
  unfold Standard.Prepared.numbers
  rw [hm]
  simp only [Option.map_some, Option.getD_some, (m d.prepared.types).property]
  rcases on with rfl | rfl <;> rcases p with _|_|_|_|_|_|⟨_|_|_⟩|⟨_|_|_|_⟩ <;> lem_rfl

private theorem transport {A B} (e : A = B) (o : Op A) {v}
    (h : (Standard.numberAt e o).Realized v) : o.Realized v := by
  cases e; rwa [Standard.numberAt_eq] at h

public theorem binding {p} (b : Binding d p) :
    source d b.term = p.run d.prepared.types (t == .isabelle) := by
  have h := transport _ _ (Agreement.installed d b.job (lookup b))
  obtain ⟨_, c, hc, hv⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (b.found.symm.trans hc))).2
  let _ := D d.prepared.types
  let M := d.development.world.runtimeAt (types d)
  have hr := (Ref.mk (entry d p).scheme b.sym Ty.param).eval_term p.ty.subst_id M Fin.elim0
    (Γ := Fin.elim0) (fun i => i.elim0)
  have hval (δ) : HEq ((entry d p).run δ) (entry d p).value := by
    unfold Op.run atEnv; exact cast_heq _ _
  exact eq_of_heq (hr.trans ((heq_of_eq (hv _)).trans (hval _)))

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
