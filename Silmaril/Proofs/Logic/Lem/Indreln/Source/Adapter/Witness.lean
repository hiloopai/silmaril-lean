module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs

open Core Generation

variable (ls : Layouts) (base : TypeModel)

theorem types_agree : Datatype.Agrees ls.heads (ls.types base) (ls.extend base) := by
  intro c hc
  obtain ⟨hu, hm⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2
  funext sizes args
  rw [Layouts.types, TypeModel.bind_other _ (bne_iff_ne.mp hm).symm,
    TypeModel.bind_other _ (bne_iff_ne.mp hu).symm]

variable {D : TypeModel} (agree : Datatype.Agrees ls.heads D (ls.extend base))
  (path : Elaboration.Key) (x : String) {m : Nat} {s : Shape 0 m} {i : Fin m} {r : Registered}

include agree in
theorem layout_value (hl : ls.lookup (nullary path x) = some r)
    (hs : r.layout = ⟨m, s, i⟩) (hu : nullary path x ≠ unitHead)
    (hf : ∀ k j, uniform ((s.ctor k).locals.types j)) (δ : TyEnv 0) :
    s.value D δ i = @Val 0 D δ (named path x) := by
  have hm : nullary path x ≠ maybeHead := fun e => by cases congrArg TypeCtor.arity e
  have key : nullary path x ∈ ls.heads := by
    obtain ⟨l, t, h, _⟩ := List.lookup_eq_some_iff.mp hl
    simp [Layouts.heads, h, hu, hm]
  have hc : @Val 0 D δ (named path x) = r.layout.value := by
    rw [nullary_val, agree _ key]
    unfold Layouts.extend; simp only [hl]
  rw [hc, hs]
  have eq : δ = Fin.elim0 := funext fun j => j.elim0
  subst δ
  have old : Datatype.Agrees [] D TypeModel.unit := by simp [Datatype.Agrees]
  apply congrArg (fun fields => Tree s fields i)
  funext k
  exact congrArg (fun f : Fin (s.ctor k).locals.arity → Type => ∀ j, f j)
    (funext fun j => congrArg HOL.Pointed.carrier (old.type_eq (hf k j) Fin.elim0))

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
