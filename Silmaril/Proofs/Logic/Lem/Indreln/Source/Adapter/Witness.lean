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

private theorem shape_eq {A : TypeModel} {cs : List TypeCtor} (old : Datatype.Agrees cs D A)
    (hf : ∀ k j, Datatype.Supported cs ((s.ctor k).locals.types j)) (δ : TyEnv 0) :
    s.value D δ i = s.value A Fin.elim0 i := by
  have eq : δ = Fin.elim0 := funext fun j => j.elim0
  subst δ
  apply congrArg (fun fields => Tree s fields i)
  funext k
  exact congrArg (fun f : Fin (s.ctor k).locals.arity → Type => ∀ j, f j)
    (funext fun j => congrArg HOL.Pointed.carrier (old.type_eq (hf k j) Fin.elim0))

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
  exact shape_eq (by simp [Datatype.Agrees]) hf δ

theorem over_realizes (old : List TypeCtor) (h : Datatype.Agrees old (ls.over base) base) :
    ls.Realizes old (ls.over base) := by
  intro path x m s i r hl hs _ hf δ
  have hc : @Val 0 (ls.over base) δ (named path x) =
      r.layout.group.value base Fin.elim0 r.layout.index := by
    rw [nullary_val]
    unfold Layouts.over; simp only [hl]
  rw [hc, hs]
  exact shape_eq h hf δ

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
