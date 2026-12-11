module

public import Silmaril.Logic.HOL4.FromLem.Family.Model.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Translation

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Family

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4
open Silmaril.Logic.HOL4.FromLem Silmaril.Logic.HOL4.FromLem.Family

variable {n : Nat} {F G : Core.Fragment} {T : Core.TypeModel} {l : Layout n}

theorem model_map (b : Binding F l) (f : Core.Hom F G) (M : Core.Model G) (δ : Core.TyEnv n) :
    model (l := l) (b.map f) M δ = model b (M.reduct f) δ := by
  apply congrArg (l.values _)
  funext i τ
  have e : source (l := l) (b.map f) i = (source b i).map f := by
    simp only [source, Lem.ToHOL.Binding.map, List.getElem_map]
  unfold meaning
  apply eq_of_heq
  apply (cast_heq _ _).trans
  apply HEq.trans _ (cast_heq _ _).symm
  rw [e]
  rfl

private theorem values_at (l : Layout n) (H : Families l.vocab.ops)
    (v : ∀ i, (l.scheme i).Meaning H) (i : Fin l.table.slots.length) :
    (l.values H v).value _ _ (l.names.declared l.scheme i) = v i := by
  have aux (j : Fin l.table.slots.length) (e : l.scheme j = l.scheme i) (eq : j = i) :
      (e ▸ v j : (l.scheme i).Meaning H) = v i := by cases eq; rfl
  apply aux
  simp

theorem eval_at (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n)
    {j : Nat} {r : Core.Ref F n} (h : b.refs[j]? = some r)
    (fit : l.table.slots[j]? = some r.type)
    {Δ : List (Ty l.vocab.ops 0)} (η : Env (l.vocab.model T δ) Δ) :
    HEq ((l.at fit).denote (model b M δ) η) (r.eval M δ) := by
  let i : Fin l.table.slots.length := ⟨j, (List.getElem?_eq_some_iff.mp fit).1⟩
  have e : source b i = r := (List.getElem?_eq_some_iff.mp h).2
  have ec : ∀ (a : Core.Ty n) (eq : l.table.slots.get i = a),
      HEq ((eq ▸ l.slot i : Term l.sig Δ (l.vocab.ground a)).denote (model b M δ) η)
        ((l.slot i).denote (model b M δ) η) := by rintro _ rfl; rfl
  apply (ec _ (List.getElem?_eq_some_iff.mp fit).2).trans
  unfold Layout.slot
  apply (denote_cast (N := model b M δ) (Fam.subst_ground (l.vocab.ground (l.table.slots.get i)) Fin.elim0)
    (.const ⟨l.names.key i, l.scheme i, Fin.elim0⟩ (l.names.declared _ i)) η).trans
  change HEq ((l.values _ _).value _ _ (l.names.declared _ i) Fin.elim0) _
  rw [values_at]
  exact (cast_heq _ _).trans (e ▸ HEq.refl ((source b i).eval M δ))

end Silmaril.Proofs.Logic.HOL4.FromLem.Family
