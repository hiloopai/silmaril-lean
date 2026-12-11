module

public import Silmaril.Logic.Lem.Datatype.Indexed.Model
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Agreement

/-! # Existence and decomposition for parameter-changing groups -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Labels
open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
variable (L : Labels G heads) (I : TypeModel) (ok : Checked G heads)

/-- A finite shape is necessary and sufficient at any specific instance. -/
theorem seed_iff {s : Field H} (q : Context heads s) :
    Nonempty (G.Seed s) ↔ Nonempty (L.Value I s q) :=
  ⟨Nonempty.map fun t => L.inhabit I t q, Nonempty.map Sigma.fst⟩

private theorem gate {α : Type} (p q : Prop) [Decidable p] (f : p → Option α)
    (rule : ∀ h, (f h).isSome ↔ q) : (dite p f (fun _ => none)).isSome ↔ p ∧ q := by
  by_cases h : p <;> simp [h, rule]

theorem check_iff (q : ∀ i, Instance (heads i)) :
    (check? G heads).isSome ↔ (∀ i j, heads i = heads j → i = j) ∧
      (∀ i, heads i ∉ H.old) ∧ ∀ i, Nonempty (L.Value I (.member i) (q i)) := by
  unfold check?; refine gate _ _ _ fun _ => gate _ _ _ fun _ => ?_
  rw [Option.isSome_dite, Group.pool_iff]
  exact forall_congr' fun i => L.seed_iff I (s := .member i) (q i)

theorem install_at (i : H.Index) :
    (L.install I ok).interpret (heads i) = L.meaning I ok i :=
  bindHeads_at I heads (L.meaning I ok) (fun {_ _} => ok.distinct _ _) i

theorem install_other (c : TypeCtor) (outside : ∀ i, heads i ≠ c) :
    (L.install I ok).interpret c = I.interpret c :=
  bindHeads_other I heads (L.meaning I ok) c outside

theorem agrees : Agrees H.old (L.install I ok) I :=
  fun c hc => L.install_other I ok c fun i e => ok.fresh i (e ▸ hc)

theorem value_eq {I J : TypeModel} (same : Agrees H.old I J) {s : Field H} (q : Context heads s) :
    L.Value I s q = L.Value J s q :=
  congrArg Sigma (funext fun t => congrArg HOL.Pointed.carrier (Proofs.payload_eq same L t q))

theorem realizes : L.Realizes (L.install I ok) := by
  intro i ν δ
  rw [L.install_at, L.value_eq (L.agrees I ok) (s := .member i) (ν, δ)]; rfl

theorem Realizes.congr {L : Labels G heads} {I J : TypeModel} (h : L.Realizes I)
    (old : Agrees H.old J I) (kept : ∀ i, J.interpret (heads i) = I.interpret (heads i)) :
    L.Realizes J := by
  intro i ν δ
  rw [kept, L.value_eq old (s := .member i) (ν, δ)]; exact h i ν δ

namespace Realizes
variable {L I} (h : L.Realizes I) (i : H.Index) (q : Instance (heads i))
variable (c : G.Tag i) (xs : Curried.Args q.2 (L.args i q.1 c))

@[expose] def make : Val q.2 (self (heads i) q.1) := (h.out i q).symm ⟨c, xs⟩

@[simp] theorem out_make : h.out i q (h.make i q c xs) = ⟨c, xs⟩ :=
  (h.out i q).apply_symm_apply _

theorem exhaustive (v : Val q.2 (self (heads i) q.1)) : ∃ d ys, v = h.make i q d ys :=
  ⟨(h.out i q v).1, (h.out i q v).2, ((h.out i q).symm_apply_apply v).symm⟩

theorem make_iff (d : G.Tag i) (ys : Curried.Args q.2 (L.args i q.1 d)) :
    h.make i q c xs = h.make i q d ys ↔ c = d ∧ HEq xs ys := by
  rw [← (h.out i q).injective.eq_iff, out_make, out_make, Sigma.mk.inj_iff]

end Realizes
end Silmaril.Logic.Lem.Datatype.Indexed.Labels
