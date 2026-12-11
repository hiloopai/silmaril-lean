module

public import Silmaril.Logic.Lem.Datatype.Indexed.Model
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Agreement

/-! # Existence and decomposition for parameter-changing groups -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Labels
open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
variable (L : Labels G heads) (I : TypeModel) (ok : L.Checked)

/-- A finite shape is necessary and sufficient at any specific instance. -/
theorem seed_iff {s : Form H} (q : Context heads s) :
    Nonempty (L.Seed s) ↔ Nonempty (L.Value I s q) :=
  ⟨Nonempty.map fun t => L.inhabit I t q, Nonempty.map Sigma.fst⟩

private theorem gate {α : Type} (p q : Prop) [Decidable p] (f : p → Option α)
    (rule : ∀ h, (f h).isSome ↔ q) : (dite p f (fun _ => none)).isSome ↔ p ∧ q := by
  by_cases h : p <;> simp [h, rule]

theorem pool_iff :
    (∀ i, (Group.search L.step H.names.length i).isSome) ↔ ∀ i, Nonempty (L.Seed (.member i)) :=
  ⟨fun h i => ⟨Option.get _ (h i)⟩, fun h i => (h i).elim (Proofs.complete L i)⟩

theorem check_iff (q : ∀ i, Instance (heads i)) :
    L.check?.isSome ↔ (∀ i j, heads i = heads j → i = j) ∧
      (∀ i, heads i ∉ H.old) ∧ ∀ i, Nonempty (L.Value I (.member i) (q i)) := by
  unfold check?; refine gate _ _ _ fun _ => gate _ _ _ fun _ => ?_
  rw [Option.isSome_dite, pool_iff]
  exact forall_congr' fun i => L.seed_iff I (s := .member i) (q i)

theorem install_at (i : H.Index) :
    (L.install I ok).interpret (heads i) = L.meaning I ok i :=
  bindHeads_at I heads (L.meaning I ok) (fun {_ _} => ok.distinct _ _) i

theorem install_other (c : TypeCtor) (outside : ∀ i, heads i ≠ c) :
    (L.install I ok).interpret c = I.interpret c :=
  bindHeads_other I heads (L.meaning I ok) c outside

theorem agrees : Agrees H.old (L.install I ok) I :=
  fun c hc => L.install_other I ok c fun i e => ok.fresh i (e ▸ hc)

theorem value_eq {I J : TypeModel} (same : Agrees H.old I J) {s : Form H} (q : Context heads s) :
    L.Value I s q = L.Value J s q :=
  congrArg Sigma (funext fun t => congrArg HOL.Pointed.carrier (Proofs.payload_eq same L t q))

theorem ready_of {I J : TypeModel} (same : Agrees H.old J I) (r : L.Ready I) : L.Ready J :=
  fun i c j => Proofs.ready_of same _ (r i c j)

theorem realizes (r : L.Ready I) : L.Realizes (L.install I ok) := by
  refine ⟨L.ready_of (L.agrees I ok) r, fun i ν δ => ?_⟩
  rw [L.install_at, L.value_eq (L.agrees I ok) (s := .member i) (ν, δ)]; rfl

theorem Realizes.congr {L : Labels G heads} {I J : TypeModel} (h : L.Realizes I)
    (old : Agrees H.old J I) (kept : ∀ i, J.interpret (heads i) = I.interpret (heads i)) :
    L.Realizes J := by
  refine ⟨L.ready_of old h.ready, fun i ν δ => ?_⟩
  rw [kept, L.value_eq old (s := .member i) (ν, δ)]; exact h.carrier i ν δ

section Powers
variable {L I} {p : TypeCtor} {s : Field H} (d : Input) (a : Label heads p s)

theorem erase_power (ν : Sizes p.numArity) :
    (Label.power d a).template.erase ν = .arr (d.template.erase ν) (a.template.erase ν) := rfl

/-- Evaluation recovers exactly the subtree at the selected input. -/
theorem Realizes.apply_field (h : L.Realizes I) (q : Instance p) (r : a.Ready I)
    (x : L.Value I (.power d a.form) (a.context I q)) (j : d.Index) :
    h.fieldEquiv q (.power d a) r x (d.equiv I q.1 q.2 j) =
      h.fieldEquiv q a r ((L.powerEquiv I d _ x) j) :=
  congrArg (fun k => h.fieldEquiv q a r ((L.powerEquiv I d _ x) k))
    ((d.equiv I q.1 q.2).symm_apply_apply j)

end Powers

section Wrapped
variable {L I} {p : TypeCtor} {s : Field H} (w : Positive.Wrapper)
    (safe : w.head :: w.header.old ⊆ H.old) (ws : Fin w.head.numArity → NumExpr p.numArity)
    (a : Label heads p s)

/-- Erasure leaves the nominal application intact, even at a changing width. -/
theorem erase_wrap (ν : Sizes p.numArity) :
    (Label.wrap w safe ws a).template.erase ν =
      .named w.head (fun j => (ws j).eval ν) (fun _ => a.template.erase ν) := rfl

/-- Reading the typed argument through the earlier model exposes exactly
the same shape and the recursively interpreted children. -/
theorem Realizes.unpack_field (h : L.Realizes I) (q : Instance p)
    (r : (Label.wrap w safe ws a).Ready I) (x : L.Value I (.wrap w a.form) (a.context I q)) :
    Label.unpack q w ws a r.1 (h.fieldEquiv q (.wrap w safe ws a) r x) =
      (L.wrapEquiv I w _ x).map (h.fieldEquiv q a r.2) :=
  (Label.unpack q w ws a r.1).apply_symm_apply _

end Wrapped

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
