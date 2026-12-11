module

public import Silmaril.Logic.Lem.Datatype.Model.Defs
public import Silmaril.Logic.Lem.Datatype.Template.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Model.Install
import Silmaril.Proofs.Logic.Lem.Datatype.Model.Admission

/-! # Model extension, no confusion, pattern inversion and record updates -/

public section

namespace Silmaril.Logic.Lem.Datatype
open Core
variable {H : Header} {G : Group H}

theorem Header.values_eq {I J : TypeModel} (e : Agrees H.old I J)
    (ν : Sizes H.lengths) (δ : TyEnv H.params) : H.values I ν δ = H.values J ν δ :=
  funext fun a => congrArg HOL.Pointed.carrier (a.val.denote_eq e ν δ a.property)

theorem bindHeads_at {k} (I : TypeModel) (cs : Fin k → TypeCtor) (meaning : ∀ i, (cs i).Meaning)
    (distinct : Function.Injective cs) (i : Fin k) :
    (bindHeads I cs meaning).interpret (cs i) = meaning i :=
  Proofs.bindHeads_at I cs meaning distinct i

theorem bindHeads_other {k} (I : TypeModel) (cs : Fin k → TypeCtor) (meaning : ∀ i, (cs i).Meaning)
    (c : TypeCtor) (fresh : ∀ i, cs i ≠ c) :
    (bindHeads I cs meaning).interpret c = I.interpret c :=
  Proofs.bindHeads_other I cs meaning c fresh

namespace Group

variable (ok : G.Checked) (I : TypeModel)

theorem Checked.install_at (i : H.Index) :
    (ok.install I).interpret (H.head i) = ok.meaning I i :=
  bindHeads_at I H.head (ok.meaning I) (fun {_ _} => ok.distinct _ _) i

theorem Checked.install_other (c : TypeCtor) (fresh : ∀ i, H.head i ≠ c) :
    (ok.install I).interpret c = I.interpret c :=
  bindHeads_other I H.head (ok.meaning I) c fresh

theorem Checked.agrees : Agrees H.old (ok.install I) I :=
  fun c hc => ok.install_other I c fun i e => ok.fresh i (e ▸ hc)

theorem Checked.realizes : G.Realizes (ok.install I) := by
  intro ν δ i
  change ((ok.install I).interpret (H.head i) ν δ).carrier = _
  rw [ok.install_at, Header.values_eq (ok.agrees I)]; rfl

theorem Realizes.congr {I J : TypeModel} (h : G.Realizes I) (e : Agrees H.old J I)
    (heads : ∀ i, J.interpret (H.head i) = I.interpret (H.head i)) : G.Realizes J := by
  intro ν δ i
  change (J.interpret (H.head i) ν δ).carrier = _
  rw [heads, Header.values_eq e]; exact h ν δ i

/-- A finite recipe is independent of the choice of external pointed carriers. -/
theorem seed_iff (ν : Sizes H.lengths) (δ : TyEnv H.params) (s : Field H) :
    Nonempty (G.Seed s) ↔ Nonempty (G.Tree (H.values I ν δ) s) :=
  ⟨Nonempty.map (Tree.map (fun a _ => (@Ty.denote _ I δ (a.val.erase ν)).point)),
    Nonempty.map (Tree.map (fun _ _ => ()))⟩

theorem search_complete {k : Nat} {S : Fin k → Type} (grow : Table S → Table S)
    (keep : ∀ p i, (p i).isSome → (grow p i).isSome)
    (stable : ∀ p, (∀ i, (grow p i).isSome → (p i).isSome) → ∀ i, S i → (p i).isSome)
    (i : Fin k) (x : S i) : (search grow k i).isSome :=
  Proofs.search_complete grow keep stable i x

theorem tryNodes_iff {S : H.Index → Type} (p : Table S) (i : H.Index)
    {A : (c : G.Tag i) → G.Slot i c → Type}
    (field : ∀ c j, Option (A c j)) (node : ∀ c, (∀ j, A c j) → S i) :
    (G.tryNodes p i field node).isSome ↔ (p i).isSome ∨ ∃ c, ∀ j, (field c j).isSome :=
  Proofs.tryNodes_iff p i field node

/-- Completeness for one member even when other members lack witnesses. -/
theorem searchWith_iff {V : H.Atom → Type} (leaf : ∀ a, Option (V a))
    (supply : ∀ a, V a → (leaf a).isSome) (i : H.Index) :
    (search (G.stepWith leaf) H.names.length i).isSome ↔ Nonempty (G.Tree V (.member i)) :=
  ⟨fun h => ⟨Option.get _ h⟩, fun h => h.elim (Proofs.searchWith_complete leaf supply i)⟩

/-- Witness search depends on field shapes, independently of head arities. -/
theorem pool_iff :
    (∀ i, (G.pool H.names.length i).isSome) ↔ ∀ i, Nonempty (G.Seed (.member i)) :=
  ⟨fun h i => ⟨(G.pool H.names.length i).get (h i)⟩, Proofs.complete⟩

/-- At most one round per member suffices, even for mutual dependencies. -/
theorem check_iff (ν : Sizes H.lengths) (δ : TyEnv H.params) :
    G.check?.isSome ↔ (∀ i j, H.head i = H.head j → i = j) ∧
      (∀ i, H.head i ∉ H.old) ∧ ∀ i, Nonempty (G.Tree (H.values I ν δ) (.member i)) := by
  rw [Proofs.check_seed]
  simp only [seed_iff I ν δ]

namespace Realizes
variable {I} (h : G.Realizes I) (ν : Sizes H.lengths) (δ : TyEnv H.params)
  (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (G.args ν i c)) (x : Val δ (H.self ν i))

@[simp] theorem out_make : h.out ν δ i (h.make ν δ i c xs) = ⟨c, xs⟩ :=
  (h.out ν δ i).apply_symm_apply _

@[simp] theorem test_make (d : G.Tag i) :
    h.test ν δ i d (h.make ν δ i c xs) = decide (c = d) := by
  simp [test]

@[simp] theorem select_make : h.select ν δ i c (h.make ν δ i c xs) = xs := by
  unfold select
  rw [out_make]
  simp

theorem make_select (hit : h.test ν δ i c x = true) :
    h.make ν δ i c (h.select ν δ i c x) = x := by
  have e : (h.out ν δ i x).1 = c := of_decide_eq_true hit
  subst c
  simp [select, make]

theorem make_iff : x = h.make ν δ i c xs ↔
    h.test ν δ i c x = true ∧ h.select ν δ i c x = xs :=
  ⟨fun e => by simp [e], fun ⟨ht, hs⟩ => hs ▸ (h.make_select ν δ i c x ht).symm⟩

theorem exhaustive : ∃ c xs, x = h.make ν δ i c xs :=
  ⟨(h.out ν δ i x).1, (h.out ν δ i x).2, ((h.out ν δ i).symm_apply_apply x).symm⟩

theorem make_injective : Function.Injective (h.make ν δ i c) :=
  Function.LeftInverse.injective (h.select_make ν δ i c)

theorem make_disjoint (d : G.Tag i) (ne : c ≠ d) (ys : Curried.Args δ (G.args ν i d)) :
    h.make ν δ i c xs ≠ h.make ν δ i d ys :=
  fun e => ne (congrArg Sigma.fst ((h.out ν δ i).symm.injective e))

theorem record_eta (single : ∀ d, d = c) : h.make ν δ i c (h.select ν δ i c x) = x :=
  h.make_select ν δ i c x (decide_eq_true (single _))

variable (j : G.Slot i c) (v : Val δ (G.args ν i c j))

@[simp] theorem get_update : h.select ν δ i c (h.update ν δ i c j x v) j = v := by
  simp [update]

theorem get_update_other (k : G.Slot i c) (ne : k ≠ j) :
    h.select ν δ i c (h.update ν δ i c j x v) k = h.select ν δ i c x k := by
  simp [update, ne]

theorem update_get (single : ∀ d, d = c) : h.update ν δ i c j x (h.select ν δ i c x j) = x := by
  simp [update, h.record_eta ν δ i c x single]

end Realizes
end Group
end Silmaril.Logic.Lem.Datatype
