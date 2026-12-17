module

public import Silmaril.SSA.RoundDisclosure.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms

namespace SSA.Pool.RoundDisclosure.Proofs
open _root_.SSA Nom Pool RoundNames RoundNames.Receipt PoolTraces.History
open scoped Pointwise ProdAlg

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {sc D : Finset A} {Q : Set (Y × Resource A)} {J : Set (X × Resource A)} {K : Set (Z × Resource A)}
  {c : X → Code A (Y ⊕ X)} {b : Z → Code A (Y ⊕ Z)} {τ : X → Z}
  {x : X} {t w : A} {p : Resource A} {o : Option (Std.Fml A)} {T : Tbl A (Heap A) (Std.Fml A)}

public theorem apart (h : Square sc Q J K c b τ)
    (off : w ∉ insert t (sc ∪ supp (τ x) ∪ supp p)) (tok : ∀ R, o = some R → w ∉ supp R) :
    Apart w (Cfg.one T t (b (τ x)) p o) := by
  let s := insert t (sc ∪ supp (τ x) ∪ supp p)
  have tree : Supports (↑s : Set A) (b (τ x)) := by
    intro π fix
    rw [h.body' π (fun a ha => fix a (by simp [s, ha])),
      supp_supports (τ x) π (fun a ha => fix a (by simp [s, ha]))]
  have part : supp p ⊆ s := fun a ha => by simp [s, ha]
  cases o with
  | none => exact apart_one off (by simp) tree part (by simp)
  | some R =>
    have avoid : w ∉ s ∪ supp R := fun hw => (Finset.mem_union.mp hw).elim off (tok R rfl)
    exact apart_one avoid (by simp [s]) (tree.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (part.trans Finset.subset_union_left) (fun _ eq => Option.some.inj eq ▸ Finset.subset_union_right)

public theorem observations {E : Env A (Heap A) (Std.Fml A) (Y ⊕ Z)} [MulAction (FinPerm A) E.Q]
    {q : E.Q} {es : List (Event E)} {cut : PoolScripts.Whole (sig A) E}
    (h : Square sc Q J K c b τ) (sub : sc ⊆ D)
    (state : Supports (↑D : Set A) (Tree.ret x : Code A X)) (part : (x, p) ∈ Machine.namesPost J D)
    (secret : w ∈ supp x) (off : w ∉ insert t (sc ∪ supp (τ x) ∪ supp p))
    (tok : ∀ R, o = some R → w ∉ supp R)
    (start : Start E D T t p o q) (fit : Fits Std.Fml.sem (Cfg.one T t (mapped c τ x) p o) (E.part q))
    (path : Along (machine A) Std.Fml.sem E es (D, Cfg.one T t (mapped c τ x) p o, q) cut) :
    PriorSource w T es ∧ (Access Std.Fml.sem w cut.2.1.toTbl (E.part cut.2.2) → Supplied w T es) := by
  have mem : w ∈ D := supports_iff_supp.mp (Tree.supports_ret_iff.mp state) secret
  have ord := (h.round D x p sub state part).2.2.1
  have stop : StopOk Std.Fml.sem (fun _ => ∅) o := by cases o <;> simp [StopOk]
  have missing := apart (T := T) h off tok
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model A) Std.localActD16 Heap.w1
  have hi := Designated.Ref.Model.mt_noInvent (I := Designated.SC.Std.model A) Std.noInventD16 Heap.w1
  exact ⟨leR_source Heap.w1 pers hi ord (Finset.Subset.refl _) start stop
      fit missing mem path,
    leR_access Heap.w1 pers hi ord (Finset.Subset.refl _) start stop
      fit missing mem path⟩

end SSA.Pool.RoundDisclosure.Proofs
