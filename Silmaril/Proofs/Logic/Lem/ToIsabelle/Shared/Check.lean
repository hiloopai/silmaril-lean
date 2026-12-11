module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Check

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared.Proofs
open Core
open Elaboration (Build World Extension)

private theorem mark_old {u v : World} (e : Extension u v) (old : ∀ s, u.frag.Const s → Bool)
    (s) (c : u.frag.Const s) : mark e old s (e.hom s c) = old s c := by
  induction e with
  | id | add | install | note | replace => rfl
  | comp a b ih jh => exact (jh _ _).trans (ih _ _)

variable {t reg w fs} {b : Build t reg w fs} (g : Ground b)

private theorem ground_row {P : ∀ n, Row b.world.frag n → Prop}
    (ok : ∀ e ∈ entries b, P e.1 e.2) (i : Site b) : P 0 (row g i) := by
  rcases i with ⟨⟨n, x⟩, h⟩
  cases (show n = 0 from g _ h)
  exact ok _ h

theorem free_of_definitionsOnly {C : Development.Contract w.frag} (M : Candidate b C)
    (ok : definitionsOnly b) : FreeOn C g M.val := by
  have hit : ∀ i, ((row g i).refs.all (defined b)) = true :=
    ground_row g (P := fun _ x => x.refs.all (defined b) = true) (List.all_eq_true.mp ok)
  intro K h
  have e : K = (M.val.reduct b.files.extension.hom).terms := by
    funext s c δ
    apply h
    intro r hr eq
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
    have fresh := List.all_eq_true.mp (hit i) r hi
    have old := mark_old b.files.extension (fun _ _ => false) s c
    have same := congrArg (fun k : Address b.world.frag =>
      mark b.files.extension (fun _ _ => false) k.1 k.2.1) eq
    exact Bool.false_ne_true (old.symm.trans (same.trans fresh))
  rw [e]
  exact M.property

variable (ok : simple b)

include ok in
theorem ground : Ground b := by
  intro e he
  have h := List.all_eq_true.mp ok e he
  exact eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

include ok in
private theorem check_row (i : Site b) :
    (∀ r ∈ (row g i).refs, r.scheme.arity = 0) ∧
    (∀ a ∈ (row g i).locals ++ (row g i).refs.map Ref.type, Lem.ToHOL.atoms a = []) := by
  rcases i with ⟨⟨n, x⟩, h⟩
  cases (show n = 0 from g _ h)
  have he := List.all_eq_true.mp ok _ h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at he
  exact ⟨he.1.2, he.2⟩

include ok in
theorem separated (D : TypeModel) : Separated D (occurrences g) := by
  apply Shared.monomorphic
  intro r hr
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
  exact (check_row g ok i).1 r hi

include ok in
theorem types [DecidableEq (Ref b.world.frag 0)] : (layout g).types = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨u, hu, hit⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp ha)
  have empty : Lem.ToHOL.atoms u = [] := by
    rcases List.mem_append.mp hu with hl | hs
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
      exact (check_row g ok i).2 u (List.mem_append_left _ hi)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
      exact (check_row g ok i).2 _ (List.mem_append_right _ (List.mem_map_of_mem hi))
  exact List.not_mem_nil (empty ▸ hit)

end Silmaril.Logic.Lem.ToIsabelle.Shared.Proofs
