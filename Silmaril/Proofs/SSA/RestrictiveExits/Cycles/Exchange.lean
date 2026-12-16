module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Pairs

/-! Independent heap actions replay on the same footprints after exchange. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {v w u k' : Heap 𝔸} {o : SEOp} {a : (model 𝔸).ty (sig.esrc o)}
  {e : (model 𝔸).ty ((specs 𝔸).sp o).G} {B : Finset 𝔸} {x : (model 𝔸).ty (sig.etrg o)}

omit [Infinite 𝔸] in
private theorem incl (j : Join v w u) : v.dom ⊆ u.dom := by
  rw [Heap.join_dom j]; exact Finset.subset_union_left

theorem replay (m : v ∈ ((specs 𝔸).sp o).pre a e) (j : Join v w u)
    (n : Disjoint B u.dom) (p : act o a B u x k') :
    ∃ v', Join v' w k' ∧ v'.dom ⊆ v.dom ∪ B ∧
      ∀ f y z, Join v f y → Join v' f z → act o a B y x z := by
  cases o with
  | read =>
    obtain ⟨rfl, r, rfl⟩ := p
    obtain rfl : v = Heap.single a e := m
    have t := Option.some.inj ((Heap.join_val j (single_val_self a e)).symm.trans r)
    subst x
    exact ⟨_, j, Finset.subset_union_left, fun _ _ _ i k => ⟨rfl, Heap.join_val i (single_val_self ..), join_func k i⟩⟩
  | ch =>
    obtain ⟨rfl, rfl, rfl⟩ := p
    exact ⟨_, j, Finset.subset_union_left, fun _ _ _ i k => ⟨rfl, rfl, join_func k i⟩⟩
  | write =>
    obtain ⟨rfl, _, rfl⟩ := p
    obtain ⟨d, rfl⟩ := m
    have r := mem_dom_single a.1 d
    refine ⟨_, Heap.join_set j (Heap.not_mem_right j r) a.2, by simp, ?_⟩
    exact fun _ _ _ i k => ⟨rfl, incl i r, join_func k (Heap.join_set i (Heap.not_mem_right i r) a.2)⟩
  | free =>
    obtain ⟨rfl, _, rfl⟩ := p
    obtain ⟨d, rfl⟩ := m
    have r := mem_dom_single a d
    exact ⟨_, Heap.join_erase j r, by simp, fun _ _ _ i k => ⟨rfl, incl i r, join_func k (Heap.join_erase i r)⟩⟩
  | alloc =>
    obtain ⟨rfl, rfl⟩ := p
    have r : x ∉ w.dom := fun t => Finset.disjoint_left.mp n (Finset.mem_singleton_self x)
      (incl (join_comm j) t)
    refine ⟨_, Heap.join_set j r a, by simp, fun f _ _ i k => ⟨rfl, ?_⟩⟩
    exact join_func k (Heap.join_set i (Heap.not_mem_right k (by simp)) a)

theorem exchange {s : State 𝔸} {q : SEOp} {b : (I).ty (sig.esrc q)}
    {d : (I).ty ((specs 𝔸).sp q).G} {t g : Heap 𝔸}
    (h : s.1.Knows s.2) (p : v ∈ ((specs 𝔸).sp o).pre a e) (r : w ∈ ((specs 𝔸).sp q).pre b d)
    (j : Join v w t) (l : Join t g s.2) : CanSwap s (act o a) (act q b) := by
  intro B C x y H G dis n f k
  have no : Disjoint (B ∪ C) s.2.dom := Finset.disjoint_left.mpr (fun _ i m => n _ i (known_dom h m))
  obtain ⟨wg, jw, jv⟩ := join_assoc j l
  obtain ⟨v', a', b', c'⟩ := replay p jv (no.mono_left Finset.subset_union_left) f
  obtain ⟨vg, iv, iw⟩ := join_assoc jw (join_comm a')
  have freshC : Disjoint C H.dom := by
    rw [Heap.join_dom a', Heap.join_dom jv] at *
    simp only [Finset.disjoint_left, Finset.subset_iff, Finset.mem_union] at *
    grind
  obtain ⟨w', i', k', l'⟩ := replay r iw freshC k
  obtain ⟨wg', rw', rv'⟩ := join_assoc' i' iv
  have room : Disjoint v.dom wg'.dom := by
    have sep := (Heap.join_iff.mp jv).1
    rw [Heap.join_dom rw', Heap.join_dom jw, Heap.join_dom jv] at *
    simp only [Finset.disjoint_left, Finset.subset_iff, Finset.mem_union] at *
    grind
  have m := Heap.join_iff.mpr ⟨room, rfl⟩
  obtain ⟨gv, ji, jj⟩ := join_assoc jw (join_comm jv)
  obtain ⟨gv', ki, kj⟩ := join_assoc rw' (join_comm m)
  have eq := join_func ki ji
  subst gv'
  exact ⟨_, l' _ _ _ jj kj, c' _ _ _ m (join_comm rv')⟩

end SSA.HeapTest
