module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Cancel

/-! Exact equations for the standard single-cell prefixes. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {s : State 𝔸} {X : Type} (a : 𝔸) (v y : Val 𝔸)

abbrev wr (a : 𝔸) (v : Val 𝔸) : Step 𝔸 Unit := act .write (a, v)
abbrev fr (a : 𝔸) : Step 𝔸 Unit := act .free a
abbrev al (v : Val 𝔸) : Step 𝔸 𝔸 := act .alloc v

theorem free_eq : fr a = giveOut (ptAnyF a) := by
  ext B w x h
  constructor
  · rintro ⟨rfl, j, rfl⟩
    obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.mp ((w.hdom a).mp j)
    exact ⟨rfl, _, ⟨t, rfl⟩, join_comm (join_erase_single e)⟩
  · rintro ⟨rfl, _, ⟨_, rfl⟩, j⟩
    have k := of_join_single (join_comm j)
    exact ⟨rfl, Heap.mem_dom_of_eq_some k.1, k.2.2.2⟩

theorem read_eq : act (𝔸 := 𝔸) .read a = see (ptValF a) := by
  ext B w x h
  constructor
  · rintro ⟨rfl, j, rfl⟩
    exact ⟨rfl, rfl, _, rfl, _, rfl, join_comm (join_erase_single j)⟩
  · rintro ⟨rfl, rfl, _, _, _, rfl, j⟩
    exact ⟨rfl, (of_join_single (join_comm j)).1, rfl⟩

theorem writes : chain (wr a v) (fun _ => wr a y) = wr a y := by
  ext
  simp [chain, wr, act, set_set, and_assoc]

theorem eraseWrite : chain (wr a v) (fun _ => fr a) = fr a := by
  ext
  simp [chain, wr, fr, act, erase_set_eq, and_assoc]

theorem setAlloc : two (al v) (fun a => wr a y) (fun a _ => a) = al y := by
  ext
  simp [two, chain, tagged, wr, al, act, set_set]

theorem eraseAlloc (k : Cmd 𝔸 X) (h : s.1.Knows s.2) :
    seq (run false (al v)) (fun t => seq (run false (fr t)) (fun _ => k)) s = wait k s := by
  rw [← seq_assoc, chain_run]
  apply replace
  intro E i _ g
  constructor
  · rintro ⟨_, u, _, _, x, _, _, rfl, ⟨rfl, rfl⟩, rfl, _, rfl⟩
    have t := (u (Finset.mem_union_left _ (Finset.mem_singleton_self x))).2
    exact ⟨_, World.empty, rfl, rfl, Heap.erase_set (fun p => t (known_dom h p)) v⟩
  · rintro ⟨_, _, _, _, rfl⟩
    obtain ⟨x, t⟩ := i.2.nonempty
    refine ⟨{x}, by simpa [World.Binds], {x}, ∅, x, _, by simp, by simp, ⟨rfl, rfl⟩, rfl, by simp, ?_⟩
    exact (Heap.erase_set (fun p => t.2 (known_dom h p)) v).symm

theorem makeAlloc (k : 𝔸 → Cmd 𝔸 X) (h : s.1.Knows s.2) :
    seq (run false fresh) (fun x => seq (run false (takeIn (ptF x v))) (fun _ => k x)) s =
      seq (run false (al v)) k s := by
  rw [combine fresh (fun x => takeIn (ptF x v)) (fun x _ => x) k]
  apply replace
  intro E i x g
  constructor
  · rintro ⟨_, n, _, _, _, _, _, rfl, ⟨rfl, rfl⟩, _, ⟨_, rfl, j, _⟩, rfl⟩
    exact ⟨_, fun _ p => n (Finset.mem_union_left _ p), rfl, (of_join_single (join_comm j)).2.2.1⟩
  · rintro ⟨_, n, rfl, rfl⟩
    have f := (n (Finset.mem_singleton_self x)).2
    obtain ⟨D, b, c, d, _⟩ := i.split n World.empty (by simp)
    obtain ⟨B, _, _, m, _, rfl, j, e⟩ := supply (P := ptF x v) c (h.up b)
      ⟨(), _, rfl, _, Heap.join_single (fun p => f (known_dom h p)) v⟩
    refine ⟨_, ?_, {x}, B, x, _, ?_, rfl, ⟨rfl, rfl⟩, (), ⟨_, rfl, ?_, e⟩, rfl⟩
    · intro z p
      rcases Finset.mem_union.mp p with p|p
      · exact n p
      · exact ⟨(m p).1, fun q => (m p).2 (b.1 q)⟩
    · exact Finset.disjoint_left.mpr (fun _ p q => (m q).2 (d p).1)
    · exact join_comm (Heap.join_single (fun p => f (known_dom h p)) v)

theorem freeHavoc (k : Cmd 𝔸 X) (h : s.1.Knows s.2) (e : wait k = k) :
    havoc (ptAnyF a) (seq (run false (fr a)) (fun _ => k)) s = seq (run false (fr a)) (fun _ => k) s := by
  rw [free_eq, havoc]
  apply Ans.congrBind
  rintro _ ⟨_, E, w⟩ ⟨_, i, _, _, _, v, m, n⟩
  have t := matched (s := (E, w)) (P := ptAnyF a) (R := fun _ => ptAnyF a) k
    (((known_join n).mp h).2.up i) ⟨(), v, m, _, join_comm n⟩ (fun _ => Set.Subset.rfl) (fun _ => ptAnyF_determinate a)
  rwa [e] at t

end SSA.HeapTest
