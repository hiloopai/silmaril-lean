module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Contracts
public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Rules

/-! # Concrete inputs with three distinct addresses in a test world -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg HavocIndependence
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

structure Scene (𝔸 : Type) where
  world : World 𝔸
  i : 𝔸
  j : 𝔸
  k : 𝔸
  hi : i ∈ world.names
  hj : j ∈ world.names
  hk : k ∈ world.names
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Scene

omit [DecidableEq 𝔸] in
theorem exists_scene : Nonempty (Scene 𝔸) := by
  obtain ⟨D⟩ := World.initial (𝔸 := 𝔸)
  obtain ⟨i, p⟩ := D.within.nonempty
  obtain ⟨j, q, u⟩ := (D.within.sdiff (Set.finite_singleton i)).nonempty
  obtain ⟨k, r, v⟩ := (D.within.sdiff (Set.Finite.insert i (Set.finite_singleton j))).nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at u v
  exact ⟨D, i, j, k, p, q, r, Ne.symm u, Ne.symm v.1, Ne.symm v.2⟩

variable (b : Scene 𝔸)

def env : (model 𝔸).env Γ := ((((), b.k), b.j), b.i)

def foot : Size → Heap 𝔸
  | .one => Heap.single b.i (.num 0)
  | .two => (Heap.single b.i (.num 0)).set b.j (.num 0)

def body (n : Size) : Instruction → Heap 𝔸
  | .choice => b.foot n
  | .write | .free => (b.foot n).set b.k (.num 0)

def start (n : Size) (a : Instruction) : State 𝔸 :=
  (b.world, ⟨b.body n a, { key := b.k }⟩)

def family (n : Size) : Fam 𝔸 Unit (Heap 𝔸) :=
  ((part n).wk (A := .unit)).fam b.env

theorem single : b.family .one = ptAnyF b.i := by
  unfold family part
  rw [fam_ptAny_wk, x, Std.val_var_z]
  rfl

theorem saturated : Saturated (b.family .two) b.i b.j := by
  intro u v
  refine ⟨(), Heap.single b.i u, Heap.single b.j v, ⟨u, ?_⟩, ⟨v, ?_⟩,
    Heap.join_single (by simp [b.ij.symm]) _⟩ <;> simp [x, z, env, Model.val, Model.var]

theorem barrier : Barrier (b.family .two) :=
  ⟨Arguments.precise .two b.env, b.i, b.j, b.ij, b.saturated⟩

theorem flex : Flexible (b.family .one) := by
  rw [single]
  refine ⟨(), fun p => ?_⟩
  have q := p (show Heap.single b.i (.num 0) ∈ (ptAnyF b.i).sat () from ⟨_, rfl⟩)
    (show Heap.single b.i (.num 1) ∈ (ptAnyF b.i).sat () from ⟨_, rfl⟩)
  have := congrArg (fun h => h.val b.i) q
  simp [Heap.single_val] at this

theorem positions (n : Size) {h : Heap 𝔸} (p : h ∈ (b.family n).sat ()) :
    b.i ∈ h.dom ∧ b.k ∉ h.dom := by
  cases n
  · rw [single] at p
    obtain ⟨v, rfl⟩ := p
    simp [b.ik.symm]
  · rw [b.saturated.keys b.ij b.barrier.1 p]
    simp [b.ik.symm, b.jk.symm]

theorem member (n : Size) : b.foot n ∈ (b.family n).sat () := by
  cases n
  · rw [single]; exact ⟨_, rfl⟩
  · exact (b.saturated (.num 0) (.num 0)).choose_spec

theorem freshKey (n : Size) : b.k ∉ (b.foot n).dom := (b.positions n (b.member n)).2

theorem inhabited (n : Size) (a : Instruction) :
    stPart (thr 𝔸) (b.body n a) ∈ (entry n a).sat b.env := by
  refine ⟨?_, rfl, rfl⟩
  cases a
  · exact ⟨_, _, b.member n, rfl, join_emp _⟩
  all_goals refine ⟨_, _, b.member n, ?_, Heap.join_single (b.freshKey n) _⟩
  all_goals simp [initial, mem_pt, y, env, val_numT, Model.val, Model.var]

def box : Box 𝔸 := ⟨emp, .none, emp⟩

theorem knowsFoot (n : Size) : b.world.Knows (b.foot n) := by
  have k : b.world.Knows (Heap.single b.i (.num 0)) := by
    simp [World.Knows, Heap.supp_single, Val.supp_num, b.hi]
  cases n
  · exact k
  · exact known_set k b.hj (by simp [World.Knows, Val.supp_num])

theorem here (n : Size) (a : Instruction) : Here b.env box ((entry n a).sat b.env) (b.start n a) := by
  have u : b.world.Knows (b.body n a) := by
    cases a
    · exact b.knowsFoot n
    all_goals exact known_set (b.knowsFoot n) b.hk (by simp [World.Knows, Val.supp_num])
  refine ⟨?_, ?_, _, b.inhabited n a, join_emp _⟩
  · exact (knows_pair ..).mpr ⟨(knows_pair ..).mpr ⟨(knows_pair ..).mpr
      ⟨knows_unit (), (knows_name _).mpr b.hk⟩, (knows_name _).mpr b.hj⟩, (knows_name _).mpr b.hi⟩
  · change b.world.Knows (stPart (thr 𝔸) (b.body n a))
    simpa [World.Knows, stPart, supp_prod, supp_emp] using u

end Scene
end SSA.HeapTest.Refill
