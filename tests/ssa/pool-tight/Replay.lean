module

import Silmaril.SSA.PoolTight.Thms
import Silmaril.SSA.Krishnaswami.Std.Model.Thms
import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Independent example for Neel Krishnaswami’s tight-observer proposal.
See `Silmaril/SSA/PoolTight/README.md` and `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Pool.Tight.Example
open Nom SepAlg
open scoped Pointwise ProdAlg
noncomputable section

private abbrev Resource := Part Nat (Heap Nat) (Std.Fml Nat)
local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

/-- The observer remembers the atom it just made. Every move must also
learn a second atom, different from both the new atom and the root. -/
abbrev reader : Env Nat (Heap Nat) (Std.Fml Nat) Unit where
  Q := Nat
  part _ := emp
  move _ B N l b a := B = {a} ∧ l = .quiet ∧ b = true ∧
    ∃ k : Nat, k ≠ 0 ∧ k ≠ a ∧ N = {a, k}

instance : MulAction (FinPerm Nat) reader.Q := inferInstanceAs (MulAction (FinPerm Nat) Nat)

theorem named : reader.Named {0} where
  part π _ _ := (NomSepAlg.smul_emp π).symm
  move := by
    rintro π fix q B N l b a ⟨rfl, rfl, rfl, k, root, other, rfl⟩
    have hz := fix 0 (by simp)
    refine ⟨Finset.map_singleton .., rfl, rfl, π k, ?_, ?_, ?_⟩
    · rw [← hz]
      exact π.toEmbedding.injective.ne root
    · exact π.toEmbedding.injective.ne other
    · simp only [Finset.map_insert, Finset.map_singleton]
      rfl
  known := by
    rintro _ _ _ _ _ a ⟨rfl, _, _, k, _, _, rfl⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  made := by
    rintro s _ _ _ _ _ a _ _ ⟨rfl, rfl, _⟩
    exact ⟨fun π h => h a (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_singleton_self _))), fun _ _ => rfl⟩
  fresh := by
    rintro _ _ _ _ _ _ ⟨_, rfl, _⟩
    exact Finset.empty_subset _

def pool : Cfg Nat (Std.asig Nat) (Heap Nat) (Std.Fml Nat) Unit :=
  Cfg.one Tbl.nil 0 (Tree.ret ()) emp none

private theorem fits : FitsAt Std.Fml.sem pool emp emp :=
  fitsAt_one (join_emp emp)

theorem initial : Known reader {0} pool (0 : Nat) := by
  have start : Start reader {0} Tbl.nil 0 emp none (0 : Nat) :=
    ⟨named, by simp, Tbl.supports_nil, by simp [NomSepAlg.supp_emp], by simp,
      fun _ h => h 0 (by simp)⟩
  exact start.known (fun π _ => Tree.smul_ret π ())

/-- Projection keeps both endpoints of the run apart from the final reservation. -/
theorem projectRun {d σ q}
    (run : (sys (Std.mach Nat) Std.Fml.sem reader).Reach ({0}, pool, (0 : Nat)) (d, σ, q)) :
    ∃ d' ⊆ d, (sys (Std.mach Nat) Std.Fml.sem reader.tightened).Reach
      ({0}, pool, (0 : Nat)) (d', σ, q) := by
  obtain ⟨⟨d', p⟩, path, sub, eq⟩ :=
    (project named.known).reach (v := ({0}, pool, (0 : Nat))) ⟨subset_rfl, rfl⟩ run
  dsimp only at eq
  subst p
  exact ⟨d', sub, path⟩

def atIndex (i : Nat) : State (Std.asig Nat) reader := (Finset.range (i + 1), pool, i)

theorem tightEdge (i : Nat) :
    (sys (Std.mach Nat) Std.Fml.sem reader.tightened).move (atIndex i) true (atIndex (i + 1)) := by
  have step : reader.tightened.move i {i + 1} {i + 1} .quiet true (i + 1) :=
    ⟨rfl, _, rfl, rfl, rfl, i + 2, by omega, by omega, rfl⟩
  have grow : Finset.range (i + 1 + 1) = Finset.range (i + 1) ∪ {i + 1} ∪ supp (emp : Heap Nat) := by
    rw [NomSepAlg.supp_emp, Finset.union_empty, Finset.union_singleton, Finset.range_add_one]
  unfold atIndex
  rw [grow]
  refine EMove.mk (q := i) (q' := i + 1) (part := reader.tightened.part) (B := {i + 1})
    (mv := fun q B N l q' => reader.tightened.move q B N l true q') fits step (.quiet rfl) ⟨_, fits⟩ ?_
  change Disjoint {i + 1} (Finset.range (i + 1) ∪ supp (emp : Heap Nat))
  simp [NomSepAlg.supp_emp]

theorem infinitelyMarked : Infs (Std.mach Nat) Std.Fml.sem reader {0} pool (0 : Nat) := by
  apply (infs_iff Std.equivariant (fun π φ p => Std.Body.sem_smul π φ.body p) Heap.w1 initial).mp
  refine ⟨fun u => ∃ i, u = atIndex i, ⟨0, ?_⟩, ?_⟩
  · simp only [atIndex, Nat.zero_add, Finset.range_one]
    rfl
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, _, .refl _, tightEdge i, i + 1, rfl⟩

private theorem reserves {u v : State (Std.asig Nat) reader}
    (edge : (sys (Std.mach Nat) Std.Fml.sem reader).move u true v) :
    u.1 ⊆ v.1 ∧ (v.2.2 : Nat) ∉ u.1 ∧ ∃ k ∈ v.1, k ≠ 0 ∧ k ≠ v.2.2 := by
  obtain ⟨_, ⟨rfl, _, _, k, root, other, rfl⟩, _, _, fresh⟩ := edge
  refine ⟨Finset.subset_union_left.trans Finset.subset_union_left,
    fun h => Finset.disjoint_left.mp fresh (Finset.mem_singleton_self _) (Finset.mem_union_left _ h),
    k, Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), root, other⟩

/-- No choice of known sets replays the tight succession of observer states. -/
theorem noLiteralReplay :
    ¬ ∃ D : Nat → Finset Nat, ∀ i, (sys (Std.mach Nat) Std.Fml.sem reader).move
      (D i, pool, i) true (D (i + 1), pool, i + 1) := by
  rintro ⟨D, h⟩
  have mono : Monotone D := monotone_nat_of_le_succ fun i => (reserves (h i)).1
  obtain ⟨k, mem, root, other⟩ := (reserves (h 0)).2.2
  change k ≠ 1 at other
  have hk : k ∈ D (k - 1) := mono (show 1 ≤ k - 1 by omega) mem
  have off : k - 1 + 1 ∉ D (k - 1) := (reserves (h (k - 1))).2.1
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at off
  exact off hk

end
end SSA.Pool.Tight.Example
