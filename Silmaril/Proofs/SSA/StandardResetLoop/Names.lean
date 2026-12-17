module

public import Silmaril.Proofs.SSA.StandardResetLoop.Scan
public import Silmaril.SSA.StandardResetLoop.Invariant.Defs

/-! Equivariance of the test. Mark transport follows StandardReset. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

theorem equivariant : I.mach.Equivariant := Std.equivariant
theorem noInvent : I.mach.NoInvent := Std.noInvent
theorem w1 : NomSepAlg.W1 ℕ W := Heap.w1

theorem nominal_sound {j : Judg I E} (h : Der sg E j) : j.Valid :=
  Der.sound equivariant noInvent w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) h

theorem spread_mono {P Q : Set W} (s : Spread P) (h : P ⊆ Q) : Spread Q := by
  refine ⟨fun p => s.1 (fun _ x _ y => p (h x) (h y)),?_⟩
  intro n
  obtain ⟨w,m,a,b⟩ := s.2 n
  exact ⟨w,h m,a,b⟩

theorem spread_perm {P} (h : Spread P) (π : FinPerm ℕ) : Spread (π • P) := by
  constructor
  · intro s
    exact h.1 (fun _ a _ b => smul_left_cancel π
      (s (Set.smul_mem_smul_set a) (Set.smul_mem_smul_set b)))
  · intro n
    obtain ⟨w,hw,hn,hs⟩ := h.2 (π⁻¹ n)
    refine ⟨π • w, Set.smul_mem_smul_set hw,?_,fun e => hs (mem_supp_smul.mp e)⟩
    exact fun e => hn (smul_left_cancel π (e.trans (NomSepAlg.smul_emp π).symm))

theorem mark_perm {a : A} (h : Mark a) (π : FinPerm ℕ) : Mark (π • a) := by
  obtain ⟨F,rfl,h⟩ := h
  exact ⟨π • F,rfl,spread_perm h π⟩

theorem next_perm (π : FinPerm ℕ) (a : A) (i) : next (π • a) i = next a i := by
  have e : Mark (π • a) ↔ Mark a :=
    ⟨fun h => inv_smul_smul π a ▸ mark_perm h π⁻¹,fun h => mark_perm h π⟩
  unfold next
  rw [propext e]

theorem hE : I.M.Equivariant := Machine.withGhost_equivariant equivariant
theorem hI : I.M.NoInvent := Machine.withGhost_noInvent noInvent w1

theorem banned_perm {a} (h : Banned a) (π : FinPerm ℕ) : Banned (π • a) := by
  obtain ⟨m,F,rfl,w,p,x,e⟩ := h
  refine ⟨mark_perm m π,π • F,rfl,π • w,Set.smul_mem_smul_set p,π x,?_⟩
  rw [Heap.smul_val,FinPerm.inv_apply_self,e]
  rfl

variable {X : Type} [Nominal ℕ X] {z i : Bool} {c : I.T X} {w : W}

theorem scan_perm {P Q} (π : FinPerm ℕ) (h : Scan z P i c w)
    (f : ∀ j d v, P j d v → Q j (π • d) (π • v)) : Scan z Q i (π • c) (π • w) := by
  induction h with
  | now h => exact .now (f _ _ _ h)
  | @node i a k w R ok s _ ih =>
    rw [Tree.smul_node]
    refine scan_one ?_ ?_
    · cases z
      · exact id
      · exact fun h => ok (inv_smul_smul π a ▸ banned_perm h π⁻¹)
    intro D
    obtain ⟨B,y,u,O,e,h,b,d,r⟩ := s (D.map π⁻¹.toEmbedding)
    refine ⟨B.map π.toEmbedding,π • y,π • u,(π • ·) '' O,(hE π a w).trans (congrArg _ e),
      ⟨_,h,rfl⟩,?_,?_,?_⟩
    · change B.map π.toEmbedding ⊆ supp (π • (y,u))
      intro n m
      exact mem_supp_smul.mpr (b (FinPerm.mem_map.mp m))
    · exact Finset.disjoint_left.mpr fun n a b =>
        Finset.disjoint_left.mp d (FinPerm.mem_map.mp a) (FinPerm.mem_map.mpr (by simpa using b))
    have eq : flag z (π • a) i = flag z a i := by cases z; rfl; exact next_perm π a i
    change Scan z Q (flag z (π • a) i) (π • k (π⁻¹ • π • y)) (π • u)
    rw [eq,inv_smul_smul]
    exact ih y u r

theorem live_perm (π : FinPerm ℕ) (h : Productive c w) : Productive (π • c) (π • w) := by
  obtain ⟨R,r,m⟩ := h
  refine ⟨fun d v => ∃ e u, R e u ∧ d = π • e ∧ v = π • u,⟨_,_,r,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨e,u,k,rfl,rfl⟩
  exact scan_perm π (m e u k) fun _ d v ⟨b,p⟩ => ⟨b,d,v,p,rfl,rfl⟩

theorem _root_.SSA.StandardResetLoop.Stable.mono {S D P} (p : Stable (X := X) S P) (h : S ⊆ D) : Stable D P :=
  fun π e => p π fun n m => e n (h m)

theorem may_perm {P D} (p : Stable D P) {π} (e : Fixes π D) (h : May z c w i P) :
    May z (π • c) (π • w) i P :=
  scan_perm π h fun j _ v ⟨x,t,h⟩ => ⟨_,t ▸ Tree.smul_ret π x,p π e j x v h⟩

theorem stable_may {Y : Type} [Nominal ℕ Y] {d : X → I.T Y} {D F : Finset ℕ} {P}
    (s : FunSupports (↑F : Set ℕ) d) (h : Stable D P) :
    Stable (F ∪ D) (fun i x v => May z (d x) v i P) := by
  intro π e i x v p
  rw [←s π (fun n m => e n (Finset.mem_union_left _ m))]
  exact may_perm h (fun n m => e n (Finset.mem_union_right _ m)) p

theorem stable_live {Y : Type} [Nominal ℕ Y] {d : X → I.T Y} {D : Finset ℕ}
    (s : FunSupports (↑D : Set ℕ) d) : Stable D (fun _ x v => Productive (d x) v) := by
  intro π e i x v p
  rw [←s π e]
  exact live_perm π p

end SSA.StandardResetLoop.Proofs
