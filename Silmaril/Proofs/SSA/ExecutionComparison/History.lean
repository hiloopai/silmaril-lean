module

public import Silmaril.SSA.ExecutionComparison.Names.Defs

public section

namespace SSA.ExecutionComparison.Names.Proofs

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

private theorem smulNu (π : FinPerm 𝔸) (B : Finset 𝔸) (o : Res 𝔸 (X × W)) :
    π • Res.nu B o = Res.nu (B.map π.toEmbedding) (π • o) := by
  induction o using Res.ind with
  | h C z => rw [Res.nu_mk, Res.smul_mk, Res.smul_mk, Res.nu_mk, Finset.map_union]

private theorem extend {c d : Tree S.R X} {w v : W} {B : Finset 𝔸}
    (hs : M.Step c w B d v) {o : Res 𝔸 (X × W)} (ho : M.ExitsTo d v o) :
    M.ExitsTo c w (Res.nu B o) := by
  obtain ⟨C,x,t,h,rfl⟩ := ho
  exact ⟨_,x,t,.step hs h,rfl⟩

/-- One consistent choice works for every possible exit of the suffix. -/
theorem fresh (he : M.Equivariant) (hi : M.NoInvent)
    {c d : Tree S.R X} {w v : W} {B : Finset 𝔸}
    (hs : M.Step c w B d v) (π : FinPerm 𝔸) (D : Finset 𝔸) :
    ∃ (ρ : FinPerm 𝔸) (C : Finset 𝔸), M.Step (π • c) (π • w) C (ρ • d) (ρ • v) ∧
      Disjoint C D ∧ ∀ o, M.ExitsTo d v o → Res.nu C (ρ • o) = π • Res.nu B o := by
  have h := hs.smul he π
  obtain ⟨F,hF,hB⟩ := h.avoids
  obtain ⟨τ,fixT,avoid⟩ := exists_fresh_perm _ (F ∪ supp (π • w)) D
    (Finset.disjoint_union_right.mpr ⟨hB,h.disjoint⟩)
  have fc := hF τ (fun a ha => fixT a (Finset.mem_union_left _ ha))
  have fw : τ • (π • w) = π • w :=
    smul_eq_of_fixes_supp fun a ha => fixT a (Finset.mem_union_right _ ha)
  refine ⟨τ * π, _, ?_, avoid, fun o ho => ?_⟩
  · simpa only [fc, fw, mul_smul] using h.smul he τ
  rw [mul_smul, ← smulNu, ← smulNu]
  obtain ⟨_,_,_,hx,ex⟩ := (extend hs ho).smul' he π
  rw [ex]
  exact smul_eq_of_fixes_supp fun a ha => fixT a (hx.supp_subset hi hF ha)

variable (r : Run 𝔸 S X W)

private noncomputable def cover (t : Tree S.R X × W × Finset 𝔸) : Finset 𝔸 :=
  open Classical in
  (if h : ∃ F : Finset 𝔸, Supports (↑F : Set 𝔸) t.1 then h.choose else ∅) ∪
    supp t.2.1 ∪ t.2.2

private theorem build (A : ℕ → Res 𝔸 (X × W) → Prop)
    (nextStep : ∀ i, r.step M i → ∀ (p : FinPerm 𝔸) (F : Finset 𝔸),
      ∃ (q : FinPerm 𝔸) (C : Finset 𝔸),
        M.Step (p • r.tree i) (p • r.state i) C (q • r.tree (i+1)) (q • r.state (i+1)) ∧
        Disjoint C F ∧ ∀ o, A i o → Res.nu C (q • o) = p • Res.nu (r.bound i) o)
    (D : List (Tree S.R X × W × Finset 𝔸) → Tree S.R X → W → Finset 𝔸) :
    ∃ (s : Run 𝔸 S X W) (π : ℕ → FinPerm 𝔸), π 0 = 1 ∧
      (∀ i, s.tree i = π i • r.tree i ∧ s.state i = π i • r.state i) ∧
      ∀ i, r.step M i → s.step M i ∧ Disjoint (s.bound i) (D (s.history i) (s.tree i) (s.state i)) ∧
        (∀ j, j < i → r.step M j → Avoids (s.bound i) (s.tree j) ∧
          Disjoint (s.bound i) (supp (s.state j) ∪ s.bound j)) ∧
        ∀ o, A i o →
          Res.nu (s.bound i) (π (i+1) • o) = π i • Res.nu (r.bound i) o := by
  classical
  let Record := Tree S.R X × W × Finset 𝔸
  let banned (i : ℕ) (p : FinPerm 𝔸) (l : List Record) :=
    D l (p • r.tree i) (p • r.state i) ∪ l.toFinset.biUnion cover
  have next (i : ℕ) (p : FinPerm 𝔸) (l : List Record) :
      ∃ (q : FinPerm 𝔸) (C : Finset 𝔸), r.step M i →
        M.Step (p • r.tree i) (p • r.state i) C (q • r.tree (i+1)) (q • r.state (i+1)) ∧
        Disjoint C (banned i p l) ∧ ∀ o, A i o →
          Res.nu C (q • o) = p • Res.nu (r.bound i) o := by
    by_cases h : r.step M i
    · obtain ⟨q,B,hq⟩ := nextStep i h p (banned i p l)
      exact ⟨q,B,fun _ => hq⟩
    · exact ⟨p,∅,fun e => (h e).elim⟩
  choose q C hq using next
  let track : ℕ → FinPerm 𝔸 × List Record := Nat.rec (1,[]) fun i a =>
    (q i a.1 a.2, (a.1 • r.tree i, a.1 • r.state i, C i a.1 a.2) :: a.2)
  let π i := (track i).1
  let s : Run 𝔸 S X W := ⟨fun i => π i • r.tree i, fun i => π i • r.state i,
    fun i => C i (π i) (track i).2⟩
  have hl i : s.history i = (track i).2 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Run.history, ih]
  have mem j i (h : j < i) : (s.tree j, s.state j, s.bound j) ∈ s.history i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [Run.history, List.mem_cons]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h | rfl
      · exact .inr (ih h)
      · exact .inl rfl
  refine ⟨s,π,rfl,fun _ => ⟨rfl,rfl⟩,fun i hi => ?_⟩
  obtain ⟨st,hd,ho⟩ := hq i (π i) (track i).2 hi
  rcases Finset.disjoint_union_right.mp hd with ⟨hd,hpast⟩
  refine ⟨st,by rw [hl]; exact hd,fun j hj step => ?_,ho⟩
  have prev : s.step M j := (hq j (π j) (track j).2 step).1
  obtain ⟨F,hF,_⟩ := prev.avoids
  have ex : ∃ F : Finset 𝔸, Supports (↑F : Set 𝔸) (s.tree j) := ⟨F,hF⟩
  have h : Disjoint (s.bound i) (cover (s.tree j, s.state j, s.bound j)) :=
    hpast.mono_right (Finset.subset_biUnion_of_mem cover (List.mem_toFinset.mpr (hl i ▸ mem j i hj)))
  simp only [cover, dite_eq_left ex, Finset.union_assoc, Finset.disjoint_union_right] at h
  exact ⟨⟨_,ex.choose_spec,h.1⟩,Finset.disjoint_union_right.mpr h.2⟩

theorem history (he : M.Equivariant) (hi : M.NoInvent)
    (D : List (Tree S.R X × W × Finset 𝔸) → Tree S.R X → W → Finset 𝔸) :
    ∃ (s : Run 𝔸 S X W) (π : ℕ → FinPerm 𝔸), π 0 = 1 ∧
      (∀ i, s.tree i = π i • r.tree i ∧ s.state i = π i • r.state i) ∧
      ∀ i, r.step M i → s.step M i ∧ Disjoint (s.bound i) (D (s.history i) (s.tree i) (s.state i)) ∧
        (∀ j, j < i → r.step M j → Avoids (s.bound i) (s.tree j) ∧
          Disjoint (s.bound i) (supp (s.state j) ∪ s.bound j)) ∧
        ∀ o, M.ExitsTo (r.tree (i+1)) (r.state (i+1)) o →
          Res.nu (s.bound i) (π (i+1) • o) = π i • Res.nu (r.bound i) o :=
  build r _ (fun _ h p F => fresh he hi h p F) D

/-- For one prescribed outcome, protect its free names during the swap.
This argument does not need a uniform support bound on all outcomes. -/
private theorem one (he : M.Equivariant) {c d : Tree S.R X} {w v : W} {B : Finset 𝔸}
    (hs : M.Step c w B d v) (π : FinPerm 𝔸) (D : Finset 𝔸) (o : Res 𝔸 (X × W)) :
    ∃ (ρ : FinPerm 𝔸) (C : Finset 𝔸), M.Step (π • c) (π • w) C (ρ • d) (ρ • v) ∧
      Disjoint C D ∧ Res.nu C (ρ • o) = π • Res.nu B o := by
  have h := hs.smul he π
  obtain ⟨F,hF,hB⟩ := h.avoids
  have ho : Disjoint (B.map π.toEmbedding) (supp (π • Res.nu B o)) := by
    rw [smulNu]
    generalize π • o = z
    induction z using Res.ind with
    | h C x =>
      rw [Res.nu_mk, Res.supp_mk]
      exact Finset.disjoint_left.mpr fun _ ha hb =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ ha)
  obtain ⟨τ,fixT,avoid⟩ := exists_fresh_perm _ ((F ∪ supp (π • w)) ∪ supp (π • Res.nu B o)) D
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hB,h.disjoint⟩,ho⟩)
  have fc := hF τ (fun a ha => fixT a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
  have fw : τ • (π • w) = π • w :=
    smul_eq_of_fixes_supp fun a ha => fixT a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  refine ⟨τ * π, _, ?_, avoid, ?_⟩
  · simpa only [fc, fw, mul_smul] using h.smul he τ
  rw [mul_smul, ← smulNu, ← smulNu]
  exact smul_eq_of_fixes_supp fun a ha => fixT a (Finset.mem_union_right _ ha)

theorem finiteHistory (he : M.Equivariant) (n : ℕ) (o : Res 𝔸 (X × W))
    (hs : ∀ i, i < n → r.step M i)
    (D : List (Tree S.R X × W × Finset 𝔸) → Tree S.R X → W → Finset 𝔸) :
    ∃ (s : Run 𝔸 S X W) (π : ℕ → FinPerm 𝔸), π 0 = 1 ∧
      (∀ i, s.tree i = π i • r.tree i ∧ s.state i = π i • r.state i) ∧
      (∀ i, r.step M i → s.step M i ∧ Disjoint (s.bound i) (D (s.history i) (s.tree i) (s.state i)) ∧
        (∀ j, j < i → r.step M j → Avoids (s.bound i) (s.tree j) ∧
          Disjoint (s.bound i) (supp (s.state j) ∪ s.bound j))) ∧
      s.close 0 n (π n • o) = r.close 0 n o := by
  let f i := r.close i (n-i) o
  obtain ⟨s,π,init,states,rename⟩ := build r (M := M) (fun i z => z = f (i+1)) (by
    intro i h p F
    obtain ⟨q,C,st,hd,e⟩ := one he h p F (f (i+1))
    exact ⟨q,C,st,hd,fun _ h => h ▸ e⟩) D
  refine ⟨s,π,init,states,fun i h => ⟨(rename i h).1,(rename i h).2.1,(rename i h).2.2.1⟩,?_⟩
  have eq (m i : ℕ) (e : i+m = n) : s.close i m (π n • o) = π i • r.close i m o := by
    induction m generalizing i with
    | zero => simpa only [Run.close, Nat.add_zero] using congrArg (fun j => π j • o) e.symm
    | succ m ih =>
      rw [Run.close, Run.close, ih (i+1) (by omega)]
      apply (rename i (hs i (by omega))).2.2.2
      unfold f
      congr 1
      omega
  simpa only [init, one_smul] using eq n 0 (Nat.zero_add n)

theorem close (s : Run 𝔸 S X W) (π : ℕ → FinPerm 𝔸)
    (hr : ∀ i, r.step M i → ∀ o, M.ExitsTo (r.tree (i+1)) (r.state (i+1)) o →
      Res.nu (s.bound i) (π (i+1) • o) = π i • Res.nu (r.bound i) o)
    (i n : ℕ) (hs : ∀ j, i ≤ j → j < i+n → r.step M j)
    {o : Res 𝔸 (X × W)} (ho : M.ExitsTo (r.tree (i+n)) (r.state (i+n)) o) :
    M.ExitsTo (r.tree i) (r.state i) (r.close i n o) ∧
      s.close i n (π (i+n) • o) = π i • r.close i n o := by
  induction n generalizing i with
  | zero => exact ⟨ho, rfl⟩
  | succ n ih =>
    have h := hs i (by omega) (by omega)
    have e : i + (n+1) = i+1+n := by omega
    rw [e] at ho ⊢
    obtain ⟨ht,eq⟩ := ih (i+1) (fun j a b => hs j (by omega) (by omega)) ho
    exact ⟨extend h ht, (congrArg (Res.nu (s.bound i)) eq).trans (hr i h _ ht)⟩

end SSA.ExecutionComparison.Names.Proofs
