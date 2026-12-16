module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms
public import Silmaril.SSA.AssertionPowerset.Framed.Thms

/-!
# Weakest preconditions for nominal ghost steps

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md` §3.8.
See `NOTICES/KrishnaswamiSSA`. The renaming argument follows his `inhaleSet_rep`.
We test arbitrary finitely supported posts against the original framed triples.
-/

public section

namespace SSA.LawsAudit.Ghost.Proofs

open Nom SepAlg
open scoped Pointwise
open Silmaril.SSA.AssertionPowerset (wand)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  {J : Type} {El : J → Type} {W : Type}
  [∀ j, Nominal 𝔸 (El j)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {j : J} {F : Fam 𝔸 (El j) W}
  {P : Set W} {Q : Set (El j × W)} {D : Finset 𝔸}

open Machine in
/-- The single-step tests also apply to the restricted concurrent machine.
Inhale is admitted unconditionally, exhale under determinacy and observe under functionality. -/
theorem admitted {a : (ghostSig 𝔸 S El W).Act} (ha : TStep 𝔸 S El W a)
    (Q : Set ((ghostSig 𝔸 S El W).R a × W)) :
    (M.withGhostT El).Triple (Tree.op a) P Q ↔
      (M.withGhost El).Triple (Tree.op a) P Q := by
  refine ⟨fun h => (withGhostT_sub M).triple h, fun h => Triple.op ?_⟩
  intro x hx g w hj
  rw [withGhostT, only_step_of ha]
  exact h.of_op x hx g w hj

/-- Test extensions of the owned part alone. Names brought in privately must
avoid the input and a support of the post. There is no nonemptiness test. -/
theorem inhale_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (inhaleT S j F) P Q ↔
      ∀ h ∈ P, ∀ x p z, p ∈ F.sat x → Join h p z →
        Disjoint (supp (𝔸 := 𝔸) (x, p) \ supp F) (supp h ∪ D) → (x, z) ∈ Q := by
  constructor
  · intro ht h hh x p z hp hj hd
    obtain ⟨O, he, ho⟩ := ht.of_op h hh emp h (join_emp h)
    change some (inhaleSet F h) = some O at he
    obtain rfl := Option.some.inj he
    obtain ⟨B, y, z', w, e, _, ⟨D', hs', hd'⟩, hj', hy⟩ :=
      ho _ ⟨x, p, z, hp, hj, hd.mono_right Finset.subset_union_left, rfl⟩
    obtain rfl := join_func hj' (join_emp z')
    obtain ⟨π, eq, fix, _⟩ := Res.exists_perm_of_mk_eq e.symm (D ∩ D')
      (hd'.mono_right Finset.inter_subset_right)
      (hd.mono_right (Finset.inter_subset_left.trans Finset.subset_union_right))
    exact eq ▸ (hs.inter hs').smul_mem fix hy
  · intro ht
    apply Machine.Triple.op
    intro h hh g w hj
    refine ⟨inhaleSet F w, rfl, ?_⟩
    intro o ho
    change o ∈ inhaleSet (A := El j) F w at ho
    have so := inhaleSet_supp ho
    obtain ⟨x, p, z, hp, hjp, hd, rfl⟩ := ho
    obtain ⟨y, h1, h2⟩ := join_assoc (join_comm hj) hjp
    let B := supp (𝔸 := 𝔸) (x, p) \ supp F
    have hb : Disjoint B (supp F ∪ supp w) :=
      Finset.disjoint_union_right.mpr ⟨Finset.sdiff_disjoint, hd⟩
    obtain ⟨π, hπ, hπd⟩ := exists_fresh_perm B _ (supp w ∪ D) hb
    have sw := hw _ _ _ hj
    have fg : π • g = g := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [sw, ha])
    have fh : π • h = h := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [sw, ha])
    have ff : π • F = F := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
    have fo : π • Res.mk B (x, z) = Res.mk B (x, z) :=
      smul_eq_of_fixes_supp fun a ha => hπ a (so ha)
    have hy := NomSepAlg.join_smul π h1
    rw [fh] at hy
    have hy' := NomSepAlg.join_smul π h2
    rw [fg] at hy'
    refine ⟨B.map π.toEmbedding, π • x, π • y, π • z, ?_,
      hπd.mono_right (by intro a ha; simp [sw, ha]),
      ⟨D, hs, hπd.mono_right Finset.subset_union_right⟩, join_comm hy', ?_⟩
    · change Res.mk B (x, z) = _
      rw [← fo, Res.smul_mk]
      rfl
    · apply ht h hh _ _ _ (Fam.smul_mem (fun a ha => hπ a (by simp [ha])) hp) hy
      change Disjoint (supp (π • (x, p)) \ supp F) _
      rw [← ff, supp_smul π F, supp_smul π (x, p), ← Finset.map_sdiff]
      exact hπd.mono_right (by intro a ha; simp only [sw, Finset.mem_union] at *; tauto)

/-- The ordinary separating implication is sufficient. -/
theorem inhale_of_wand (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q)
    (h : ∀ x, P ⊆ wand (F.sat x) {w | (x, w) ∈ Q}) :
    (M.withGhost El).Triple (inhaleT S j F) P Q := by
  exact (inhale_iff hw hs).mpr fun _ hh x p z hp hj _ => h x hh p hp z hj

/-- On Krishnaswami's standard heap, inhaling a location and no resource
can guarantee that the result differs from a given name. The wand fails
even with empty input, by testing that very name. -/
theorem wand_not_necessary (k : 𝔸) :
    let I := Std.model 𝔸
    let F := (Ref.Assn.emp : Ref.Assn I [.base .loc]).fam PUnit.unit
    let Q := {v : 𝔸 × Heap 𝔸 | v.1 ≠ k}
    I.M.Triple (I.inhale (.base .loc) F) {emp} Q ∧
      (∀ w, (inhaleSet F w).Nonempty) ∧ emp ∉ wand (F.sat k) {w | (k, w) ∈ Q} := by
  let I := Std.model 𝔸
  let F : Fam 𝔸 𝔸 (Heap 𝔸) := (Ref.Assn.emp : Ref.Assn I [.base .loc]).fam PUnit.unit
  have hf : supp (𝔸 := 𝔸) F = ∅ := by
    apply Finset.subset_empty.mp
    apply supp_subset
    intro π _
    apply Fam.ext
    funext a
    rw [Fam.smul_sat]
    change π • ({emp} : Set (Heap 𝔸)) = {emp}
    rw [Set.smul_set_singleton, NomSepAlg.smul_emp]
  have hs : Supports (↑({k} : Finset 𝔸) : Set 𝔸) {v : 𝔸 × Heap 𝔸 | v.1 ≠ k} := by
    refine supports_set fun π hπ v hv he => ?_
    exact hv (π.toPerm.injective (he.trans (hπ k (by simp)).symm))
  constructor
  · apply (inhale_iff (M := Std.mach 𝔸) (El := Ref.TyDen I.base)
      (j := .base .loc) Heap.w1 hs).mpr
    intro h _ x p _ _ _ hd
    change x ≠ k
    rintro rfl
    change Disjoint (supp (𝔸 := 𝔸) ((x : 𝔸), p) \ supp F) (supp h ∪ {x}) at hd
    rw [hf, Finset.sdiff_empty, supp_prod, supp_name] at hd
    exact Finset.disjoint_left.mp hd (by simp : x ∈ {x} ∪ supp p) (by simp)
  · exact ⟨fun w => inhaleSet_nonempty Std.w2 F (a := k) rfl ⟨w, join_emp w⟩,
      fun h => h emp rfl emp (join_emp emp) rfl⟩

private theorem nonempty_of_step {X : Type} {O O' : Set X} (h : orFault O = some O') :
    O.Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro e
  simp [orFault, e] at h

private theorem post_of_empty {X : Type} [Nominal 𝔸 X] {x y : X} {r t w : W}
    {B : Finset 𝔸} {Q : Set (X × W)}
    (e : Res.mk ∅ (x, r) = Res.mk B (y, w)) (hj : Join t emp w) (hq : (y, t) ∈ Q) :
    (x, r) ∈ Q := by
  rw [join_func hj (join_emp t)] at e
  exact (Res.eq_of_mk_eq_mk_empty e.symm).1 ▸ hq

/-- Determinate exhale tests the remainder at the unique witness. -/
theorem exhale_iff (hw : NomSepAlg.W1 𝔸 W) (hd : F.Determinate)
    (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (exhaleT S j F) P Q ↔
      ∀ h ∈ P, ∃ x, h ∈ star (F.sat x) {r | (x, r) ∈ Q} := by
  constructor
  · intro ht h hh
    obtain ⟨O, he, ho⟩ := ht.of_op h hh emp h (join_emp h)
    change orFault (exhaleSet F h) = some O at he
    obtain ⟨_, x, r, p, hj, hp, _⟩ := nonempty_of_step he
    rw [exhaleSet_eq hd hj hp hw, orFault_singleton] at he
    obtain rfl := Option.some.inj he
    obtain ⟨B, y, t, w, e, _, _, htw, hq⟩ := ho _ rfl
    exact ⟨x, p, r, hp, post_of_empty e htw hq, join_comm hj⟩
  · intro ht
    apply Machine.Triple.op
    intro h hh g w hj
    obtain ⟨x, p, r, hp, hq, hpr⟩ := ht h hh
    obtain ⟨z, hrg, hpz⟩ := join_assoc hpr hj
    refine ⟨{Res.mk ∅ (x, z)}, ?_, ?_⟩
    · change orFault (exhaleSet F w) = _
      rw [exhaleSet_eq hd (join_comm hpz) hp hw, orFault_singleton]
      rfl
    · rintro o rfl
      exact ⟨∅, x, r, z, rfl, Finset.disjoint_empty_left _,
        ⟨D, hs, Finset.disjoint_empty_left _⟩, hrg, hq⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The existential exhale test equals existence plus absence of a bad split. -/
theorem exhale_test (hd : F.Determinate) (h : W) :
    (∃ x, h ∈ star (F.sat x) {r | (x, r) ∈ Q}) ↔
      (∃ x, h ∈ star (F.sat x) Set.univ) ∧ ∀ x, h ∉ star (F.sat x) {r | (x, r) ∉ Q} := by
  constructor
  · rintro ⟨x, p, r, hp, hq, hj⟩
    refine ⟨⟨x, p, r, hp, Set.mem_univ _, hj⟩, ?_⟩
    rintro y ⟨u, v, hu, hn, hk⟩
    obtain ⟨rfl, rfl⟩ := hd (join_comm hj) (join_comm hk) hp hu
    exact hn hq
  · rintro ⟨⟨x, p, r, hp, _, hj⟩, hn⟩
    exact ⟨x, p, r, hp, Classical.byContradiction (fun hq => hn x ⟨p, r, hp, hq, hj⟩), hj⟩

/-- Functional observation tests the original state and requires a witness. -/
theorem observe_iff (hw : NomSepAlg.W1 𝔸 W) (hf : F.Functional)
    (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (observeT S j F) P Q ↔
      ∀ h ∈ P, (∃ x, h ∈ star (F.sat x) Set.univ) ∧
        ∀ x, h ∈ star (F.sat x) Set.univ → (x, h) ∈ Q := by
  constructor
  · intro ht h hh
    obtain ⟨O, he, ho⟩ := ht.of_op h hh emp h (join_emp h)
    change orFault (observeSet F h) = some O at he
    obtain ⟨_, x, r, p, hj, hp, _⟩ := nonempty_of_step he
    refine ⟨⟨x, p, r, hp, Set.mem_univ _, join_comm hj⟩, ?_⟩
    rintro y ⟨u, v, hu, _, huv⟩
    rw [observeSet_eq hf (join_comm huv) hu hw, orFault_singleton] at he
    obtain rfl := Option.some.inj he
    obtain ⟨B, y', t, w, e, _, _, htw, hq⟩ := ho _ rfl
    exact post_of_empty e htw hq
  · intro ht
    apply Machine.Triple.op
    intro h hh g w hj
    obtain ⟨⟨x, hx⟩, hq⟩ := ht h hh
    have hpost := hq x hx
    obtain ⟨p, r, hp, _, hpr⟩ := hx
    obtain ⟨z, _, hpz⟩ := join_assoc hpr hj
    refine ⟨{Res.mk ∅ (x, w)}, ?_, ?_⟩
    · change orFault (observeSet F w) = _
      rw [observeSet_eq hf (join_comm hpz) hp hw, orFault_singleton]
      rfl
    · rintro o rfl
      exact ⟨∅, x, h, w, rfl, Finset.disjoint_empty_left _,
        ⟨D, hs, Finset.disjoint_empty_left _⟩, hj, hpost⟩

end SSA.LawsAudit.Ghost.Proofs
