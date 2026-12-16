module

public import Silmaril.SSA.SpawnLaws.Loops.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Finite
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Map

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {c : X → Tree S.R (Z ⊕ X)} {d : Y → Tree S.R (Z ⊕ Y)} {f : X → Tree S.R Y}
  {I : Set (X × W)} {J : Set (Y × W)} {Q : Set (Z × W)} {D : Finset 𝔸}
  (E : M.Equivariant) (N : M.NoInvent)

-- A coinduction principle on nominal exit classes. Close the invariant
-- under permutations fixing D to follow actual representatives of each exit.
include E in
theorem nominal_coind (sc : FunSupports (↑D : Set 𝔸) c) (R : X → W → Prop)
    (next : ∀ x w, R x w → M.Diverges (c x) w ∨ ∃ B y v,
      M.ExitsTo (c x) w (Res.mk B (Sum.inr y, v)) ∧ Disjoint B D ∧ R y v)
    {x : X} {w : W} (h : R x w) : M.Diverges (Tree.dagger c x) w := by
  let T := fun x w => ∃ (π : FinPerm 𝔸) (y : X) (v : W), (∀ a ∈ D, π a = a) ∧ R y v ∧ x = π • y ∧ w = π • v
  apply LoopDiverges.diverges E sc Finset.Subset.rfl
  refine ⟨T, ⟨1, x, w, fun _ _ => rfl, h, (one_smul _ _).symm, (one_smul _ _).symm⟩, ?_⟩
  rintro _ _ ⟨π, y, v, hπ, r, rfl, rfl⟩
  rw [← sc π hπ y]
  rcases next y v r with div | ⟨B, z, u, ⟨_, _, _, ex, eq⟩, dis, hr⟩
  · exact .inl (div.smul E π)
  obtain ⟨C, i, q, ex', eq', dis'⟩ := ex.exists_rep_disjoint E D
  obtain ⟨σ, ep, hσ, _, _⟩ := Res.exists_perm_of_mk_eq (eq.trans eq') D dis dis'
  have ei : Sum.inr (σ • z) = i := congrArg Prod.fst ep
  have ev : σ • u = q := congrArg Prod.snd ep
  subst i q
  refine .inr ⟨_, _, _, ex'.smul E π, Machine.disjoint_map_of_fixes hπ dis', π * σ, z, u, ?_, hr,
    (mul_smul _ _ _).symm, (mul_smul _ _ _).symm⟩
  intro a ha
  change π (σ a) = a
  rw [hσ a ha, hπ a ha]

variable (m : LoopMap M D c d f I J Q)
  {x : X} {h g w : W} (hh : (x, h) ∈ I) (j : Join h g w)

include m E N hh j

theorem map_div_back (div : M.Diverges ((f x).bind (Tree.dagger d)) w) :
    M.Diverges (Tree.dagger c x) w := by
  let R := fun x w => (∃ h, (x, h) ∈ I ∧ Join h g w) ∧ M.Diverges ((f x).bind (Tree.dagger d)) w
  refine nominal_coind E m.sc R ?_ ⟨⟨h, hh, j⟩, div⟩
  rintro x w ⟨⟨a, ha, ja⟩, dv⟩
  have fix := (map_fix E N m x).symm a ha g w ja
  have nf := (target_triple E m x a ha g w ja).1
  have step := ((out_eq_iff.mp fix).2 nf).2.mp dv
  rcases step.of_bind E (m.sc.apply x) (supp g ∪ (D ∪ D)) with dv | ⟨B, z, v, ex, dis, dv⟩
  · exact .inl dv
  cases z with
  | inl _ => exact (M.not_diverges_ret dv).elim
  | inr x' =>
    obtain ⟨a', ja', ha'⟩ := (m.tc x).exits (supports_sumPost m.sq m.si) ha ja ex dis
    exact .inr ⟨B, x', v, ⟨_, _, _, ex, rfl⟩, dis.mono_right (by simp), ⟨a', ha', ja'⟩, dv⟩

-- If the target does not diverge, neither does the state change. Its
-- unique exit lets each source back edge determine a target back edge.
theorem map_div_forward (div : M.Diverges (Tree.dagger c x) w) :
    M.Diverges ((f x).bind (Tree.dagger d)) w := by
  by_contra nd
  let F := supp (𝔸 := 𝔸) g ∪ (D ∪ D)
  let R := fun y v => ∃ x h w, (x, h) ∈ I ∧ Join h g w ∧
    ¬ M.Diverges ((f x).bind (Tree.dagger d)) w ∧ M.LoopDiverges c F x w ∧
    M.ExitsTo (f x) w (Res.mk ∅ (y, v)) ∧ ∀ o, M.ExitsTo (f x) w o → o = Res.mk ∅ (y, v)
  have no := fun (h : M.Diverges (f x) w) => nd (h.bind_left E m.sd.dagger)
  obtain ⟨y, v, ex, hu⟩ := m.unique x h hh g w j no
  apply nd
  refine ex.diverges_bind E m.sd.dagger (Finset.disjoint_empty_left _) (nominal_coind E m.sd R ?_
    ⟨x, h, w, hh, j, nd, div.rounds E m.sc F, ex, hu⟩)
  rintro y v ⟨x, a, w, ha, ja, nd, dv, ex, hu⟩
  have no := fun (h : M.Diverges (f x) w) => nd (h.bind_left E m.sd.dagger)
  have nf := (target_triple E m x a ha g w ja).1
  have fix := (out_eq_iff.mp ((map_fix E N m x).symm a ha g w ja)).2 nf
  have sk := resume_sup (bind_sup m.sf m.sd.dagger)
  rcases dv.unfold with dv | ⟨B, x', w', edge, dis, dv⟩
  · exact (nd (fix.2.mpr (dv.bind_left E sk))).elim
  have disD : Disjoint B D := dis.mono_right (by simp [F])
  have nd' : ¬ M.Diverges ((f x').bind (Tree.dagger d)) w' :=
    fun h => nd (fix.2.mpr (Diverges.bind_right sk edge disD h))
  obtain ⟨a', ja', ha'⟩ := (m.tc x).exits (supports_sumPost m.sq m.si) ha ja edge dis
  obtain ⟨y', v', ex', hu'⟩ := m.unique x' a' ha' g w' ja' (fun h => nd' (h.bind_left E m.sd.dagger))
  refine .inr ⟨B, y', v', ?_, disD, x', a', w', ha', ja', nd', dv, ex', hu'⟩
  have tag : FunSupports (↑D : Set 𝔸) (fun y : Y => (Tree.ret (Sum.inr y) : Tree S.R (Z ⊕ Y))) :=
    fun π _ y => Tree.smul_ret π (Sum.inr y)
  have t := ex'.bind E N tag (Finset.disjoint_empty_left _) ⟨_, _, _, Exits.ret _ _, rfl⟩
  have e := ExitsTo.bind E N (back_sup (Z := Z) m.sf) ⟨_, _, _, edge, rfl⟩ disD t
  simp only [Res.nu_mk, Finset.union_empty] at e
  have eq := m.step x a ha g w ja
  have sf := m.sf.apply x
  have nt := (Triple.bind E sf m.sj (supports_sumPost m.sq m.sj) (m.tf x) m.td a ha g w ja).1
  have ht := ((out_eq_iff.mp eq.symm).2 nt).1 _ |>.mpr e
  have eq' := out_bind_uniq E N sf m.sd (m.tf x a ha g w ja).1 no ex hu
  exact ((out_eq_iff'.mp eq').2 nt).1 _ |>.mp ht

omit hh j in
theorem loop_fusion (x : X) :
    M.Agree (Tree.dagger c x) ((f x).bind (Tree.dagger d)) {h | (x, h) ∈ I} := by
  intro h hh g w j
  have tc := Triple.dagger E m.sc m.sq (supports_sumPost m.sq m.si) m.tc x
  exact out_eq_iff.mpr ⟨iff_of_false (tc h hh g w j).1 (target_triple E m x h hh g w j).1,
    fun _ => ⟨map_exits E N m x hh j, map_div_forward E N m hh j, map_div_back E N m hh j⟩⟩

end Silmaril.SSA.SpawnLaws.Proofs
