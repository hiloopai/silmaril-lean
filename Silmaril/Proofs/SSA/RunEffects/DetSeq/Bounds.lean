module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolLeRCongRuns.Thms
public import Silmaril.SSA.RunEffects.Determinacy.Thms
public import Silmaril.SSA.RunInvariance.Segment.Thms

/-!
# From pool bounds to concrete exits

Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2* effect clause
at `d3fc7e26a9140566dfc09284fab29b798806d60e`,
`notes/concurrent/invariant-safety.md` §§7.3 and 7.10.
See `docs/ssa/ssa-v2/deterministic-sequencing.md`.
-/

public section
namespace SSA.RunEffects.DetSeq.Proofs

universe u
open Nom Pool Refinement
open scoped Pointwise ProdAlg

variable {A F W Z Y : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Z] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c : Tree (thrSigF A F S).R Z} {b : Tree S.R Z}
  {d : Z → Tree (thrSigF A F S).R Y} {k : Z → Tree S.R Y}

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

private theorem basePost (h : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b) p) :
    ValidRuns M sem (fun K => {v | v.2.2 = p.2 ∧
      ∃ L, L ⊆ K ∧ M.SegEnd D b p.1 L v.1 v.2.1}) (fun _ => ∅) D (Tree.thrF b) p := by
  let Q : Finset A → Set (Z × W) := fun K => {v | ∃ L, L ⊆ K ∧ M.SegEnd D b p.1 L v.1 v.2}
  have ends : M.EndsIn Q D (Tree.thrF (Fml := F) b) p.1 := by
    intro K e w r
    rw [Tree.cut_thrF] at r
    obtain ⟨L, z, w', run, fin⟩ := r.of_bind
    obtain ⟨rfl, rfl, rfl⟩ := fin.of_ret
    exact ⟨z, rfl, _, subset_rfl, run⟩
  have mono : Monotone Q := fun _ _ sub _ ⟨K, hK, r⟩ => ⟨K, hK.trans sub, r⟩
  exact (RunInvariance.validRuns_of_ends h ends mono).conseq
    (fun _ _ h => ⟨h.2.2, h.2.1⟩) (fun _ => subset_rfl)

include hw hm hs in
theorem valid_base (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b) p :=
  let pers := Machine.Acts.mono (fun a _ => hm a) (Machine.acts_true b)
  (RunOrder.childStops_iff hw hs (Tree.childStops_thrF b)).mpr
    (DeterministicPools.domain hw pers hb (det _ rfl _ _ (SepAlg.join_emp p.1)).1)

include hw hm he hi hs in
theorem bind_lower {u : Tree (thrSigF A F S).R Z}
    (le : LeRet M sem D c u p) (hd : FunSupports (↑D : Set A) d)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p)
    (hu : Pool.DetR M sem D (u.bind d) p) :
    Pool.DetR M sem D (c.bind d) p := by
  obtain ⟨s, v, sup, det, upper⟩ := hu
  have sub : D ⊆ D ∪ s := Finset.subset_union_left
  have h := LeRet.bind_left hw hm he hi hs hd sub (le.mono sub) (hv.mono sub) upper.valid
  exact ⟨s, v, sup, det, h.trans upper⟩

include hw hm he hi hs in
theorem bind_uniform
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1})
    (hd : FunSupports (↑D : Set A) d) (hk : FunSupports (↑D : Set A) k)
    (next : ∀ K z w, M.SegEnd D b p.1 K z w → M.Det (k z) {w} ∧
      LeRet M sem K (d z) (Tree.thrF (k z)) (w, p.2)) :
    Pool.DetR M sem D (b.thrF.bind d) p := by
  have lift : FunSupports (↑D : Set A) (fun z => Tree.thrF (Fml := F) (k z)) :=
    fun π fix z => by rw [Tree.smul_thrF, hk π fix z]
  have final : LeRet M sem D (b.thrF.bind d) (b.thrF.bind (fun z => (k z).thrF)) p :=
    LeR.bind_right_runs hw hm he hi hs hd lift subset_rfl (basePost (valid_base hw hm hs hb det))
      (fun _ _ r _ _ h => by
        obtain ⟨w, tok⟩ := r
        obtain ⟨eq, K, sub, endK⟩ := h
        change tok = p.2 at eq
        subst tok
        exact (next K _ _ endK).2.mono sub)
  rw [← Tree.thrF_bind] at final
  have db : M.psiDet Z D b p.1 := det
  have dk := Machine.psiDet_bind he hi hw hm hb hk db (fun K z w r => (next K z w r).1)
  have supported := Tree.supports_bind hb hk
  rw [Set.union_self] at supported
  exact ⟨∅, b.bind k, by rwa [Finset.union_empty], dk, by rwa [Finset.union_empty]⟩

include hw hm hi hs in
theorem admitted_exit
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    {Mid : Finset A → Set (Z × Part A W F)} (start : HasStart S Z sem D p)
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) (le : LeRet M sem D c (Tree.thrF b) p)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p) (hex : ∃ B z w, M.Exits b p.1 B z w) :
    ∃ K B z w, D ⊆ K ∧ Disjoint B D ∧ M.Exits b p.1 B z w ∧
      (z, (w, p.2)) ∈ Mid K ∧ supp z ⊆ K ∧ supp (w, p.2) ⊆ K := by
  obtain ⟨_, _, _, exit⟩ := hex
  have one := det _ rfl _ _ (SepAlg.join_emp p.1)
  have pers := Machine.Acts.mono (fun a _ => hm a) (Machine.acts_true b)
  have total := DeterministicPools.total_of_progress (Sp := fun _ => ∅) (sem := sem)
    (p := p) hw pers h0 hb one.1 (one.of_exit exit).1
  obtain ⟨J, g, t, T, o, sub, st, fit⟩ := start.quiet
  have order := (RunOrder.on_valid le.valid le.valid').mp ⟨le.shows, le.stuck⟩
  obtain ⟨B, z, w, K, _, e, fresh, path, _⟩ :=
    DeterministicPools.finish hw pers hi hs hb one.1 total order sub st (stopOk_empty o) (fit c)
  have v := valid.runs (Env.quiet A W F Z) J g t T o sub st (stopOk_empty o) (fit c) K _ _ path.reach
  have known := Known.reach hw path.reach (st.known (valid.sup.mono (Finset.coe_subset.mpr sub)))
  have out : (Cfg.oneRet (S := S) T t z (w, p.2) o).out.val t = some (z, (w, p.2)) :=
    FMap.val_single_self _ _
  exact ⟨K, B, z, w, sub.trans (reach_names path.reach), fresh.mono_right sub,
    e, (v.out _ _ _ out).2, (Cfg.supports_out known.pool out).2⟩

include hw hm in
omit [Nominal A F] in
theorem fresh_exit {K : Finset A} {z : Z} {w : W} (hb : Supports (↑D : Set A) b)
    (safe : ¬ M.Faults b p.1) (e : M.SegEnd D b p.1 K z w) :
    ∃ B, Disjoint B D ∧ M.Exits b p.1 B z w := by
  obtain ⟨B, _, h⟩ := e.aexits_triv hw hm hb safe subset_rfl (by simp)
  exact ⟨B, h.disjoint.mono_right Finset.subset_union_left, h.exits_alone hw hm safe⟩

omit [Infinite A] [DecidableEq A] in
theorem extend_orbit {P V : Type u} [MulAction (FinPerm A) P] [MulAction (FinPerm A) V]
    (z : P) (v fallback : V) (defaultFixed : Supports (↑D : Set A) fallback)
    (fixed : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → π • z = z → π • v = v) :
    ∃ k : P → V, FunSupports (↑D : Set A) k ∧ k z = v := by
  classical
  let R := fun (x : P) (π : FinPerm A) => (∀ a ∈ D, π a = a) ∧ π • z = x
  let k := fun x => if h : ∃ π, R x π then h.choose • v else fallback
  have at_rep {x} {π : FinPerm A} (h : R x π) : k x = π • v := by
    have ex : ∃ σ, R x σ := ⟨π, h⟩
    simp only [k, dite_eq_left ex]
    obtain ⟨fix, eq⟩ := ex.choose_spec
    have stab := fixed (π⁻¹ * ex.choose)
      (fun a ha => by rw [FinPerm.mul_apply, fix a ha, FinPerm.inv_apply_of_fixes (h.1 a ha)])
      (by rw [mul_smul, eq, ← h.2, inv_smul_smul])
    rw [mul_smul, inv_smul_eq_iff] at stab
    exact stab
  have comp {π σ : FinPerm A} {x : P} (fix : ∀ a ∈ D, π a = a) (h : R x σ) : R (π • x) (π * σ) :=
    ⟨fun a ha => by rw [FinPerm.mul_apply, h.1 a ha, fix a ha], by rw [mul_smul, h.2]⟩
  refine ⟨k, ?_, ?_⟩
  · intro π fix x
    by_cases hx : ∃ σ, R x σ
    · obtain ⟨σ, hσ⟩ := hx
      rw [at_rep hσ, at_rep (comp fix hσ), mul_smul]
    · have hy : ¬ ∃ σ, R (π • x) σ := by
        rintro ⟨σ, hσ⟩
        have h := comp (π := π⁻¹) (fun a ha => FinPerm.inv_apply_of_fixes (fix a ha)) hσ
        rw [inv_smul_smul] at h
        exact hx ⟨_, h⟩
      simp only [k, dite_eq_right hx, dite_eq_right hy, defaultFixed π fix]
  · simpa using at_rep (π := 1) ⟨fun _ _ => rfl, one_smul _ z⟩

include hw hm he hi hs in
theorem bind_no_exit
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) (le : LeRet M sem D c (Tree.thrF b) p)
    (hd : FunSupports (↑D : Set A) d) (none : ¬ ∃ B z w, M.Exits b p.1 B z w)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    Pool.DetR M sem D (c.bind d) p := by
  apply bind_lower hw hm he hi hs le hd hv
  refine bind_uniform hw hm he hi hs hb det hd (k := fun _ => ⊥)
    (fun π _ _ => Tree.smul_bot π) ?_
  intro _ z w e
  obtain ⟨B, _, out⟩ := fresh_exit hw hm hb (det _ rfl _ _ (SepAlg.join_emp p.1)).1 e
  exact (none ⟨B, z, w, out⟩).elim

end SSA.RunEffects.DetSeq.Proofs
