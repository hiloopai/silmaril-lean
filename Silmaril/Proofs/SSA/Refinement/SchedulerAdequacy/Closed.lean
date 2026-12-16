module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Prefixes
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms

/-! Use the indexed scheduler simulation for Neel Krishnaswami’s SC model.
Only tree support must survive splitting. The outbox recorder hides final knowledge.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace Proofs

open ClosedOutcomes

variable {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {s : Finset 𝔸}
  {c d : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {h f : W}

theorem of_prefixes (hc : Supports (↑D : Set 𝔸) c) (ht : t₀ ∈ D) (hτ : τ.2.2.dom ⊆ D)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hv : ∀ B K ρ, RunG M sem g D (Cfg.closed t₀ c k) B K ρ →
      ¬ LFault M sem K ρ ∧ ∀ i x p, ρ.out.val i = some (x, p) → i = t₀ ∧ (x, p) ∈ Post K) :
    Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) := by
  refine ⟨Related.init_corr hc ht, ⟨τ, fit⟩, ?_, ?_⟩
  · intro B K ρ run
    have hr := (reach_still_iff (u := .unit) (u' := .unit)).mpr ⟨B, run⟩
    have hn := (SchedulerAdequacy.noToken_reach ht (Finset.notMem_empty _) hr).2
    have named : TreeNames D (Cfg.closed t₀ c k) := TreeNames.one (T := Tbl.nil) (o := none) hc
    exact ⟨(SchedulerAdequacy.okAt_iff hn).mpr (hv B K ρ run), TreeNames.reach named hr⟩
  · intro τ' fit'
    obtain rfl := (Prod.mk.inj (fit'.prod.func fit.prod)).2
    exact hτ

theorem of_validRuns (hv : Pool.ValidRuns M sem Post (fun _ => ∅) s c k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) :
    Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) := by
  have hc := hv.sup.mono (Finset.coe_subset.mpr hs)
  have hg := start.env.supp_part (Finset.Subset.refl D) start.state
  refine of_prefixes hc start.id (runs_whole_closed hc fit start.id hg start.part) fit ?_
  intro B K ρ run
  have ok := hv.runs (Pool.Env.still X g) D .unit t₀ Tbl.nil none hs start (stopOk_empty none)
    ⟨_, fit⟩ K ρ .unit (reach_still_iff.mpr ⟨B, run⟩)
  exact ⟨ok.nofault, ok.out⟩

theorem of_domain (hv : NoFault.Domain M sem (fun _ => ∅) s c k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) (only : PrincipalAt M sem t₀ g D c k) :
    Related M sem (fun _ => Set.univ) t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) := by
  have hc := hv.supports.mono (Finset.coe_subset.mpr hs)
  have hg := start.env.supp_part (Finset.Subset.refl D) start.state
  refine of_prefixes hc start.id (runs_whole_closed hc fit start.id hg start.part) fit ?_
  intro B K ρ run
  have path := (reach_still_iff (u := .unit) (u' := .unit)).mpr ⟨B, run⟩
  have nf := hv.free (Pool.Env.still X g) D .unit t₀ Tbl.nil none hs start (stopOk_empty none) ⟨_, fit⟩ _ path
  exact ⟨mt LocalOutcomes.lfault_iff.mp nf, fun _ _ _ e =>
    ⟨Finset.mem_singleton.mp (only _ _ _ run (FMap.mem_dom_of_eq_some e)), Set.mem_univ _⟩⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem principal_down (le : ShowsFinS M sem (fun _ => ∅) s c d k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : Fits sem (Cfg.closed t₀ c k) g) (hr : PrincipalAt M sem t₀ g D d k) :
    PrincipalAt M sem t₀ g D c k := by
  intro B K ρ path i hi
  obtain ⟨⟨x, p⟩, hx⟩ := FMap.mem_dom_iff.mp hi
  have seen : Outbox.Seen M sem (Pool.Env.still X g) (D, Cfg.closed t₀ c k, .unit)
      .unit i x p (ρ.tok.val i) := ⟨K, ρ, reach_still_iff.mpr ⟨B, path⟩, hx, rfl⟩
  obtain ⟨_, _, run, out, _⟩ := Outbox.transfer le hs start (stopOk_empty none) fit seen
  obtain ⟨_, hg⟩ := reach_still_iff.mp run
  exact hr _ _ _ hg (FMap.mem_dom_of_eq_some out)

theorem inclusion_iff (eqv : M.Equivariant) (ni : M.NoInvent)
    (le : NoFault.LeS M sem (fun _ => ∅) s c d k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) (hr : PrincipalAt M sem t₀ g D d k) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧
      (observed M c w ⊆ observed M d w ↔
        (ReachesEmpty M sem g D (Cfg.closed t₀ c k) →
          StuckAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ d k) .unit .unit ∨
            ReachesEmpty M sem g D (Cfg.closed t₀ d k))) := by
  have hl := principal_down le.shows.finRev hs start ⟨_, fit⟩ hr
  have left := of_domain le.left hs start fit hl
  have right := of_domain le.right hs start ((fitsAt_one_iff (T := Tbl.nil) (o := none) (c' := d)).mp fit) hr
  have hw := supp_whole_closed (le.left.supports.mono (Finset.coe_subset.mpr hs)) fit start.id
    (start.env.supp_part (Finset.Subset.refl D) start.state) start.part
  have ord := le.pool (Pool.Env.still X g) D .unit t₀ Tbl.nil none hs start (stopOk_empty none) ⟨_, fit⟩
  exact ⟨Related.excludes_faults eqv left, Related.excludes_faults eqv right,
    subset_iff eqv ni hw left right (fun ρ => ord.base.ends ρ .unit) (ord.base.divAt .unit)
      (ord.extra Observations.dead (Set.mem_singleton _) .unit)⟩

theorem inclusion (eqv : M.Equivariant) (ni : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (le : NoFault.LeS M sem (fun _ => ∅) s c d (h, emp))
    (hr : Outbox.Returns M sem (fun _ => Set.univ) (fun _ => ∅) s d (h, emp)) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧ observed M c w ⊆ observed M d w := by
  let t := Classical.arbitrary 𝔸
  let k : Part 𝔸 W Fml := (h, emp)
  let g : Part 𝔸 W Fml := (f, emp)
  let D := insert t (s ∪ supp g ∪ supp k)
  have hs : s ⊆ D := by unfold D; grind
  have start : Start (Pool.Env.still X g) D Tbl.nil t k none .unit :=
    start_still (by unfold D; grind) (by simp [D]) (by unfold D; grind)
  have fit : FitsAt sem (Cfg.closed t c k) g (w, emp) := fitsAt_closed ⟨hj, join_emp _⟩
  have only : PrincipalAt M sem t g D d k := by
    intro B K ρ run i hi
    obtain ⟨⟨x, p⟩, hx⟩ := FMap.mem_dom_iff.mp hi
    exact Finset.mem_singleton.mpr (hr (Pool.Env.still X g) D .unit t Tbl.nil none hs start (stopOk_empty none)
      ⟨_, fitsAt_closed ⟨hj, join_emp _⟩⟩ K ρ .unit (reach_still_iff.mpr ⟨B, run⟩) i x p hx).1
  obtain ⟨l, r, iff⟩ := inclusion_iff eqv ni le hs start fit only
  exact ⟨l, r, iff.mpr fun bad => (not_reachesEmpty h0 bad).elim⟩

end Proofs

end SSA.Refinement.SchedulerAdequacy
