module

public import Silmaril.SSA.Refinement.ExternalCuts.Transfer.Defs
public import Silmaril.SSA.Refinement.NoFault.Rigidity.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms

/-!
# From nonblocking segments to runs and external cuts

New consequences of Neel Krishnaswami's segment invariant, thread progress
and run order. I0 excludes empty successful sets of *base* outcomes.
-/

public section

universe u

namespace SSA.ExternalCuts.Proofs

open Nom Pool SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {s : Finset 𝔸} {c d : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Nowhere jointly stuck is downward closed under the fifth clause alone. -/
theorem neverStuck_of_shows (h : ShowsStuckS M sem Sp s c d p) (hn : NeverStuck M sem Sp s d p) :
    NeverStuck M sem Sp s c p := by
  rintro E _ D q t T o hD hK ho hF _ rfl q' bad
  exact hn E D q t T o hD hK ho (fits_one_iff.1 hF) _ rfl q' (h E D q t T o hD hK ho hF q' bad)

/-- A joint wait can be observed by halting a named observer. -/
theorem jointWait_not_neverStuck {a : (thrSigF 𝔸 Fml S).Act}
    (h : JointWaitTest M sem Sp s c p a) : ¬ NeverStuck M sem Sp s c p := by
  rintro hn
  obtain ⟨E, inst, D, q, t, T, o, hD, hK, ho, hF, D', σ, q', z, u, κ, r, hr, hf, hu, _, hw⟩ := h
  have live : σ.pool.dom ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨u, FMap.mem_dom_of_eq_some hu⟩
  have off : ¬ σ.AtBot := by
    rintro ⟨v, f, hv⟩
    obtain ⟨a', κ', e⟩ := (hw v _ f hv).node
    exact Tree.bot_ne_node a' κ' e
  obtain ⟨w, hs⟩ := Refinement.NoFault.avoids_dead_iff.1 hn E D q t T o hD hK ho hF _ hr live off
  exact not_step_of_waits hf hw w hs

/-- A sufficient test for transferring the external `nb` requirement.
No equality of individual executions is assumed. -/
theorem generators_of_exposes (h : ShowsStuckS M sem Sp s c d p)
    (hn : NeverStuck M sem Sp s d p) (hx : ExposesWaits M sem Sp s c p) :
    Generators M sem Sp s .nb c p := by
  intro E _ D q t T o hD hK ho hF D' σ q' hr u a κ r hu he
  by_contra bad
  exact jointWait_not_neverStuck (hx E D q t T o hD hK ho hF D' σ q' hr u a κ r hu he bad)
    (neverStuck_of_shows h hn)

/-- A lone acquire at a half share admits the joint test, independently
of its continuation. This is the stationary-holder experiment of (N1). -/
theorem jointWait_half_acquire {R : Fml} (hR : Precise sem R) (ℓ : 𝔸)
    (s : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    JointWaitTest M sem (fun _ => ∅) s (acquireN ℓ c)
      (cell W ℓ (halfCell false R)) ⟨.inr .acquire, ℓ⟩ := by
  let E := Pool.Env.still X (cell W ℓ (halfCell true R))
  let D := insert ℓ (s ∪ supp R)
  have hℓ := Finset.mem_insert_self ℓ (s ∪ supp R)
  have hs : s ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have hk : supp R ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have hf := fitsAt_held (ℓ := ℓ) (t := ℓ) hR (acquireN ℓ c)
  refine ⟨E, inferInstance, D, PUnit.unit, ℓ, heldTbl ℓ R, none, hs, start_held hℓ hℓ hk,
    fun _ => rfl, ⟨_, hf⟩, D, _, PUnit.unit, _, ℓ, _, _, Relation.ReflTransGen.refl, hf,
    FMap.val_single_self ..,
    ⟨.env, Cfg.env_mem_slots, (fun h => by cases h), Finset.mem_singleton_self ℓ⟩, ?_⟩
  intro v k r ht
  change (FMap.single ℓ (acquireN ℓ c, _)).val v = _ at ht
  rw [FMap.val_single] at ht
  split_ifs at ht
  exact Waits.acquire (Prod.mk.inj (Option.some.inj ht)).1.symm (FMap.val_single_self ..)

variable [∀ k, Nominal 𝔸 (S.Arg k)]

private theorem nb_start
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hπ : NbRel M sem Q Sp s c p)
    {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {D : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hD : s ⊆ D) (hK : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    NbInv M sem E (D, Cfg.one T t c p o, q) (D, Cfg.one T t c p o, q) := by
  let σ := Cfg.one T t c p o
  have onlyThread : ∀ u k r, σ.pool.val u = some (k, r) → u = t ∧ k = c ∧ r = p := by
    intro u k r hu
    change (FMap.single t (c, p)).val u = _ at hu
    rw [FMap.val_single] at hu
    split_ifs at hu with e
    exact ⟨e, Prod.mk.inj (Option.some.inj hu.symm)⟩
  have stop : StopOk sem Sp (σ.tok.val t) := by
    change StopOk sem Sp ((tokOne t o).val t)
    rwa [tokOne_val_self]
  refine NbInv.start (good_one_of_safeDRev hs hD ho hF) (Finset.singleton_subset_iff.2 hK.id) ?_ ?_
  · intro u k r hu
    obtain ⟨rfl, rfl, rfl⟩ := onlyThread u k r hu
    exact NbFresh.mid ⟨s, hD, hπ.conseq (fun _ => Set.subset_univ _) stop.stopPost⟩
  · intro u k r hu _
    obtain ⟨rfl, rfl, rfl⟩ := onlyThread u k r hu
    exact Machine.psiNb_mono hπ.unfold.seg hD

/-- Ordinary `nb`-safety implies the external check, without I0. -/
theorem generators_of_piSafe (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hπ : NbRel M sem Q Sp s c p) : Generators M sem Sp s .nb c p := by
  rintro E _ D q t T o hD hK ho hF D' σ q' hr u ⟨k | k, v⟩ κ r hu _
  · trivial
  · have h := (nb_start hs hπ hD hK ho hF).reach hr
    obtain ⟨_, _, hg, _⟩ := (h.mid _ _ _ hu).at_node (h.good.safe _ _ _ hu).supports
    exact hg

/-- Under I0, ordinary `nb`-safety excludes **every** joint deadlock.
Another successful or divergent run to the same observer state is immaterial. -/
theorem neverStuck_of_piSafe (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hπ : NbRel M sem Q Sp s c p) : NeverStuck M sem Sp s c p := by
  rintro E _ D q t T o hD hK ho hF _ rfl q' ⟨D', σ, hr, live, hd⟩
  have h := (nb_start hs hπ hD hK ho hF).reach hr
  obtain ⟨z, hz⟩ := h.good.fits
  have nf : ¬ LFault M sem D' σ := by
    rintro ⟨u, k, r, hu, bad⟩
    exact (h.good.safe _ _ _ hu).not_thrFault (fun _ h => h) bad
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 live
  obtain ⟨⟨k, r⟩, ht⟩ := FMap.mem_dom_iff.1 hu
  obtain ⟨w, hw⟩ := nb_progress h.good h.mid (atEnd_of_dead h0 hd hz nf ht)
  exact hd.2 w (.inl hw)

/-- For a run-valid upper tree, external `nb` cuts rule out joint deadlock
provided fully waiting pools have an external waiter. -/
theorem neverStuck_of_visible (hv : ValidRuns M sem Q Sp s c p)
    (hw : VisibleWaits M sem Sp s c p) (hg : Generators M sem Sp s .nb c p) :
    NeverStuck M sem Sp s c p := by
  rintro E _ D q t T o hD hK ho hF _ rfl q' ⟨D', σ, hr, live, hd⟩
  have nf := (hv.runs E D q t T o hD hK ho hF D' σ q' hr).nofault
  obtain ⟨z, hf⟩ := fits_reach hr hF
  obtain ⟨u, a, κ, r, hu, he⟩ := hw E D q t T o hD hK ho hF D' σ q' z hr hf live
    (fun _ _ _ ht => waits_of_dead hd hf nf ht)
  have gen := hg E D q t T o hD hK ho hF D' σ q' hr u a κ r hu he
  rcases (waits_of_dead hd hf nf hu).kind with e | e | ⟨_, e⟩ <;>
    obtain ⟨k, v⟩ := a <;> cases e
  · exact gen
  · exact gen
  · exact he

/-- Transfer from external cuts to external cuts under one-way run
refinement. Visibility is needed on the upper side and exposure on the lower. -/
theorem generators_of_leR (h : LeR M sem Sp s c d p)
    (hx : ExposesWaits M sem Sp s c p) (hw : VisibleWaits M sem Sp s d p)
    (hg : Generators M sem Sp s .nb d p) : Generators M sem Sp s .nb c p := by
  exact generators_of_exposes h.stuck (neverStuck_of_visible h.valid' hw hg) hx

end SSA.ExternalCuts.Proofs
