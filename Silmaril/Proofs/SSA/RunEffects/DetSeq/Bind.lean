module

public import Silmaril.SSA.RunEffects.DetSeq.Path.Thms
public import Silmaril.SSA.RunEffects.CommonExit.Thms

/-!
# Determinacy of sequencing on replayable machines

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

include he hs in
private theorem perm_det (π : FinPerm A) {g : Tree (thrSigF A F S).R Y}
    (h : Pool.DetR M sem D g p) : Pool.DetR M sem (D.map π.toEmbedding) (π • g) (π • p) := by
  obtain ⟨s, u, _, du, le⟩ := h
  have le' := (LeRet.perm_iff he hs π).mpr le
  rw [Finset.map_union, Tree.smul_thrF] at le'
  exact ⟨s.map π.toEmbedding, π • u, DeterministicPools.supports_base le'.valid'.sup,
    Machine.psiDet_smul he π (D := D ∪ s) du, le'⟩

include hw hm he hi hs in
/-- If the upper base tree terminates, determinacy at one fresh exit
suffices for the continuation. Its reservation may be arbitrary. -/
theorem bind_of_fresh_exit
    (h0 : ∀ a w, M.step a w ≠ some ∅) (replay : Replayable M)
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) (le : LeRet M sem D c b.thrF p)
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    {B K : Finset A} {z : Z} {w : W}
    (ex : M.Exits b p.1 B z w) (sep : Disjoint B D)
    (next : Pool.DetR M sem K (d z) (w, p.2))
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    Pool.DetR M sem D (c.bind d) p := by
  obtain ⟨B', y, w', run, eq⟩ := ex.avoiding he D
  obtain ⟨π, moves, fix, _, _⟩ := Res.exists_perm_of_mk_eq eq D sep run.disjoint
  have hreply : π • z = y := congrArg Prod.fst moves
  have hstate : π • w = w' := congrArg Prod.snd moves
  have hp' : π • p = p := smul_eq_of_fixes_supp fun a ha => fix a (hp ha)
  have tok : π • p.2 = p.2 := congrArg Prod.snd hp'
  have part : π • (w, p.2) = (w', p.2) := Prod.ext hstate tok
  have cont := perm_det he hs π next
  rw [hd π fix, hreply, part] at cont
  obtain ⟨u, su, du, xu, seq⟩ := synthesize hw hm he hi hs replay run subset_rfl hb
    (show supp (p.1, p.2) ⊆ D from hp) hd cont
  -- The deterministic witness and the replay share one nominal
  -- exit. This suffices for all five open observations.
  have bound := LeRet.of_common_exit hw hm he hi hs h0 hb su det du le.valid'
    (valid_base hw hm hs su du) ⟨B, z, w, ex, rfl⟩ ⟨B', y, w', xu, eq⟩
  exact bind_lower hw hm he hi hs (le.trans bound) hd hv seq

include hw hm he hi hs in
theorem bind_replayable
    (h0 : ∀ a w, M.step a w ≠ some ∅) (replay : Replayable M)
    {Mid : Finset A → Set (Z × Part A W F)}
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    (hc : ValidRuns M sem Mid (fun _ => ∅) D c p) (hu : Pool.DetR M sem D c p)
    (next : ∀ K z r, D ⊆ K → supp z ⊆ K → supp r ⊆ K → (z, r) ∈ Mid K →
      Pool.DetR M sem K (d z) r)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    Pool.DetR M sem D (c.bind d) p := by
  by_cases st : HasStart S Z sem D p
  · obtain ⟨s, b, hb, det, le⟩ := hu
    have sub : D ⊆ D ∪ s := Finset.subset_union_left
    have hd' := hd.mono (Finset.coe_subset.mpr sub)
    apply Pool.DetR.forget (s := s)
    by_cases exit : ∃ B z w, M.Exits b p.1 B z w
    · obtain ⟨K, B, z, w, sub', sep, ex, ok, hz, hr⟩ :=
        admitted_exit hw hm hi hs h0 (st.more s) hb det le (hc.mono sub) exit
      exact bind_of_fresh_exit hw hm he hi hs h0 replay hb det le hd' (hp.trans sub) ex sep
        (next K z _ (sub.trans sub') hz hr ok) (hv.mono sub)
    · exact bind_no_exit hw hm he hi hs hb det le hd' exit (hv.mono sub)
  · exact (Pool.RoR.of_not_hasStart (fun h => st h.cast) hv.sup).detR

end SSA.RunEffects.DetSeq.Proofs
