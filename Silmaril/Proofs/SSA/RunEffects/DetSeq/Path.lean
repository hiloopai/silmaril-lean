module

public import Silmaril.SSA.RunEffects.DetSeq.Defs
public import Silmaril.SSA.RunEffects.DetSeq.Bounds.Thms
public import Silmaril.SSA.RunEffects.Equivariance.Thms

/-!
# Replay one terminating path at a time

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

include hw hm he hi hs in
theorem bind_one
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1})
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    {B K : Finset A} {z : Z} {w : W} (exit : M.Exits b p.1 B z w) (fresh : Disjoint B D)
    (exposes : supp w ⊆ D ∪ supp z)
    (rigid : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → π • z = z → ∀ a ∈ supp z, π a = a)
    (next : Pool.DetR M sem K (d z) (w, p.2)) :
    Pool.DetR M sem D (b.thrF.bind d) p := by
  obtain ⟨s, k₀, hk₀, dk, lk⟩ := next
  -- Reserve the witness's extra names, except those supplied by the reply.
  -- The live private binders must remain fresh for this reservation.
  let F₀ := D ∪ ((K ∪ s) \ supp z)
  have sub : D ⊆ F₀ := Finset.subset_union_left
  have cover : K ∪ s ⊆ F₀ ∪ supp z := by
    intro a ha
    by_cases h : a ∈ supp z
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, h⟩))
  have sep : Disjoint (B ∩ supp (z, w)) F₀ := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hF
    obtain ⟨priv, used⟩ := Finset.mem_inter.mp ha
    have new := Finset.disjoint_left.mp fresh priv
    have hz : a ∈ supp z := by
      rw [supp_prod] at used
      exact (Finset.mem_union.mp used).elim id
        (fun h => (Finset.mem_union.mp (exposes h)).resolve_left new)
    exact (Finset.mem_sdiff.mp ((Finset.mem_union.mp hF).resolve_left new)).2 hz
  obtain ⟨k, hk, atz⟩ := extend_orbit (D := F₀) z k₀ ⊥ (fun π _ => Tree.smul_bot π)
    (fun π fix eq => hk₀ π fun a ha => (Finset.mem_union.mp (cover ha)).elim
      (fix a) (rigid π (fun i hi => fix i (sub hi)) eq a))
  have one := det _ rfl _ _ (SepAlg.join_emp p.1)
  have suppB := hb.mono (Finset.coe_subset.mpr sub)
  apply Pool.DetR.forget (s := (K ∪ s) \ supp z)
  refine bind_uniform hw hm he hi hs suppB det
    (hd.mono (Finset.coe_subset.mpr sub)) hk ?_
  intro L y w' e
  obtain ⟨B', fresh', exit'⟩ := fresh_exit hw hm suppB one.1 e
  have eq : Res.mk (B ∩ supp (z, w)) (z, w) = Res.mk B' (y, w') :=
    (Res.mk_congr (fun _ h => by simp only [Finset.mem_inter, h, and_true])).trans
      ((one.of_exit exit').2 _ ⟨B, z, w, exit, rfl⟩)
  -- There is only one class of outcomes. Align the representatives
  -- without moving the extra names captured by the family.
  obtain ⟨π, moves, fix, _, _⟩ := Res.exists_perm_of_mk_eq eq F₀ sep fresh'
  have hz : π • z = y := congrArg Prod.fst moves
  have hstate : π • w = w' := congrArg Prod.snd moves
  have hp' : π • p = p := smul_eq_of_fixes_supp fun a ha => fix a (sub (hp ha))
  have tok : π • p.2 = p.2 := congrArg Prod.snd hp'
  have part : π • (w, p.2) = (w', p.2) := Prod.ext hstate tok
  have htree : π • k₀ = k y := by rw [← atz, hk π fix z, hz]
  have cont : π • d z = d y := by rw [hd π (fun a ha => fix a (sub ha)) z, hz]
  have dy := Machine.psiDet_smul he π (D := K ∪ s) dk
  rw [htree, hstate] at dy
  have bound := LeRet.perm (lk.mono cover) hw he hs π
  rw [cont, Tree.smul_thrF, htree, part, Finset.map_union, FinPerm.map_eq_of_fixes fix,
    map_supp, hz] at bound
  exact ⟨dy, bound.mono (Finset.union_subset e.subset (supp_subset (Tree.supports_ret_iff.mp (e.supports suppB))))⟩

include hw hm he hi hs in
theorem bind_exposed
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    {Mid : Finset A → Set (Z × Part A W F)}
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    (hc : ValidRuns M sem Mid (fun _ => ∅) D c p) (hu : Pool.DetR M sem D c p)
    (next : ∀ K z r, D ⊆ K → supp z ⊆ K → supp r ⊆ K → (z, r) ∈ Mid K →
      Pool.DetR M sem K (d z) r)
    (exposes : ∀ K z w, D ⊆ K → (z, (w, p.2)) ∈ Mid K → supp w ⊆ D ∪ supp z)
    (rigid : ∀ K z w, D ⊆ K → (z, (w, p.2)) ∈ Mid K →
      ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → π • z = z → ∀ a ∈ supp z, π a = a)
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
      have sk := sub.trans sub'
      apply bind_lower hw hm he hi hs le hd' (hv.mono sub)
      refine bind_one hw hm he hi hs hb det hd' (hp.trans sub) ex sep ?_ ?_
        (next K z _ sk hz hr ok)
      · exact (exposes K z w sk ok).trans (Finset.union_subset_union sub subset_rfl)
      · exact fun π fix => rigid K z w sk ok π fun a ha => fix a (sub ha)
    · exact bind_no_exit hw hm he hi hs hb det le hd' exit (hv.mono sub)
  · exact (Pool.RoR.of_not_hasStart (fun h => st h.cast) hv.sup).detR

private theorem reserve {K : Finset A} (h : Pool.DetR M sem D c p) : Pool.DetR M sem K c p :=
  Pool.DetR.forget (s := D) (h.mono Finset.subset_union_right)

include hw hm he hi hs in
private theorem prepend
    {a : S.Act} {x : S.R a} {B N : Finset A} {w₁ w₂ : W} {z : Z}
    (hp : supp p ⊆ D) (ha : supp a ⊆ D) (step : M.ActStep a p.1 B x w₁) (fresh : Disjoint B D)
    (det : M.Det (Tree.op a) {p.1}) (exposes : supp w₁ ⊆ D ∪ supp x)
    (rigid : ∀ π : FinPerm A, (∀ i ∈ D, π i = i) → π • x = x → ∀ i ∈ supp x, π i = i)
    (hb : Supports (↑(D ∪ supp x) : Set A) b) (db : M.Det b {w₁}) (exit : M.Exits b w₁ N z w₂)
    (hd : FunSupports (↑D : Set A) d)
    (next : Pool.DetR M sem (D ∪ supp x) (b.thrF.bind d) (w₁, p.2)) :
    ∃ u : Tree S.R Z, Supports (↑D : Set A) u ∧ M.Det u {p.1} ∧
      M.Exits u p.1 (B ∪ N) z w₂ ∧ Pool.DetR M sem D (u.thrF.bind d) p := by
  obtain ⟨k, hk, eq⟩ := extend_orbit (D := D) x b ⊥ (fun π _ => Tree.smul_bot π)
    (fun π fix e => hb π fun i hi => (Finset.mem_union.mp hi).elim (fix i) (rigid π fix e i))
  have hsup := Tree.supports_op ((supp_supports a).mono (Finset.coe_subset.mpr ha))
  have comb := Tree.supports_bind hsup hk
  rw [Set.union_self] at comb
  obtain ⟨O, enabled, mem, sub, sep⟩ := step
  have opExit := Machine.exits_op_iff.mpr ⟨O, enabled, mem, sub, fresh.mono_right ha, sep⟩
  have one := det _ rfl _ _ (SepAlg.join_emp p.1)
  refine ⟨(Tree.op a).bind k, comb, ?_, ?_, ?_⟩
  · apply Machine.psiDet_bind he hi hw hm hsup hk det
    intro K y v run
    obtain ⟨B', fresh', ex⟩ := fresh_exit hw hm hsup one.1 run
    obtain ⟨π, moves, fix, _, _⟩ := Res.exists_perm_of_mk_eq
      ((one.of_exit ex).2 _ ⟨B, x, w₁, opExit, rfl⟩) D fresh fresh'
    have hreply : π • x = y := congrArg Prod.fst moves
    have state : π • w₁ = v := congrArg Prod.snd moves
    have dv := Machine.psiDet_smul he π (D := D) db
    rw [← eq, hk π fix x, hreply, state] at dv
    exact dv
  · refine Machine.Exits.step ?_ exit
    exact ⟨a, k, O, x, (Tree.node_eq_bind a k).symm, enabled, mem, sub, ⟨D, comb, fresh⟩, sep, eq.symm⟩
  · rw [Tree.thrF_bind, Tree.bind_assoc]
    let g : S.R a → Tree (thrSigF A F S).R Y := fun y => (k y).thrF.bind d
    have hg : FunSupports (↑D : Set A) g := by
      intro π fix y
      dsimp only [g]
      rw [Tree.smul_bind, Tree.smul_thrF, hk π fix]
      congr 1
      funext i
      rw [hd π fix, smul_inv_smul]
    exact bind_one hw hm he hi hs hsup det hg hp opExit fresh exposes rigid
      (show Pool.DetR M sem (D ∪ supp x) (g x) (w₁, p.2) from by unfold g; rwa [eq])

include hw hm he hi hs in
theorem synthesize (replay : Replayable M)
    {J B K : Finset A} {t : Tree S.R Z} {z : Z} {w v : W} {τ : Tok A F}
    (run : M.ExitsAv J t w B z v) (small : D ⊆ J)
    (suppT : Supports (↑D : Set A) t) (hp : supp (w, τ) ⊆ D)
    (hd : FunSupports (↑D : Set A) d) (next : Pool.DetR M sem K (d z) (v, τ)) :
    ∃ u : Tree S.R Z, Supports (↑D : Set A) u ∧ M.Det u {w} ∧ M.Exits u w B z v ∧
      Pool.DetR M sem D (u.thrF.bind d) (w, τ) := by
  -- J may record every name shown so far. Only D is available to
  -- the synthesized tree. Extend D by the current reply, never by
  -- a private name arbitrarily captured by the continuation.
  induction run generalizing D with
  | ret J z w =>
    refine ⟨Tree.ret z, suppT, Machine.psiDet_ret (D := D) _ _, .ret z w, ?_⟩
    rw [Tree.thrF_ret, Tree.ret_bind]
    exact reserve next
  | @step J t t₁ w w₁ w₂ B N B' z step disj _ ih =>
    obtain ⟨a, κ, O, x, eq, e, mem, sub, _, sep, eq', rfl⟩ := step
    rw [eq] at suppT
    have ha := supp_subset (Tree.supports_node_act suppT)
    have hb : Supports (↑(D ∪ supp x) : Set A) t₁ := eq'.symm ▸ Tree.supports_node_sub suppT x
    have step : M.ActStep a w B x w₁ := ⟨O, e, mem, sub, sep⟩
    have fresh := disj.mono_right small
    have subD : D ⊆ J ∪ supp w ∪ supp (x, w₁) :=
      (small.trans Finset.subset_union_left).trans Finset.subset_union_left
    have hpt := hp
    rw [supp_prod, Finset.union_subset_iff] at hpt
    rcases replay D a w B x w₁ ha hpt.1 fresh step with ⟨rfl, same, subx⟩ | ⟨det, exposes, rigid⟩
    · subst w₁
      rw [Finset.empty_union]
      exact ih subD (hb.mono (Finset.coe_subset.mpr (Finset.union_subset subset_rfl subx))) hp hd next
    · have hx : supp x ⊆ J ∪ supp w ∪ supp (x, w₁) := by
        rw [supp_prod]
        exact Finset.subset_union_left.trans Finset.subset_union_right
      have hp₁ : supp (w₁, τ) ⊆ D ∪ supp x := by
        rw [supp_prod]
        exact Finset.union_subset exposes (hpt.2.trans Finset.subset_union_left)
      obtain ⟨u, hu, du, ex, seq⟩ := ih (Finset.union_subset subD hx) hb hp₁
        (hd.mono (Finset.coe_subset.mpr Finset.subset_union_left)) next
      exact prepend hw hm he hi hs (p := (w, τ)) hp ha step fresh det exposes rigid hu du ex hd seq

end SSA.RunEffects.DetSeq.Proofs
