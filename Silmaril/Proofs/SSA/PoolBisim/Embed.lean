module

public import Silmaril.Proofs.SSA.PoolBisim.Window
public import Silmaril.Proofs.SSA.PoolBisim.Frame

/-!
# Reconstructing pool steps from a first-segment run in the passive environment

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}
  {t : 𝔸}

omit [MulAction (FinPerm 𝔸) E.Q] in
private theorem Ready.baseOK {x : RPos S E} (hr : Ready M sem E t x)
    {g : Part 𝔸 W Fml} {B N : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hs : Step M sem x.2.1 g t B N σ) (hk : Supports (↑x.1 : Set 𝔸) x.2.1)
    (hd : Disjoint B x.1) : BaseOK M x.2.1 t := by
  intro k v κ p ht
  rcases hr with hall | ⟨c, p₀, h₀, hs⟩
  · exact LocalEnabled.baseOK hall hs hk hd _ _ _ _ ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h₀.symm.trans ht))
  exact (hs.unfold.base _ _ _ rfl emp _ (join_emp _)).1

omit [MulAction (FinPerm 𝔸) E.Q] in
private theorem Ready.kept {x y : RPos S E} (hr : Ready M sem E t x)
    (hd : x.1 ⊆ y.1) (ht : y.2.1.pool.val t = x.2.1.pool.val t) : Ready M sem E t y := by
  rcases hr with hall | ⟨c, p, hv, hs⟩
  · exact Or.inl hall
  · exact Or.inr ⟨c, p, ht.trans hv, hs.weaken hd (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)⟩

/-- A machine step of the first segment is a genuine pool step. Local safety
or the local enabling property supplies the guard on the acting thread. -/
private theorem embed_step (law : Laws M sem E F K)
    {x : RPos S E} {y y' : APos M sem E F K t} (hf : Focus M sem E F K t x y)
    (hr : Ready M sem E t x) (hs : (M.asys (side M sem E F K t)).step y y') :
    ∃ x', (small M sem E F K t).step x x' ∧ Focus M sem E F K t x' y' ∧ Ready M sem E t x' := by
  obtain ⟨D, σ, q, n⟩ := x
  obtain ⟨Da, c₀, h, d⟩ := y
  obtain ⟨D', c₁, h', d'⟩ := y'
  obtain ⟨⟨hK, hk⟩, heq, c, k, z, ht, hc, hd, hf, -⟩ := hf
  change Da = D at heq
  change c₀ = Tree.cut c at hc
  change d = Desk.mk (σ.hole t k) q n z at hd
  subst Da c₀ d
  change σ.pool.val t = some (c, (h, k)) at ht
  change Known E D σ q at hk
  change FitsAt sem (σ.hole t k) (E.part q) z at hf
  obtain ⟨w, B, w', hj, hst, hj', hdB, rfl, rfl⟩ := (Machine.asys_step_iff (M := M)).1 hs
  change Join h z.1 w at hj
  change Join h' z.1 w' at hj'
  have hfit := hf.fill ht hj
  have hne : ¬ σ.AtEnd t := by
    rintro ⟨c₂, _, _, ht₂, he⟩
    obtain rfl := (Prod.mk.inj (Option.some.inj (ht.symm.trans ht₂))).1
    rw [he] at hst
    exact M.not_step_ret hst
  obtain ⟨e, he, he₁, he₂⟩ := hf.hole_frame (FMap.mem_dom_of_eq_some ht)
  rcases Tree.thr_cases c with rfl | ⟨a, rfl⟩ | ⟨k₀, v, κ, rfl⟩ | ⟨k₀, v, κ, rfl⟩
  · rw [Tree.cut_bot] at hst
    exact (M.not_step_bot hst).elim
  · exact (hne ⟨_, _, _, ht, Tree.cut_ret _⟩).elim
  · rw [Tree.cut_node] at hst
    obtain ⟨b, hact, -, rfl⟩ := Machine.step_node_iff.1 hst
    have step : Step M sem σ (E.part q) t B (supp w ∪ supp (b, w'))
        (σ.setThr t (κ b) (h', k)) :=
      Step.base (z := (w, z.2)) (p := (h, k)) ht he ⟨he₁ ▸ hj, he₂⟩ hact (he₁ ▸ hj')
    have turn : Turn M sem E F K σ q n t B (σ.setThr t (κ b) (h', k)) n :=
      .base hne (hr.baseOK step hk.pool hdB) step
    have ht' : (σ.setThr t (κ b) (h', k)).pool.val t = some (κ b, (h', k)) :=
      FMap.val_insert_self _ _ _
    refine ⟨(D ∪ B, σ.setThr t (κ b) (h', k), q, n), ⟨⟨B, ⟨_, hfit⟩, hdB, turn, rfl, rfl⟩, hne⟩,
      ⟨⟨hK.trans Finset.subset_union_left, turn.known law hK hk ⟨_, hfit⟩⟩, rfl,
        κ b, k, z, ht', rfl, ?_, ?_, w', hj'⟩, ?_⟩
    · rw [Cfg.hole_setThr]
    · rw [Cfg.hole_setThr]
      exact hf
    rcases hr with hall | ⟨c, p, hval, hsafe⟩
    · exact Or.inl hall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hval.symm.trans ht))
    obtain ⟨h'', hjoin, hs'⟩ := (hsafe.unfold.base k₀ v κ rfl _ _ hj).2 B b w' hact hdB
    have hc := join_cancel hjoin hj'
    subst h''
    have hsub : D ∪ supp w ∪ supp (b, w') ⊆ D ∪ B := by
      rw [Finset.union_assoc]
      exact Finset.union_subset Finset.subset_union_left
        (learns_subset law.invent step hk.pool hfit (hk.supp_whole hfit))
    exact Or.inr ⟨κ b, (h', k), ht',
      hs'.weaken hsub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)⟩
  · exact (hne ⟨_, _, _, ht, Tree.cut_thr k₀ v κ⟩).elim

/-- A passive move does not alter the hole. Fill it on both sides of
the move to recover a transition of the full pool. -/
private theorem embed_move (law : Laws M sem E F K)
    {x : RPos S E} {y y' : APos M sem E F K t} {a : Bool}
    (hf : Focus M sem E F K t x y) (hr : Ready M sem E t x)
    (hm : (M.asys (side M sem E F K t)).move y a y') :
    ∃ x', (small M sem E F K t).move x a x' ∧ Focus M sem E F K t x' y' ∧ Ready M sem E t x' := by
  obtain ⟨D, σ, q, n⟩ := x
  obtain ⟨Da, c₀, h, d⟩ := y
  obtain ⟨D', c₁, h', τ, q', n', z'⟩ := y'
  obtain ⟨⟨hK, hk⟩, heq, c, k, z, ht, hc, hd, hf, w, hj⟩ := hf
  change Da = D at heq
  change c₀ = Tree.cut c at hc
  change d = Desk.mk (σ.hole t k) q n z at hd
  subst Da c₀ d
  change σ.pool.val t = some (c, (h, k)) at ht
  change Known E D σ q at hk
  change FitsAt sem (σ.hole t k) (E.part q) z at hf
  change Join h z.1 w at hj
  obtain ⟨A, w', ⟨-, hf', move⟩, hj', hdA, -, hD', hc', hh'⟩ :=
    (Machine.asys_move_iff (M := M)).1 hm
  subst D' c₁ h'
  change Join h z'.1 w' at hj'
  change FitsAt sem τ (E.part q') z' at hf'
  have holeVal := Cfg.hole_val σ t k
  have hval : τ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), ((emp : W), k)) := by
    rcases move with ⟨s, hne, tr, -⟩ | ⟨_, _, _, mv, -⟩
    · have htD := (Cfg.supports_thr hk.pool ht).1
      exact (tr.other hne (fun h => Finset.disjoint_left.1 hdA h htD)).trans holeVal
    · exact (congrArg (fun p => p.val t) mv.pool_eq).trans holeVal
  let σ' := τ.setThr t c (h, k)
  have ht' : σ'.pool.val t = some (c, (h, k)) :=
    FMap.val_insert_self _ _ _
  have hole' : σ'.hole t k = τ := by
    rw [show σ' = τ.setThr t c (h, k) from rfl, Cfg.hole_setThr, Cfg.hole, Cfg.setThr_self hval]
  have hfit := hf.fill ht hj
  have hfit' : Fits sem σ' (E.part q') := ⟨_, FitsAt.fill (hole'.symm ▸ hf') ht' hj'⟩
  have hm' : (small M sem E F K t).move (D, σ, q, n) a (D ∪ A, σ', q', n') ∧
      Known E (D ∪ A) σ' q' := by
    rcases move with ⟨s, hne, tr, eq, mark⟩ | ⟨N, l, hmE, mv, budget⟩
    · change q' = q at eq
      subst q'
      change Turn M sem E F K (σ.hole t k) q n s A τ n' at tr
      have hσ : Supports (↑D : Set 𝔸) (σ.hole t k) :=
        fun π hπ => congrArg Prod.fst (hk.seg_state ht hf π hπ)
      have htr := tr.changeOther law hne holeVal hσ hdA ((Cfg.fill_hole ht).symm ▸ hfit)
        (hdA.mono_right (hk.supp_whole hfit)) hfit'
      rw [Cfg.fill_hole ht] at htr
      exact ⟨Or.inl ⟨⟨s, hne, A, ⟨_, hfit⟩, hdA, htr, rfl, rfl⟩, mark⟩,
        htr.known law hK hk ⟨_, hfit⟩⟩
    · change Move sem (σ.hole t k) (E.part q) l τ (E.part q') at mv
      have hmv := mv.setThr (FMap.mem_dom_of_eq_some holeVal) c (h, k)
      rw [Cfg.fill_hole ht] at hmv
      exact ⟨Or.inr ⟨A, N, l, ⟨_, hfit⟩, hdA, hmE, hmv, hfit', budget, rfl⟩, hk.made hmE hmv⟩
  refine ⟨(D ∪ A, σ', q', n'), hm'.1, ⟨⟨hK.trans Finset.subset_union_left, hm'.2⟩, rfl,
    c, k, z', ht', rfl, ?_, ?_, w', hj'⟩, hr.kept Finset.subset_union_left (ht'.trans ht.symm)⟩
  · rw [hole']
  · rw [hole']
    exact hf'

/-- Every run of a first segment beside the other threads lifts to the
pool while the distinguished thread is ready. -/
theorem embed (law : Laws M sem E F K) :
    Sys.Sim (M.asys (X := Tree.End 𝔸 Fml S X) (side M sem E F K t)) (small M sem E F K t)
      (fun y x => Focus M sem E F K t x y ∧ Ready M sem E t x) where
  step _ _ _ h hs := embed_step law h.1 h.2 hs
  move _ _ a _ h hm := by
    obtain ⟨x', hm', hr⟩ := embed_move law h.1 h.2 hm
    exact ⟨a, x', hm', id, hr⟩
  bot _ _ h hb := by
    obtain ⟨-, -, _, _, _, ht, he, -⟩ := h.1
    rw [Tree.cut_eq_bot (he.symm.trans hb)] at ht
    exact ⟨_, ht⟩

end SSA.PoolBisim.Proofs
