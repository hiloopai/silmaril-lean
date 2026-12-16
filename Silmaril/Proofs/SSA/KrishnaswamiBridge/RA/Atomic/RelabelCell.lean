module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelCell.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelCell.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section Lift

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W C : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type}

theorem proof_supp_liftPart (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) (liftPart C p) = supp p := by
  have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
  rw [e]
  show supp (𝔸 := 𝔸) (((p.1, emp), p.2) : (W × C) × Tok 𝔸 Fml) = _
  rw [supp_prod, supp_pad]

theorem proof_rPrecise_liftSem {semR : RSem 𝔸 W Fml} {P : Fml} :
    RPrecise (liftSem C semR) P ↔ RPrecise semR P := by
  constructor
  · rintro h V z p p' hp hp' ⟨r, hr⟩ ⟨r', hr'⟩
    exact congrArg dropPart (h V (liftPart C z) (liftPart C p) (liftPart C p') ⟨rfl, hp⟩
      ⟨rfl, hp'⟩ ⟨liftPart C r, join_liftPart.2 hr⟩ ⟨liftPart C r', join_liftPart.2 hr'⟩)
  · rintro h V z p p' hp hp' ⟨r, hr⟩ ⟨r', hr'⟩
    obtain ⟨p₀, rfl, hp₀⟩ := mem_liftSem hp
    obtain ⟨p₀', rfl, hp₀'⟩ := mem_liftSem hp'
    exact congrArg (liftPart C) (h V (dropPart z) p₀ p₀' hp₀ hp₀'
      ⟨dropPart r, ⟨hr.1.1, hr.2⟩⟩ ⟨dropPart r', ⟨hr'.1.1, hr'.2⟩⟩)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_liftPostQ_empty :
    liftPostQ C (fun _ => (∅ : Set (X × RA.View 𝔸 × Part 𝔸 W Fml))) = fun _ => ∅ :=
  funext fun _ => Set.eq_empty_iff_forall_notMem.2 fun _ h => h.2

end Lift

section Passive

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {W C : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]
  {M : Machine 𝔸 (S.withView 𝔸) W} {Fml : Type} [Nominal 𝔸 Fml] {semR : RSem 𝔸 W Fml} {X : Type}
  [Nominal 𝔸 X] {Q : RPostQ 𝔸 W Fml X} {Sp : RPostS 𝔸 W Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- The names of an exit with the unit beside the state. -/
private theorem supp_exit_pad {B : Type} [Nominal 𝔸 B] (b : B) (V' : RA.View 𝔸) (m' : W) :
    supp (𝔸 := 𝔸) (((b, V'), ((m', emp) : W × C)) : (B × RA.View 𝔸) × (W × C)) =
      supp (𝔸 := 𝔸) (((b, V'), m') : (B × RA.View 𝔸) × W) := by
  rw [supp_prod, supp_prod (b, V') m', supp_pad]

/-- The names of the state have those of its first component. -/
private theorem names_sub {B : Type} [Nominal 𝔸 B] (m m' : W × C) (b : B) (V' : RA.View 𝔸) :
    D ∪ supp (𝔸 := 𝔸) m.1 ∪ supp (𝔸 := 𝔸) (((b, V'), m'.1) : (B × RA.View 𝔸) × W) ⊆
      D ∪ supp (𝔸 := 𝔸) m ∪ supp (𝔸 := 𝔸) (((b, V'), m') : (B × RA.View 𝔸) × (W × C)) := by
  have e1 : supp (𝔸 := 𝔸) m = supp m.1 ∪ supp m.2 := supp_prod m.1 m.2
  have e2 : supp (𝔸 := 𝔸) m' = supp m'.1 ∪ supp m'.2 := supp_prod m'.1 m'.2
  rw [supp_prod (b, V') m', supp_prod (b, V') m'.1, e1, e2]
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

theorem RSafeD.proof_of_passive
    (hs : RSafeD (M.passive C) (liftSem C semR) (liftPostQ C Q) (liftPostS C Sp) D V c
      (liftPart C p)) : RSafeD M semR Q Sp D V c p := by
  refine RSafeD.coind (R := fun Q Sp D V c p => RSafeD (M.passive C) (liftSem C semR)
    (liftPostQ C Q) (liftPostS C Sp) D V c (liftPart C p)) ?_ hs
  intro Q Sp D V c p hs
  have hF := hs.unfold
  exact
    { sup := hF.sup
      view := hF.view
      ret := fun x e => (hF.ret x e).2
      stop := fun κ e => (hF.stop κ e).2
      base := fun k v κ e g m hj => by
        obtain ⟨hnf, hst⟩ := hF.base k v κ e (g, emp) (m, emp) ⟨hj, join_emp emp⟩
        refine ⟨(Machine.passive_step_ne_none M _ (m, emp)).1 hnf, fun B b V' m' hstep hd => ?_⟩
        obtain ⟨⟨p'w, p'c⟩, hj', hr⟩ := hst B b V' (m', emp)
          (Machine.ActStep.passive hstep emp
            (by rw [supp_emp]; exact Finset.disjoint_empty_right B)) hd
        obtain rfl : p'c = emp := join_cancel hj'.2 (join_emp emp)
        refine ⟨p'w, hj'.1, ?_⟩
        rw [supp_pad, supp_exit_pad] at hr
        exact hr
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
        obtain ⟨pc₀, rfl, hpc₀⟩ := mem_liftSem hpc
        obtain ⟨pp₀, rfl, hj₀⟩ := join_lift_left hj
        refine ⟨proof_rPrecise_liftSem.1 hP, pc₀, pp₀, hpc₀, hj₀, fun a ha =>
          ⟨?_, fun pp' hpp => (h a ha).2 (liftPart C pp') (join_liftPart.2 hpp)⟩⟩
        show RSafeD (M.passive C) (liftSem C semR) (liftPostQ C fun _ => ∅)
          (liftPostS C (stopPost semR Qf)) (insert a D) V _ (liftPart C pc₀)
        rw [proof_liftPostQ_empty]
        exact (h a ha).1
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        obtain ⟨p₀', rfl, hj₀⟩ := join_lift_right (b := hdl W a Qf) hj
        refine ⟨Qf, p₀', hj₀, fun Va pq hpq p' hp' => ?_⟩
        have h' := h Va (liftPart C pq) ⟨rfl, hpq⟩ (liftPart C p') (join_liftPart.2 hp')
        rwa [proof_supp_liftPart] at h'
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        obtain ⟨p₀', rfl, hj₀⟩ := join_lift_right (b := hdl W a Qf) hj
        exact ⟨Qf, p₀', hj₀, fun Va pq hpq =>
          congrArg dropPart (he Va (liftPart C pq) ⟨rfl, hpq⟩), h⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
        obtain ⟨pR₀, rfl, hm₀⟩ := mem_liftSem hm
        obtain ⟨p₀', rfl, hj₀⟩ := join_lift_left hj
        exact ⟨proof_rPrecise_liftSem.1 hP, pR₀, p₀', hm₀, hj₀, fun ℓ hl p' hp' =>
          h ℓ hl (liftPart C p') (join_liftPart.2 hp')⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        obtain ⟨p₀', rfl, hj₀⟩ := join_lift_right (b := SSA.cell W ℓ cl) hj
        refine ⟨cl, p₀', hh, hj₀, fun Vl pR hpR p₁ p' h1 h2 => ?_⟩
        have h' := h Vl (liftPart C pR) ⟨rfl, hpR⟩ (liftPart C p₁) (liftPart C p')
          (join_liftPart.2 h1) (join_liftPart.2 h2)
        rwa [proof_supp_liftPart] at h'
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        obtain ⟨p₀', rfl, hj₀⟩ := join_lift_right (b := SSA.cell W ℓ cl) hj
        obtain ⟨pR₀, rfl, hm₀⟩ := mem_liftSem hm
        obtain ⟨p₁', rfl, hj₁⟩ := join_lift_left hj'
        exact ⟨cl, p₀', pR₀, p₁', hh, proof_rPrecise_liftSem.1 hpr, hj₀, hm₀, hj₁, fun p' hp' =>
          h (liftPart C p') (join_liftPart.2 hp')⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        obtain ⟨p₀', rfl, hj₀⟩ := join_lift_right (b := SSA.cell W ℓ (LCell.full false Rf)) hj
        refine ⟨Rf, p₀', hj₀, fun Vl pR hpR p' hp' => ?_⟩
        have h' := h Vl (liftPart C pR) ⟨rfl, hpR⟩ (liftPart C p') (join_liftPart.2 hp')
        rwa [proof_supp_liftPart] at h' }

theorem RSafeD.proof_passive (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (hs : RSafeD M semR Q Sp D V c p) :
    RSafeD (M.passive C) (liftSem C semR) (liftPostQ C Q) (liftPostS C Sp) D V c
      (liftPart C p) := by
  refine RSafeD.coind (R := fun Q' Sp' D V c p' => ∃ (Q : RPostQ 𝔸 W Fml X)
      (Sp : RPostS 𝔸 W Fml) (p : Part 𝔸 W Fml), (∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) ∧
      (∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) ∧ Q' = liftPostQ C Q ∧ Sp' = liftPostS C Sp ∧
      p' = liftPart C p ∧ RSafeD M semR Q Sp D V c p) ?_ ⟨Q, Sp, p, hQ, hSp, rfl, rfl, rfl, hs⟩
  rintro _ _ D V c _ ⟨Q, Sp, p, hQ, hSp, rfl, rfl, rfl, hs⟩
  have hF := hs.unfold
  have keep : ∀ {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml}, RSafeD M semR Q Sp D V c p →
      ∃ (Q₁ : RPostQ 𝔸 W Fml X) (Sp₁ : RPostS 𝔸 W Fml) (p₁ : Part 𝔸 W Fml),
        (∀ D₁ D₂, D₁ ⊆ D₂ → Q₁ D₁ ⊆ Q₁ D₂) ∧ (∀ D₁ D₂, D₁ ⊆ D₂ → Sp₁ D₁ ⊆ Sp₁ D₂) ∧
        liftPostQ C Q = liftPostQ C Q₁ ∧ liftPostS C Sp = liftPostS C Sp₁ ∧
        liftPart C p = liftPart C p₁ ∧ RSafeD M semR Q₁ Sp₁ D V c p₁ :=
    fun h => ⟨Q, Sp, _, hQ, hSp, rfl, rfl, rfl, h⟩
  exact
    { sup := hF.sup
      view := hF.view
      ret := fun x e => ⟨rfl, hF.ret x e⟩
      stop := fun κ e => ⟨rfl, hF.stop κ e⟩
      base := fun k v κ e g m hj => by
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g.1 m.1 hj.1
        refine ⟨(Machine.passive_step_ne_none M _ m).2 hnf, fun B b V' m' hstep hd => ?_⟩
        obtain ⟨hc, hstep'⟩ := Machine.ActStep.of_passive (w := m.1) (c := m.2) (w' := m'.1)
          (c' := m'.2) hstep
        obtain ⟨p'w, hj', hr⟩ := hst B b V' m'.1 hstep' hd
        refine ⟨(p'w, emp), ⟨hj', ?_⟩, keep (hr.weaken (names_sub m m' b V') hQ hSp)⟩
        show Join emp g.2 m'.2
        rw [hc]
        exact hj.2
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
        refine ⟨proof_rPrecise_liftSem.2 hP, liftPart C pc, liftPart C pp, ⟨rfl, hpc⟩,
          join_liftPart.2 hj, fun a ha => ⟨?_, fun pp' hpp => ?_⟩⟩
        · exact ⟨fun _ => ∅, stopPost semR Qf, pc, fun _ _ _ => subset_rfl,
            fun _ _ _ => subset_rfl, proof_liftPostQ_empty.symm, rfl, rfl, (h a ha).1⟩
        · obtain ⟨pp₀, rfl, hpp₀⟩ := join_lift_lift (b := hdl W a Qf) hpp
          exact keep ((h a ha).2 pp₀ hpp₀)
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        refine ⟨Qf, liftPart C p₀, join_liftPart.2 hj, fun Va pq hpq p' hp' => ?_⟩
        obtain ⟨pq₀, rfl, hpq₀⟩ := mem_liftSem hpq
        obtain ⟨p'₀, rfl, hp'₀⟩ := join_lift_lift hp'
        rw [proof_supp_liftPart]
        exact keep (h Va pq₀ hpq₀ p'₀ hp'₀)
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        refine ⟨Qf, liftPart C p₀, join_liftPart.2 hj, fun Va pq hpq => ?_, keep h⟩
        obtain ⟨pq₀, rfl, hpq₀⟩ := mem_liftSem hpq
        exact congrArg (liftPart C) (he Va pq₀ hpq₀)
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
        refine ⟨proof_rPrecise_liftSem.2 hP, liftPart C pR, liftPart C p₀, ⟨rfl, hm⟩,
          join_liftPart.2 hj, fun ℓ hl p' hp' => ?_⟩
        obtain ⟨p'₀, rfl, hp'₀⟩ := join_lift_lift (b := SSA.cell W ℓ (LCell.full false Rf)) hp'
        exact keep (h ℓ hl p'₀ hp'₀)
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        refine ⟨cl, liftPart C p₀, hh, join_liftPart.2 hj, fun Vl pR hpR p₁ p' h1 h2 => ?_⟩
        obtain ⟨pR₀, rfl, hpR₀⟩ := mem_liftSem hpR
        obtain ⟨p₁₀, rfl, h1₀⟩ := join_lift_lift (b := SSA.cell W ℓ (cl.setHeld true)) h1
        obtain ⟨p'₀, rfl, h2₀⟩ := join_lift_lift h2
        rw [proof_supp_liftPart]
        exact keep (h Vl pR₀ hpR₀ p₁₀ p'₀ h1₀ h2₀)
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        refine ⟨cl, liftPart C p₀, liftPart C pR, liftPart C p₁, hh, proof_rPrecise_liftSem.2 hpr,
          join_liftPart.2 hj, ⟨rfl, hm⟩, join_liftPart.2 hj', fun p' hp' => ?_⟩
        obtain ⟨p'₀, rfl, hp'₀⟩ := join_lift_lift (b := SSA.cell W ℓ (cl.setHeld false)) hp'
        exact keep (h p'₀ hp'₀)
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        refine ⟨Rf, liftPart C p₀, join_liftPart.2 hj, fun Vl pR hpR p' hp' => ?_⟩
        obtain ⟨pR₀, rfl, hpR₀⟩ := mem_liftSem hpR
        obtain ⟨p'₀, rfl, hp'₀⟩ := join_lift_lift hp'
        rw [proof_supp_liftPart]
        exact keep (h Vl pR₀ hpR₀ p'₀ hp'₀) }

end Passive

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {X : Type}

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_noAt_inStage (c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) : NoAt (inStage c) := by
  refine ⟨fun t => ∃ c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X, t = inStage c, ⟨c, rfl⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
  · have e0 : inStage (⊥ : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) = ⊥ := Tree.relabel_bot _ _
    rw [e0]
    exact ⟨noAt_bot.root, fun a κ e => (Tree.bot_ne_node _ κ e).elim⟩
  · have e0 : inStage (Tree.ret x : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) = Tree.ret x :=
      Tree.relabel_ret _ _ x
    rw [e0]
    exact ⟨(noAt_ret x).root, fun a κ e => (Tree.ret_ne_node _ _ κ e).elim⟩
  · have e0 := Tree.relabel_act (inclA 𝔸) inclA_retBij k v κ
    refine ⟨fun ⟨k', v', κ', e⟩ => ?_, fun a κ' e r => ?_⟩
    · have hk := Tree.node_kind_eq (e0.symm.trans e)
      cases hk
    · have e' := e0.symm.trans e
      have ha := Tree.node_act_inj e'
      cases ha
      obtain rfl := Tree.node_inj e'
      exact ⟨κ r, rfl⟩
  · have e0 := Tree.relabel_thr (inclA 𝔸) inclA_retBij k v κ
    refine ⟨fun ⟨k', v', κ', e⟩ => ?_, fun a κ' e r => ?_⟩
    · have hk := Tree.node_kind_eq (e0.symm.trans e)
      cases hk
    · have e' := e0.symm.trans e
      have ha := Tree.node_act_inj e'
      cases ha
      obtain rfl := Tree.node_inj e'
      exact ⟨κ r, rfl⟩

variable (𝔸 Fam) in
theorem proof_restrict_machC :
    (machC 𝔸 Fam).restrict (incl 𝔸) = (RAV.mach 𝔸).passive (FMap 𝔸 (ACell Fam)) := by
  show (⟨_⟩ : Machine 𝔸 (RAV.asig 𝔸) (CMem 𝔸 Fam)) = ⟨_⟩
  congr 1
  funext a m
  obtain ⟨k, arg⟩ := a
  have hid : ∀ o, Res.map (Machine.backOut (W := CMem 𝔸 Fam) (incl 𝔸) k)
      (Machine.backOut_smul (incl 𝔸) k) o = o := fun o => by
    induction o using Res.ind with
    | h B x => rfl
  have himg : ∀ O : Set (Res 𝔸 (((RAV.asig 𝔸).Ret k) × CMem 𝔸 Fam)),
      Res.map (Machine.backOut (W := CMem 𝔸 Fam) (incl 𝔸) k)
        (Machine.backOut_smul (incl 𝔸) k) '' O = O := fun O => by
    ext o
    constructor
    · rintro ⟨o', ho', rfl⟩
      rw [hid]
      exact ho'
    · exact fun ho => ⟨o, ho, hid o⟩
  show ((RAV.step k arg m.1).map (Machine.besideOut m.2)).map
      (fun O => Res.map (Machine.backOut (W := CMem 𝔸 Fam) (incl 𝔸) k)
        (Machine.backOut_smul (incl 𝔸) k) '' O) =
    (RAV.step k arg m.1).map (Machine.besideOut m.2)
  cases RAV.step k arg m.1 with
  | none => rfl
  | some O =>
    show some _ = some _
    congr 1
    exact himg _

end Atomic

end RAV

end SSA
