module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidLe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidLe.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [Nominal 𝔸 X]

section Take

variable {E : Env 𝔸 W Fml X}

theorem Env.Named.proof_take [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.take.Named G where
  part π hπ x := by
    cases x with
    | run q => exact hN.part π hπ q
    | took g l => rfl
  move π hπ x B N l acc x' hm := by
    rcases hm with ⟨q, q', rfl, rfl, hm⟩ |
      ⟨q, g', t, y, r, o, p', rfl, rfl, rfl, rfl, rfl, rfl, hr, hg⟩
    · exact Or.inl ⟨π • q, π • q', rfl, rfl, hN.move π hπ _ _ _ _ _ _ hm⟩
    · refine Or.inr ⟨π • q, π • g', π t, π • y, π • r, π • o, π • p', rfl, rfl, rfl,
        Finset.map_empty _, Finset.map_empty _, rfl, ?_, ?_⟩
      · have h1 := NomSepAlg.join_smul π hr
        rwa [smul_optTok] at h1
      · have h1 := NomSepAlg.join_smul π hg
        rwa [← hN.part π hπ q] at h1
  known x B N l acc x' hm := by
    rcases hm with ⟨q, q', rfl, rfl, hm⟩ |
      ⟨q, g', t, y, r, o, p', rfl, rfl, rfl, rfl, rfl, rfl, hr, hg⟩
    · exact hN.known _ _ _ _ _ _ hm
    · exact Finset.Subset.refl _
  made s x B N l acc x' hGs hx hm := by
    rcases hm with ⟨q, q', rfl, rfl, hm⟩ |
      ⟨q, g', t, y, r, o, p', rfl, rfl, rfl, rfl, rfl, rfl, hr, hg⟩
    · obtain ⟨h1, h2⟩ := hN.made s q B N l acc q' hGs
        (fun π hπ => TakeQ.run.inj (hx π hπ)) hm
      exact ⟨fun π hπ => congrArg TakeQ.run (h1 π hπ), h2⟩
    · have hq : Supports (↑s : Set 𝔸) q := fun π hπ => TakeQ.run.inj (hx π hπ)
      have hgiv : (MvLbl.cont t y r o : MvLbl 𝔸 W Fml X).given =
          {t} ∪ (supp y ∪ (supp r ∪ supp o)) := rfl
      have hl : Supports (↑(s ∪ ∅ ∪ (MvLbl.cont t y r o : MvLbl 𝔸 W Fml X).given) : Set 𝔸)
          (MvLbl.cont t y r o : MvLbl 𝔸 W Fml X) :=
        MvLbl.supports_iff.2 Finset.subset_union_right
      refine ⟨fun π hπ => ?_, hl⟩
      have hπs : ∀ a ∈ s, π a = a := fun a ha =>
        hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
      have hπg : ∀ a ∈ ({t} ∪ (supp y ∪ (supp r ∪ supp o)) : Finset 𝔸), π a = a := fun a ha =>
        hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ (hgiv ▸ ha)))
      have hπt : π t = t := hπg t (Finset.mem_union_left _ (Finset.mem_singleton_self t))
      have hπr : π • r = r := smul_eq_of_fixes_supp fun a ha =>
        hπg a (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ha)))
      have hπo : π • o = o := smul_eq_of_fixes_supp fun a ha =>
        hπg a (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ha)))
      have hπp : π • p' = p' := by
        have h1 := NomSepAlg.join_smul π hr
        rw [smul_optTok, hπt, hπr, hπo] at h1
        exact join_func h1 hr
      have hπE : π • E.part q = E.part q := smul_eq_of_fixes_supp fun a ha =>
        hπs a (hN.supp_part hGs hq ha)
      have hπg' : π • g' = g' := by
        have h1 := NomSepAlg.join_smul π hg
        rw [hπE, hπp] at h1
        exact join_func h1 hg
      show TakeQ.took (π • g') (π • (MvLbl.cont t y r o : MvLbl 𝔸 W Fml X)) = _
      rw [hπg', hl π hπ]
  fresh x B N l acc x' hm := by
    rcases hm with ⟨q, q', rfl, rfl, hm⟩ |
      ⟨q, g', t, y, r, o, p', rfl, rfl, rfl, rfl, rfl, rfl, hr, hg⟩
    · exact hN.fresh _ _ _ _ _ _ hm
    · exact Finset.Subset.refl _

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Nominal 𝔸 X] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_take_lift {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach u u') :
    (sys M sem E.take).Reach (u.1, u.2.1, TakeQ.run u.2.2) (u'.1, u'.2.1, TakeQ.run u'.2.2) := by
  induction h with
  | refl => exact Sys.Reach.refl _
  | tail _ ht ih =>
    refine ih.trans ?_
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk D σ σ' q s B N z hF hs hd =>
        exact Sys.Reach.step (S := sys M sem E.take)
          (EStep.mk (part := E.take.part) (q := TakeQ.run q) hF hs hd)
    · cases hm with
      | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
        exact Sys.Reach.move (S := sys M sem E.take) (b := acc)
          (EMove.mk (part := E.take.part) (q := TakeQ.run q) (q' := TakeQ.run q') hF
            (Or.inl ⟨q, q', rfl, rfl, hmE⟩) hmv hfit hd)

omit [Nominal 𝔸 X] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_take_reach_inv {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.take.Q}
    (h : (sys M sem E.take).Reach (D, σ, TakeQ.run q) v) :
    (∀ q', v.2.2 = TakeQ.run q' → (sys M sem E).Reach (D, σ, q) (v.1, v.2.1, q')) ∧
      ∀ g l, v.2.2 = TakeQ.took g l → ∃ D₃ σ₃ q₃ t y r o,
        (sys M sem E).Reach (D, σ, q) (D₃, σ₃, q₃) ∧ l = .cont t y r o ∧
          σ₃.out.val t = some (y, r) := by
  induction h with
  | refl =>
    exact ⟨fun q' e => by cases e; exact Sys.Reach.refl _, fun g l e => by cases e⟩
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk D₀ σ₀ σ₀' x s B N z hF hst hd =>
        refine ⟨fun q' e => ?_, fun g l e => ih.2 g l e⟩
        have e' : x = TakeQ.run q' := e
        subst e'
        exact (ih.1 q' rfl).trans (Sys.Reach.step (S := sys M sem E)
          (EStep.mk (part := E.part) (q := q') hF hst hd))
    · cases hm with
      | @mk D₀ σ₀ σ₀' x x' B N l z hF hmE hmv hfit hd =>
        rcases hmE with ⟨q₁, q₁', rfl, rfl, hmE'⟩ |
          ⟨q₁, g', t, y, r, o, p', rfl, rfl, rfl, rfl, rfl, rfl, hr, hg⟩
        · refine ⟨fun q' e => ?_, fun g l e => by cases e⟩
          obtain rfl : q₁' = q' := TakeQ.run.inj e
          exact (ih.1 q₁ rfl).trans (Sys.Reach.move (S := sys M sem E) (b := acc)
            (EMove.mk (part := E.part) (q := q₁) (q' := q₁') hF hmE' hmv hfit hd))
        · refine ⟨fun q' e => (by cases e), fun g l e => ?_⟩
          obtain ⟨rfl, rfl⟩ := TakeQ.took.inj e
          exact ⟨D₀, σ₀, q₁, t, y, r, o, ih.1 q₁ rfl, rfl, (Move.cont_inv hmv).1⟩

end Take

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem LeSRev.proof_validRuns (hW : NomSepAlg.W1 𝔸 W) {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (h : LeSRev M sem Sp D c c' p) (hv : ValidRuns M sem Post Sp D c' p) :
    ValidRuns M sem Post Sp D c p := by
  refine ⟨h.safe.unfold.sup, fun E _ D₁ q t T o hD hS hSo hF D' σ' q' hr => ?_⟩
  -- the lower side is safe: no fault, and it stops as it may
  have hK : KeptS M sem t (fun _ => Set.univ) Sp D' σ' (E.part q') :=
    KeptS.reach (u := (D₁, Cfg.one T t c p o, q)) (u' := (D', σ', q'))
      (fun _ _ _ => Set.Subset.rfl) hSp hr
      (keptS_one (fun _ _ _ => Set.Subset.rfl) hSp h.safe hD hS.id hSo hF)
  have hok := hK.okAt
  refine ⟨hok.nofault, fun s x r ho => ⟨(hok.out s x r ho).1, ?_⟩, hok.stop⟩
  -- the names of the result are known
  have hKn : Known E D' σ' q' :=
    Known.reach (s := (D₁, Cfg.one T t c p o, q)) (s' := (D', σ', q')) hW hr
      (hS.known (h.safe.unfold.sup.mono (Finset.coe_subset.2 hD)))
  obtain ⟨-, hxD, hrD⟩ := Cfg.supports_out hKn.pool ho
  -- the environment takes the result
  obtain ⟨z, hFz⟩ := hK.kept.good.fits
  obtain ⟨p', g', hp', hg'⟩ := Cfg.cont_exists hFz.prod ho
  have hmv : Move sem σ' (E.part q') (.cont s x r (σ'.tok.val s)) ((σ'.dropOut s).dropTok s) g' :=
    Move.cont ho hp' hg'
  have hfit' : Fits sem ((σ'.dropOut s).dropTok s) g' :=
    ⟨z, Cfg.bigJoin_cont hFz.prod ho hp' hg', hFz.agree, hFz.good,
      hFz.out.mono_right (by
        show (σ'.out.erase s).dom ⊆ σ'.out.dom
        rw [FMap.dom_erase]
        exact Finset.erase_subset _ _)⟩
  have hcov : Covers M sem E.take D₁ (Cfg.one T t c p o) (TakeQ.run q)
      (TakeQ.took g' (.cont s x r (σ'.tok.val s))) :=
    ⟨_, _, (proof_take_lift hr).trans (Sys.Reach.move (S := sys M sem E.take) (b := false)
      (EMove.mk (part := E.take.part) (q := TakeQ.run q')
        (q' := TakeQ.took g' (.cont s x r (σ'.tok.val s))) hFz
        (Or.inr ⟨q', g', s, x, r, _, p', rfl, rfl, rfl, rfl, rfl, rfl, hp', hg'⟩) hmv hfit'
        (Finset.disjoint_empty_left _)))⟩
  -- the upper side comes to the same state of the environment
  have hS' : Start E.take D₁ T t p o (TakeQ.run q) :=
    ⟨hS.env.proof_take, hS.id, hS.tbl, hS.part, hS.tok,
      fun π hπ => congrArg TakeQ.run (hS.state π hπ)⟩
  obtain ⟨D₂, σ₂, hr₂⟩ := h.shows.covers E.take D₁ (TakeQ.run q) t T o hD hS' hSo hF _ hcov
  obtain ⟨D₃, σ₃, q₃, t₃, y₃, r₃, o₃, hr₃, hl, ho₃⟩ := (proof_take_reach_inv hr₂).2 _ _ rfl
  obtain ⟨rfl, rfl, rfl, -⟩ := MvLbl.cont.inj hl
  have hin := ((hv.runs E D₁ q t T o hD hS hSo (fits_one_iff.1 hF) D₃ σ₃ q₃ hr₃).out _ _ _ ho₃).2
  refine hPost D₃ D' (x, r) (hD.trans (reach_names hr₃)) (hD.trans (reach_names hr)) ?_ hin
  rw [supp_prod]
  exact Finset.union_subset hxD hrD

end Pool

end SSA
