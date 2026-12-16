module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeR.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace LeR

theorem proof_validRuns (hW : NomSepAlg.W1 𝔸 W) {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (h : LeR M sem Sp D c c' p) (hv : ValidRuns M sem Post Sp D c' p) :
    ValidRuns M sem Post Sp D c p := by
  refine ⟨h.valid.sup, fun E _ D₁ q t T o hD hS hSo hF D' σ' q' hr => ?_⟩
  have hV : Valid M sem E (fun _ => Set.univ) Sp t (D', σ', q') :=
    (h.valid.valid hW hD hS hSo hF).reach hr
  have hok : OkAt M sem (fun _ => Set.univ) Sp t D' σ' := hV.here.2
  refine ⟨hok.nofault, fun s x r ho => ⟨(hok.out s x r ho).1, ?_⟩, hok.stop⟩
  -- the names of the result are known
  have hKn : Known E D' σ' q' :=
    Known.reach (s := (D₁, Cfg.one T t c p o, q)) (s' := (D', σ', q')) hW hr
      (hS.known (h.valid.sup.mono (Finset.coe_subset.2 hD)))
  obtain ⟨-, hxD, hrD⟩ := Cfg.supports_out hKn.pool ho
  -- the environment takes the result
  obtain ⟨z, hFz⟩ : Fits sem σ' (E.part q') := hV.here.1.fits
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
    ⟨_, _, (take_lift hr).trans (Sys.Reach.move (S := sys M sem E.take) (b := false)
      (EMove.mk (part := E.take.part) (q := TakeQ.run q')
        (q' := TakeQ.took g' (.cont s x r (σ'.tok.val s))) hFz
        (Or.inr ⟨q', g', s, x, r, _, p', rfl, rfl, rfl, rfl, rfl, rfl, hp', hg'⟩) hmv hfit'
        (Finset.disjoint_empty_left _)))⟩
  -- the upper side comes to the same state of the environment
  have hS' : Start E.take D₁ T t p o (TakeQ.run q) :=
    ⟨hS.env.take, hS.id, hS.tbl, hS.part, hS.tok,
      fun π hπ => congrArg TakeQ.run (hS.state π hπ)⟩
  obtain ⟨D₂, σ₂, hr₂⟩ := h.shows.covers E.take D₁ (TakeQ.run q) t T o hD hS' hSo hF _ hcov
  obtain ⟨D₃, σ₃, q₃, t₃, y₃, r₃, o₃, hr₃, hl, ho₃⟩ := (take_reach_inv hr₂).2 _ _ rfl
  obtain ⟨rfl, rfl, rfl, -⟩ := MvLbl.cont.inj hl
  have hin := ((hv.runs E D₁ q t T o hD hS hSo (fits_one_iff.1 hF) D₃ σ₃ q₃ hr₃).out _ _ _ ho₃).2
  refine hPost D₃ D' (x, r) (hD.trans (reach_names hr₃)) (hD.trans (reach_names hr)) ?_ hin
  rw [supp_prod]
  exact Finset.union_subset hxD hrD

end LeR

end Pool

end SSA
