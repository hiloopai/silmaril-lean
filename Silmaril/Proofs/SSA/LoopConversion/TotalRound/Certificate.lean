module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.Rank
public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.Levels
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Ends.Thms
public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruThr.Thms

/-! Certificates for the two literal rounds in Neel Krishnaswami's
case (c). The conversion only needs local syntax and termination here. -/

public section
namespace SSA.LoopConversion.TotalRound.Proofs
open Nom SepAlg Machine Designated.SC Designated.Ref Labels
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}
  {K : LTyR T.parts Γ k} {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (nb : ∀ a w, I.Mt.step a w ≠ some ∅)
  (vh : CValidLab J' h J) (loc : h.Local)
  (ends : ∀ γ x w, Owned J γ x w → ¬ I.Mt.Diverges (base h γ x) w)

include he hi hw hl nb vh loc ends

/-- The return satisfies the partial postcondition for some lockset.
It need not satisfy the invariant at the incoming lockset. -/
theorem prefix_cert (γ : I.env Γ) (x : I.lab m) (p : LPart A W T.Fml)
    (mem : p ∈ J.at γ x) (D : Finset A) (hx : supp γ ∪ supp x ⊆ D) (hp : supp p.1 ⊆ D)
    (b : WithTop ℕ) (O : Finset ℕ) :
    I.Mt.SafeDTotRev True T.sem T.lvl (fun H U => {y | H = O ∧ y ∈ namesPost (postD J' γ p.2) U})
      (fun _ _ => Set.univ) D (h.den γ x) p.1 b O := by
  have sub := Finset.subset_union_left.trans hx
  have safe := (vh γ x p mem D hx hp).names he hw sub hp
  have sc := Tree.supports_exits safe.supports
  have eq : h.den γ x = Tree.thrF (base h γ x) :=
    Refinement.UniformDer.lift_local (CTm.den_local hl hw h loc γ x)
  rw [eq] at safe ⊢
  have eqv := Model.mt_equivariant he
  have nf : ¬ I.Mt.Faults (base h γ x) p.1.1 := by
    intro bad
    have test := safe.not_faults_cut eqv (Model.mt_noInvent hi hw) (join_emp p.1.1)
    rw [Tree.cut_thrF] at test
    exact test (Halts.bind_left eqv eqv.fault (sd := D) (fun π _ _ => Tree.smul_ret π _) bad)
  have c : I.Mt.SafeDTotRev True T.sem T.lvl (fun _ _ => Set.univ) (fun _ _ => Set.univ)
      D (Tree.thrF (base h γ x)) p.1 b O :=
    V54a6cc9d.Machine.safeDTot_thrF hw (Model.mt_localAct hl hw) nb _ p.1.2 b O sc nf
      (ends γ x _ ⟨p.1.2, p.2, mem⟩)
  let post (U : Finset A) := {y : I.lab m' × W | (y.1, (y.2, p.1.2)) ∈ namesPost (postD J' γ p.2) U}
  have final : I.Mt.EndsIn post D (Tree.thrF (Fml := T.Fml) (base h γ x)) p.1.1 := by
    intro U e w run
    rw [Tree.cut_thrF] at run
    obtain ⟨_, y, _, path, last⟩ := run.of_bind
    obtain ⟨rfl, rfl, rfl⟩ := last.of_ret
    exact ⟨y, rfl, safe.segEnd_thrF path⟩
  refine (c.of_ends final).conseq ?_ (fun _ _ => subset_rfl)
  rintro _ _ ⟨y, w, τ⟩ ⟨eq, _, yes, rfl⟩
  exact ⟨eq, yes⟩

theorem total_after (ok : CValidLabT (.prod K J') u J')
    (γ : I.env Γ) (x : I.lab m) (p : LPart A W T.Fml)
    (mem : p ∈ J.at γ x) (D : Finset A) (hx : supp γ ∪ supp x ⊆ D) (hp : supp p.1 ⊆ D) :
    Certified (h.ssubst u) γ x p.1 D := by
  refine ⟨fun _ _ => Set.univ, fun _ _ => Set.univ, T.lvl, ⊤, ∅, ?_⟩
  rw [CTm.den_ssubst_lab]
  have sub := Finset.subset_union_left.trans hx
  apply SafeDTotRev.bind (u.funSupports_den γ) sub (prefix_cert he hi hw hl nb vh loc ends γ x p mem D hx hp ⊤ ∅)
  rintro H U y r inc kn ⟨rfl, ⟨O, adm⟩, part⟩
  obtain ⟨b, O', yes⟩ := SSA.Ref.exists_allows (p.2.set O)
  have names := Finset.union_subset (sub.trans inc) (SSA.Ref.supp_of_supports_ret kn)
  exact relax (ok γ y _ adm U names part b O' yes)

theorem total_before (ok : CValidLabT (.prod K J) t J)
    (γ : I.env Γ) (x : I.lab m) (p : LPart A W T.Fml)
    (mem : p ∈ J.at γ x) (D : Finset A) (hx : supp γ ∪ supp x ⊆ D) (hp : supp p.1 ⊆ D) :
    Certified (t.ssubst (edge h)) γ x p.1 D := by
  obtain ⟨b, O, yes⟩ := SSA.Ref.exists_allows p.2
  let f := edge (k := k) h
  refine ⟨fun _ _ => Set.univ, fun _ _ => Set.univ, T.lvl, b, O, ?_⟩
  rw [CTm.den_ssubst_lab]
  have sub := Finset.subset_union_left.trans hx
  have cert := SafePT.names he hw (postSupp_at (.prod K J) γ) sub hp (ok γ x p mem D hx hp b O yes)
  apply SafeDTotRev.bind (f.funSupports_den γ) sub
    (cert.conseq (fun _ _ => subset_rfl) (fun _ _ => Set.subset_univ _))
  rintro H U (y | z) r inc kn post
  · exact safeDTot_retRev (supports_ret_inl.mpr (supports_ret_inl.mp kn)) (Set.mem_univ _)
  let inj : CTm T Γ ξ (.prod k m') (.lab m') := .snd .stoup
  change I.Mt.SafeDTotRev _ _ _ _ _ U ((h.ssubst inj).den γ z) r b H
  rw [CTm.den_ssubst_lab]
  have sum := Finset.union_subset (sub.trans inc) (SSA.Ref.supp_of_supports_ret (supports_ret_inr.mp kn))
  have valid := prefix_cert he hi hw hl nb vh loc ends γ z (r, p.2.set H) post.1.1 U sum post.2 b H
  exact SafeDTotRev.bind (inj.funSupports_den γ) (sub.trans inc) valid
    (fun _ _ _ _ _ hy _ => safeDTot_retRev (supports_ret_inr.mpr hy) (Set.mem_univ _))

end SSA.LoopConversion.TotalRound.Proofs
