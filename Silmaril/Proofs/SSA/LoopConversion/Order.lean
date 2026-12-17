module

public import Silmaril.SSA.LoopConversion.Frames
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-! Lift the factored observations to Krishnaswami's five tests on runs. -/

public section
universe u
namespace SSA.LoopConversion.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} [Nominal A X] (hw : NomSepAlg.W1 A W)
  {c d : Tree S.R X} {h v : W} {E : Env A W} {q r : E.Q} {B D N : Finset A} {x : X}

open scoped ProdAlg

variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}

include hw

theorem safe {p : Part A W F} (sc : Supports (↑D : Set A) c) (hc : Confined M c p.1) :
    Pool.SafeRetRev M sem D (Tree.thrF c) p := by
  refine ⟨fun Q _ K t v => Q = (fun _ => Set.univ) ∧
    ∃ e : Tree S.R X, Supports (↑K : Set A) e ∧ Confined M e v.1 ∧ t = Tree.thrF e,
    ⟨rfl, c, sc, hc, rfl⟩, ?_⟩
  rintro _ _ K _ v ⟨rfl, e, s, he, rfl⟩
  have suppT := Tree.thrF_supports (𝔸 := A) (Fml := F) s
  rcases Tree.cases e with rfl | ⟨y, rfl⟩ | ⟨⟨k, a⟩, κ, rfl⟩
  · rw [Tree.thrF_bot]
    exact safeDF_botRev
  · rw [Tree.thrF_ret] at suppT ⊢
    exact safeDF_retRev suppT trivial
  · rw [Tree.thrF_node_mk] at suppT ⊢
    have loc : M.LocalInv (Confined (X := X) M) :=
      localInv_acts hw (fun _ h => h.localAct)
    refine safeDF_baseRev suppT fun g w j => ⟨loc.safe he j rfl, ?_⟩
    intro B b w' st hd
    obtain ⟨h', j', he'⟩ := loc.frame he j (step_node_iff.mpr ⟨b, st, ⟨K, s, hd⟩, rfl⟩)
    refine ⟨h', j', rfl, κ b, ?_, he', rfl⟩
    refine Tree.supports_sub_of_supports s (Finset.subset_union_left.trans Finset.subset_union_left)
      ((supp_supports b).mono (Finset.coe_subset.mpr ?_))
    rw [supp_prod]
    exact Finset.subset_union_left.trans Finset.subset_union_right

private theorem exitsTo (hc : Confined M c h) (hk : supp h ⊆ D) (hf : E.Fits h q)
    (o : Res A (X × W)) :
    M.AExitsTo E D c h q N r o ↔ E.Moves h D q N r ∧ M.ExitsTo c h o := by
  constructor
  · rintro ⟨B, x, v, ex, rfl⟩
    obtain ⟨moves, ex⟩ := (LoopConversion.exits hw hc hk hf).mp ex
    exact ⟨moves, B, x, v, ex, rfl⟩
  · rintro ⟨moves, B, x, v, ex, rfl⟩
    exact ⟨B, x, v, (LoopConversion.exits hw hc hk hf).mpr ⟨moves, ex⟩, rfl⟩

theorem refNom_iff (hc : Confined M c h) (hd : Confined M d h) (hk : supp h ⊆ D) :
    M.RefNom D c d h ↔
      (∀ o, M.ExitsTo c h o → M.ExitsTo d h o) ∧ (M.Diverges c h → M.Diverges d h) := by
  constructor
  · intro hle
    let E := Env.triv A W
    let q : E.Q := PUnit.unit
    have hf : E.Fits h q := Env.triv_fits _ _
    have idle : E.Moves h D q ∅ q := .refl _ _
    constructor
    · intro o ex
      apply And.right ((exitsTo (N := ∅) (r := q) hw hd hk hf o).mp ?_)
      exact hle.exits E D q (Finset.Subset.refl _) (Env.triv_named D) (Env.triv_supports _ _) hf
        ∅ q o ((exitsTo hw hc hk hf o).mpr ⟨idle, ex⟩)
    · intro div
      apply And.right ((LoopConversion.divAt (r := q) hw hd hk hf).mp ?_)
      exact hle.divAt E D q (Finset.Subset.refl _) (Env.triv_named D) (Env.triv_supports _ _) hf
        q ((LoopConversion.divAt hw hc hk hf).mpr ⟨⟨_, idle⟩, div⟩)
  · rintro ⟨he, hv⟩
    constructor
    · intro E _ K q s _ _ hf N r o t
      obtain ⟨m, ex⟩ := (exitsTo hw hc (hk.trans s) hf o).mp t
      exact (exitsTo hw hd (hk.trans s) hf o).mpr ⟨m, he o ex⟩
    · intro E _ K q s _ _ _ r t
      exact (LoopConversion.covers hw hd (hk.trans s)).mpr ((LoopConversion.covers hw hc (hk.trans s)).mp t)
    · intro E _ K q s _ _ hf r t
      obtain ⟨m, div⟩ := (LoopConversion.divAt hw hc (hk.trans s) hf).mp t
      exact (LoopConversion.divAt hw hd (hk.trans s) hf).mpr ⟨m, hv div⟩
    · intro E _ K q s _ _ _ t
      exact (LoopConversion.infs hw hd (hk.trans s)).mpr ((LoopConversion.infs hw hc (hk.trans s)).mp t)

theorem leRet_iff (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d)
    (hc : Confined M c h) (hd : Confined M d h) (hk : supp h ⊆ D) :
    Pool.LeRet M sem D (Tree.thrF c) (Tree.thrF d) (h, emp) ↔
      (∀ o, M.ExitsTo c h o → M.ExitsTo d h o) ∧ (M.Diverges c h → M.Diverges d h) := by
  rw [← refNom_iff hw hc hd hk]
  constructor
  · intro hh
    exact hh.shows.refNom hw hE hI hsem none (Pool.stopOk_empty none) (fun _ e => nomatch e) sc sd hk
  · intro href
    let k : X → Tree S.R (Tree.End A F S X) := fun x => Tree.ret (.inl x)
    have sk : FunSupports (↑D : Set A) k := fun π _ x => Tree.smul_ret π _
    have sc' : Supports (↑D : Set A) (Tree.bind c k) := by simpa using Tree.supports_bind sc sk
    have sd' : Supports (↑D : Set A) (Tree.bind d k) := by simpa using Tree.supports_bind sd sk
    have hr := RefNom.relHalf hE sd hk href
    have hr' : M.RelHalf (fun _ x y _ => x = y) D (Tree.bind c k) (Tree.bind d k) h := by
      refine RelHalf.bind hE hI hw sc sd hk sk sk hr ?_
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
      exact RelHalf.ret (fun _ _ => rfl)
    apply Pool.LeR.of_cut hw hE hI hsem h0
      ((safe hw sc hc).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
      ((safe hw sd hd).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    rw [Tree.cut_thrF, Tree.cut_thrF]
    exact RelHalf.refNom hI hw sc' sd' hk hr'

end SSA.LoopConversion.Proofs
