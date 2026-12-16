module

public import Silmaril.SSA.LawsAudit.Peak.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Thms

/-!
# Cancelling a temporary allocation beside other threads

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§4.8, L1. The proof extends his one-name `agreeAt_newInhaleExhale` and
`agreeNom_new_inhale_exhale` arguments. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Peak.Proofs

open Nom Ref FreshRefill Machine SepAlg
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}
  {n : ℕ} {P : Assn I (A :: context I n Γ)} {F : CAssn T Γ} {L : LTyR T.parts Γ k}

private abbrev block (n : ℕ) (P : Assn I (A :: context I n Γ)) : RTm I Γ (.arr .unit) .reg :=
  generate n (.inhale A P (.exhale .unit P.wk (RTm.exit .unit)))

private theorem factor (r : CTm T Γ k .reg) (γ : I.env Γ) :
    (withNames n P r).den γ =
      Tree.bind (Tree.thrF ((block n P).den γ)) (fun _ => r.den γ) := by
  induction n generalizing Γ with
  | zero =>
    rw [withNames, den_inhale, block, generate, RTm.den, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext y
    rw [den_lam_apply, den_exhale, RTm.den, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [den_lam_apply, CTm.den_wk, CTm.den_wk, RTm.den_exit, Tree.thrF_ret, Tree.ret_bind]
  | succ n ih =>
    rw [withNames, den_new, block, generate, RTm.den, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [ih, CTm.den_wk]

private theorem returns (h1 : NomSepAlg.W1 𝔸 W) (hp : Silmaril.SSA.FixIgnores.Precise P) (γ : I.env Γ) (h : W) :
    I.Mt.Returns h PUnit.unit (2 + n) ((block n P).den γ) h := by
  induction n generalizing Γ with
  | zero =>
    exact returns_inhale_exhale h1 (𝓟 := P.fam γ) (𝓠 := fun x => (P.wk (A := .unit)).fam (γ, x))
      (fun _ _ hx => ⟨PUnit.unit, hx⟩) (fun x => hp (γ, x)) h PUnit.unit
  | succ n ih =>
    refine Returns.op (fun _ => id) fun g w B x w' h' hj hs hj' => ?_
    rw [new_step_part hj hs hj']
    exact ih (Γ := .base I.loc :: Γ) hp (γ, I.ofName x)

private theorem choices_anti {γ : I.env Γ} {D E B : Finset 𝔸} {δ : I.env (context I n Γ)}
    (h : Choices I n γ D δ B) (he : E ⊆ D) : Choices I n γ E δ B := by
  induction n generalizing Γ D B E with
  | zero => exact h
  | succ n ih =>
    obtain ⟨x, hx, C, hc, rfl⟩ := h
    exact ⟨x, fun h => hx (he h), C, ih hc (Finset.insert_subset_insert x he), rfl⟩

private theorem run (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W)
    (hp : Silmaril.SSA.FixIgnores.Precise P) (γ : I.env Γ) {g h w : W} (hj : Join h g w)
    (D : Finset 𝔸) (hg : supp γ ⊆ D) (hw : supp w ⊆ D)
    (hav : ∀ δ B, Choices I n γ D δ B → ∃ a p, p ∈ P.sat (δ, a) ∧ ∃ z, Join w p z) :
    ∃ B, I.Mt.FrameRun g D ((block n P).den γ) h B PUnit.unit h := by
  induction n generalizing Γ D with
  | zero =>
    have hQ : FunSupports (↑D : Set 𝔸) (fun y : I.ty A => (P.wk (A := .unit)).fam (γ, y)) := by
      intro π hπ y
      rw [Assn.fam_smul]
      change (P.wk (A := .unit)).fam (π • γ, π • y) = _
      rw [smul_eq_of_fixes_supp (x := γ) (fun a ha => hπ a (hg ha))]
    exact frameRun_inhale_exhale (u := PUnit.unit) h1 h2 (𝓟 := P.fam γ)
      (fun _ _ hx => ⟨PUnit.unit, hx⟩) (fun x => hp (γ, x)) hQ (supp_subset fun _ _ => rfl)
      hj (hav γ ∅ ⟨rfl, rfl⟩) D (Finset.Subset.refl D)
  | succ n ih =>
    obtain ⟨l, hl⟩ := D.exists_notMem
    have hlw : l ∉ supp w := fun k => hl (hw k)
    have step : I.Mt.Step I.new w {l} (Tree.ret l) w :=
      step_op_iff.mpr ⟨newSet w, l, withGhostT_step_new w, ⟨l, hlw, rfl⟩,
        singleton_subset_supp_pair l w, by rw [supp_newA]; exact Finset.disjoint_empty_right _,
        Finset.disjoint_singleton_left.mpr hlw, rfl⟩
    have hγ : supp (𝔸 := 𝔸) ((γ, I.ofName l) : I.env (.base I.loc :: Γ)) ⊆ insert l D := by
      rw [supp_cons γ (A := .base I.loc) (I.ofName l)]
      exact Finset.union_subset (hg.trans (Finset.subset_insert _ _))
        ((supp_ofName_subset l).trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
    have hk : FunSupports (↑D : Set 𝔸) (fun x : 𝔸 =>
        (block n (Γ := .base I.loc :: Γ) P).den (γ, I.ofName x)) := by
      intro π hπ x
      have e := RTm.den_smul π (block n (Γ := .base I.loc :: Γ) P) (γ, I.ofName x)
      change π • _ = (block n (Γ := .base I.loc :: Γ) P).den (π • γ, π • I.ofName x) at e
      rw [smul_eq_of_fixes_supp (x := γ) (fun a ha => hπ a (hg ha)), ← I.ofName_smul] at e
      exact e
    obtain ⟨B, hb⟩ := ih (Γ := .base I.loc :: Γ) hp (γ, I.ofName l) (insert l D) hγ
      (hw.trans (Finset.subset_insert _ _)) (fun δ C hc => hav δ _ ⟨l, hl, C, hc, rfl⟩)
    rw [← Finset.union_singleton] at hb
    have hd := Finset.disjoint_singleton_left.mpr hl
    exact ⟨_, FrameRun.op_bind hk hj step hj hd hd hb⟩

/-- The two prefixes agree along moving frames for every finite number of
names. Availability refers to the whole framed state, precision to each
individual choice of the names and witness. -/
theorem agree (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W)
    (ha : Available n P) (hp : Silmaril.SSA.FixIgnores.Precise P) (r : CTm T Γ k .reg) :
    AgreeAt (withNames n P r) r F := by
  intro γ q _ D hg hq
  have hh := supp_state_sub hq
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ D := supp_subset fun _ _ => rfl
  refine ⟨PUnit, inferInstance, (block n P).den γ, Tree.ret PUnit.unit, fun _ => r.den γ,
    factor r γ, by rw [Tree.thrF_ret, Tree.ret_bind],
    ((block n P).supports_den γ).mono (Finset.coe_subset.mpr hg), supports_ret_of_supp hu,
    fun π hπ _ => (r.supports_den γ).mono (Finset.coe_subset.mpr hg) π hπ, fun _ _ => ?_⟩
  refine agreeNom_iff.mpr ⟨(returns h1 hp γ _).refNom hh hu,
    refNom_ret_of_frameRun hh hu fun g ⟨w, hj⟩ E => ?_⟩
  obtain ⟨B, hb⟩ := run h1 h2 hp γ hj (E ∪ (supp γ ∪ supp w))
    (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right)
    (fun δ C hc => ha γ w δ C (choices_anti hc Finset.subset_union_right))
  exact ⟨B, hb.anti Finset.subset_union_left⟩

/-- Both interpretations of the vector equation on valid endpoints. -/
theorem cancel (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W)
    (hl : ∀ a, I.mach.LocalAct a) (hc : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (ha : Available n P) (hp : Silmaril.SSA.FixIgnores.Precise P) {r : CTm T Γ k .reg}
    (hv : CValidReg L (withNames n P r) F) (hr : CValidReg L r F) :
    TEqAt L (withNames n P r) r F ∧ PoolEqAt (withNames n P r) r F := by
  have eq := agree (F := F) h1 h2 ha hp r
  exact ⟨eq.teqAt he hi h1 hc hv hr, eq.poolEqAt (poolBridge T he hi h1) he hi h1 hl hv hr⟩

end SSA.LawsAudit.Peak.Proofs
