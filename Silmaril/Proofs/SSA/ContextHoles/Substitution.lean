module

public import Silmaril.SSA.ContextHoles.Defs

/-!
# Substitution in semantic region programs

Adapts Neel Krishnaswami’s *ssa-v2*, `Thread/PoolHoles.lean` and
`Conc/EqPool.lean`. The embedding and extension to ghost witnesses are new.
See `docs/ssa/guides/ssa-context-holes.md` for the source pin and scope.
-/

public section

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

namespace Proofs

variable {L : LTyR T.parts Γ₀ l₀} {P : CAssn T Γ₀}
  {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W T.Fml} {r r' : Filling T Γ₀ l₀}

theorem fromHoled {Φ : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ₀ l₀) → T.Tr X}
    (h : Pool.Holed I.Mt T.sem (regTy L P) Φ Q Sp D p) :
    Program L P (fun f => Φ f.toFill) Q Sp D p := by
  have hs : ∀ f : Filling T Γ₀ l₀, Pool.Fill.Supports ∅ f.toFill :=
    fun f _ π _ γo => f.equivar π γo.1
  induction h with
  | tree ht => exact .tree ht
  | @hole k γo Q Sp D p p₁ fr hj hm hγ hp hQ =>
    have h₀ := Program.call (L := L) (P := P) (q := (p₁, γo.2)) hm (supp_env_subset hγ) hp
    exact ((h₀.conseq (fun _ _ h => h.1) (fun _ => subset_rfl)).frame hj).conseq hQ
      (fun _ => Set.empty_subset _)
  | bind hQ hS hsD hk _ _ ihc ihk =>
    refine Program.bind (fun _ _ h => hQ _ _ h) (fun _ _ h => hS _ _ h) hsD ?_ ihc ihk
    intro f
    simpa only [Finset.union_empty] using hk ∅ _ (hs f)
  | loop hJ hsD hc _ ha hm ih =>
    refine Program.loop (fun _ _ h => hJ _ _ h) hsD ?_ ih ha hm
    intro f
    simpa only [Finset.union_empty] using hc ∅ _ (hs f)
  | fork hA hpc hj hsD hact hk _ _ ihc ihp =>
    refine Program.fork hA hpc hj ?_ ihc ihp
    exact fun f => Pool.supports_node_fun hact (hk ∅ _ (hs f))
      (Finset.union_subset hsD (Finset.empty_subset _))
  | conseq _ hQ hS ih => exact ih.conseq hQ hS

private theorem supp_arg {γ : I.env Γ₀} {o : Obs} (hγ : supp γ ⊆ D) :
    supp (𝔸 := 𝔸) (γ, o) ⊆ D := by
  simpa only [supp_prod, Obs.supp_eq, Finset.union_empty] using hγ

/-- A pinned filling may stop outside the specified token. -/
theorem not_holed_wrong_token (L : LTyR T.parts Γ₀ l₀) (γ : I.env Γ₀)
    {o : Obs} {m : WithTop ℕ} {O : Finset ℕ} (hne : o ≠ Obs.obs m O)
    (D : Finset 𝔸) (Q : Finset 𝔸 → Set (I.lab l₀ × Part 𝔸 W T.Fml)) :
    ¬ Pool.Holed (X := I.lab l₀) I.Mt T.sem (regTy L (obsA T Γ₀ m O))
      (fun f => f PUnit.unit (γ, o)) Q (fun _ => ∅) D emp := by
  classical
  intro h
  let f : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ₀ l₀) :=
    fun _ z => if z.2 = Obs.obs m O then ⊥ else Tree.stopT
  have hf : Pool.Fill.Has I.Mt T.sem (regTy L (obsA T Γ₀ m O)) ∅ f := by
    constructor
    · intro k π _ z
      change π • (if z.2 = Obs.obs m O then ⊥ else Tree.stopT : T.Tr (I.lab l₀)) =
        if z.2 = Obs.obs m O then ⊥ else Tree.stopT
      split
      · exact Tree.smul_bot π
      · exact Tree.smul_stopT π
    · intro k z d p _ _ _ hm
      have he : z.2 = Obs.obs m O := hm.2
      simp only [f, he, ↓reduceIte]
      exact Machine.safeD_bot _ _ _ _
  have hs := Pool.Holed.safe hf h (Finset.empty_subset D)
  simp only [f, hne, ↓reduceIte] at hs
  exact hs.unfold.stop _ Tree.stopT_eq

variable (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
include hE hW

theorem safe (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (h : Program L P c Q Sp D p) : I.Mt.SafeD T.sem Q Sp D (c r) p := by
  induction h with
  | tree ht => exact ht
  | @call γ q D hq hγ hp =>
    have hy : SafeAt L γ D (r.run γ) q :=
      hr.2 PUnit.unit (γ, q.2) D q.1 (Finset.empty_subset _) (supp_arg hγ) hp hq
    exact hy.names hE hW hγ hp
  | bind _ _ hs hd _ _ ihc ihd =>
    exact Machine.SafeD.bind (hd r) hs (ihc.conseq (fun _ => subset_rfl)
      (fun _ => Set.empty_subset _)) ihd
  | loop _ hs hc _ hx hm ih => exact Machine.SafeD.dagger (hc r) ih hs hx hm
  | fork hA hpc hj hk _ _ ihc ihp =>
    exact Machine.safeD_fork (hk r) hA hpc hj fun a ha =>
      ⟨ihc a ha _ _ hpc hj, fun v' hv => ihp a ha _ _ v' hpc hj hv⟩
  | conseq _ hQ hS ih => exact ih.conseq hQ hS
  | frame _ hj ih =>
    exact (ih.frame hj).conseq (fun _ => subset_rfl) fun _ _ ⟨_, _, h⟩ => h.elim
  | forget hQ hc hp _ ih =>
    exact (Machine.SafeD.forget_names (Model.mt_equivariant hE) hW T.sem_smul hQ
      (supports_emptyParts _) (hc r) hp ih).conseq (fun _ => subset_rfl) fun _ _ hx => hx.1

variable (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
include hI hL

theorem le (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (hr' : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r'.toFill)
    (hle : Pool.Fill.Le I.Mt T.sem (regTy L P) ∅ r.toFill r'.toFill)
    (h : Program L P c Q Sp D p) : Pool.LeS I.Mt T.sem Sp D (c r) (c r') p := by
  have hM := Model.mt_persAct hL hW
  have hEt := Model.mt_equivariant hE
  have hIt := Model.mt_noInvent hI hW
  induction h with
  | tree ht => exact Pool.LeS.refl (safeD_univ ht)
  | @call γ q D hq hγ hp =>
    exact hle PUnit.unit (γ, q.2) D q.1 (Finset.empty_subset _) (supp_arg hγ) hp hq
  | bind hQ hSp hs hd hc hk ihc ihk =>
    have s₁ := safe hE hW hr hc
    have s₂ := safe hE hW hr' hc
    refine (Pool.LeS.bind_right hW hM hEt hIt T.sem_smul (fun _ _ h => hQ h)
      (fun _ _ h => hSp h) (hd r) (hd r') hs
      (s₁.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _)) ihk).trans ?_
    exact Pool.Le.bind_left_of_safeD hW hM hEt hIt T.sem_smul (hd r') hs ihc
      (s₁.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _))
      (s₂.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _))
      fun D' x p' h1 h2 h3 => safeD_univ (safe hE hW hr' (hk D' x p' h1 h2 h3))
  | loop hJ hs hc hh hx hm ih =>
    exact poolDaggerLe T hE hI hW hL hJ (hc r) (hc r')
      (fun D' x p' h1 h2 h3 => (safe hE hW hr (hh D' x p' h1 h2 h3)).conseq
        (fun _ => Pool.sumPost_subset_univ) (fun _ => subset_rfl))
      (fun D' x p' h1 h2 h3 => (safe hE hW hr' (hh D' x p' h1 h2 h3)).conseq
        (fun _ => Pool.sumPost_subset_univ) (fun _ => subset_rfl))
      ih hs hx hm
  | fork hA hpc hj hk hchild hparent ihc ihp =>
    have hf := Program.fork hA hpc hj hk hchild hparent
    exact Pool.LeS.fork hW hM hEt hIt T.sem_smul (safeD_univ (safe hE hW hr hf))
      (safeD_univ (safe hE hW hr' hf)) ihc ihp
  | conseq _ _ hS ih => exact ih.stop_mono hS
  | frame _ hj ih => exact Pool.Le.frame hW T.sem_smul ih hj
  | forget hQ hc hp hh ih =>
    have hf := Program.forget hQ hc hp hh
    exact Pool.LeS.forget hW hEt T.sem_smul (safeD_univ (safe hE hW hr hf))
      (safeD_univ (safe hE hW hr' hf)) ih

end Proofs
end SSA.Ref.ContextHoles
