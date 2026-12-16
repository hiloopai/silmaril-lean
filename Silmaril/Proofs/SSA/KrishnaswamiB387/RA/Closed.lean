module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Closed.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Forward.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.SchedNom.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem RInv.proof_exitsN_avoid (F : Finset 𝔸) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X)
      (B : Finset 𝔸) (x : X) (m' : Mem),
      RInv R sem t₀ g D c m σ → RPoolExitsN R.MR n c m B x m' →
      ∃ B₁ x₁ m₁, Res.mk B (x, m') = Res.mk B₁ (x₁, m₁) ∧ RPoolExits R.MR c m B₁ x₁ m₁ ∧
        Disjoint B₁ F ∧ ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ ∧ Sub q m' := by
  intro n
  induction n with
  | zero =>
    intro D c m σ B x m' _ hn
    cases hn with
    | done hx =>
      exact ⟨∅, x, m, rfl, .done hx, Finset.disjoint_empty_left _, fun _ hq _ => ⟨hq, hq⟩⟩
  | succ n ih =>
    intro D c m σ B₀ x m' hI hn
    cases hn with
    | @step _ _ c' _ m₀ _ B B' _ hs htl =>
      -- move the names of the first step away from the names known, from `F` and from all of
      -- the run
      obtain ⟨ρ, hρfix, hρD⟩ :=
        exists_fresh_swap B (D ∪ F ∪ supp c.1 ∪ supp c.2 ∪ supp m ∪ supp (x, m'))
      have hfix' : ∀ b, b ∉ B → b ∈ D ∪ F ∪ supp c.1 ∪ supp c.2 ∪ supp m ∪ supp (x, m') →
          ρ b = b :=
        fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
      have hρσ : ρ • c.1 = c.1 := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
      have hρ𝒱 : ρ • c.2 = c.2 := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_views hB hb) (by simp [hb])
      have hρc : ρ • c = c := Prod.ext hρσ hρ𝒱
      have hρm : ρ • m = m := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hb) (by simp [hb])
      have hs' := hs.smul R.equivariant ρ
      rw [hρc, hρm] at hs'
      have hdD : Disjoint (B.map ρ.toEmbedding) D := hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
      have hdF : Disjoint (B.map ρ.toEmbedding) F := hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))
      obtain ⟨D', σ', hI'⟩ := hI.forward hs' hdD
      -- the rest of the run, carried along `ρ`
      obtain ⟨B₂, x₂, m₂, heq, hex, hF₂, hsub⟩ :=
        ih D' _ _ σ' _ _ _ hI' (htl.smul R.equivariant ρ)
      -- the run as it is: `ρ` fixes the part `q` of `m`, and the rest of the run along `ρ`
      -- keeps it
      have hconc : ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m' := by
        intro q hq hg
        have hρq : ρ • q = q := smul_eq_of_fixes_supp fun b hb => by
          obtain ⟨r, hr⟩ := hq
          have hbm : b ∈ supp m := by
            rw [R.w1 _ _ _ hr]; exact Finset.mem_union_right _ hb
          exact hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hbm)
            (by simp [hbm])
        obtain ⟨r, hr⟩ := hI.step_sub hs hq hg
        have h1 : Sub (ρ • q) (ρ • m₀) := ⟨ρ • r, NomSepAlg.join_smul ρ hr⟩
        rw [hρq] at h1
        obtain ⟨r', hr'⟩ := (hsub q h1 hg).2
        have h2 := NomSepAlg.join_smul ρ⁻¹ hr'
        rw [inv_smul_smul, inv_smul_eq_iff.2 hρq.symm] at h2
        exact ⟨_, h2⟩
      refine ⟨B.map ρ.toEmbedding ∪ B₂, x₂, m₂, ?_, .step hs' hex,
        Finset.disjoint_union_left.2 ⟨hdF, hF₂⟩,
        fun q hq hg => ⟨(hsub q (hI.step_sub hs' hq hg) hg).1, hconc q hq hg⟩⟩
      -- the outcome is fixed by `ρ`
      have hfix : ρ • Res.mk (B ∪ B') (x, m') = Res.mk (B ∪ B') (x, m') :=
        smul_eq_of_fixes_supp fun b hb => by
          rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at hb
          exact hfix' b hb.2.1 (Finset.mem_union_right _ hb.1)
      rw [← hfix, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
      exact congrArg (Res.nu (B.map ρ.toEmbedding)) heq

theorem RInv.proof_exits_avoid {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (hI : RInv R sem t₀ g D c m σ) (h : RPoolExits R.MR c m B x m') (F : Finset 𝔸) :
    ∃ B₁ x₁ m₁, Res.mk B (x, m') = Res.mk B₁ (x₁, m₁) ∧ RPoolExits R.MR c m B₁ x₁ m₁ ∧
      Disjoint B₁ F ∧ ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ := by
  obtain ⟨n, hn⟩ := h.exitsN
  obtain ⟨B₁, x₁, m₁, heq, hex, hd, hsub⟩ := RInv.proof_exitsN_avoid F n D c m σ B x m' hI hn
  exact ⟨B₁, x₁, m₁, heq, hex, hd, fun q hq hg => (hsub q hq hg).1⟩

variable [Nonempty Fml] {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

omit [Nonempty Fml] in
theorem proof_safeRet_rinv {p g : Mem} (hs : SafeRetRev M sem D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hj : Join p g m) (hcur : R.Cur V p) (t₀ : 𝔸) :
    RInv R sem t₀ ((R.erase g, emp) : Part 𝔸 W Fml) (insert t₀ D)
      (St.init (Tree.forget c), Views.init V) m
      (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml)) := by
  have hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) (insert t₀ D) c
      ((R.erase p, emp) : Part 𝔸 W Fml) :=
    SafeDRev.weaken hs (Finset.subset_insert _ _) (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl)
  have hF : FitsAt sem (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml) : Cfg 𝔸 S W Fml X)
      ((R.erase g, emp) : Part 𝔸 W Fml) (R.erase m, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed ⟨R.erase_join hj, join_emp emp⟩
  exact RInv.init (R := R) (V := V) hs' hF (fun a ha => (Finset.notMem_empty a ha).elim)
    (Finset.mem_insert_self _ _) (R.curAt_of_cur ⟨g, join_comm hj⟩ hcur)

omit [Nonempty Fml] in
theorem proof_safeRet_exits_frame {p g : Mem}
    (hs : SafeRetRev M sem D c ((R.erase p, emp) : Part 𝔸 W Fml)) (hj : Join p g m)
    (hcur : R.Cur V p) {B : Finset 𝔸} {x : X} {m' : Mem}
    (hex : RPoolExits R.MR (St.init (Tree.forget c), Views.init V) m B x m') (F : Finset 𝔸) :
    ∃ B₁ x₁ p' m₁, Res.mk B (x, m') = Res.mk B₁ (x₁, m₁) ∧
      RPoolExits R.MR (St.init (Tree.forget c), Views.init V) m B₁ x₁ m₁ ∧ Disjoint B₁ F ∧
      Join p' g m₁ := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  obtain ⟨B₁, x₁, m₁, heq, hex₁, hd, hsub⟩ := (proof_safeRet_rinv hs hj hcur t₀).proof_exits_avoid hex F
  obtain ⟨p', hj'⟩ := hsub g ⟨p, hj⟩ ⟨emp, join_comm (join_emp _)⟩
  exact ⟨B₁, x₁, p', m₁, heq, hex₁, hd, hj'⟩

end RAV

end SSA
