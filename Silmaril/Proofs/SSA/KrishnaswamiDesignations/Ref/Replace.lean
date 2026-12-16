module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Replace.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Replace.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l : S.LTy}

theorem proof_exists_name (hsurj : Function.Surjective I.ofName) (y : I.ty (.base I.loc))
    (D : Finset 𝔸) (hy : Disjoint (supp (𝔸 := 𝔸) y) D) : ∃ x : 𝔸, I.ofName x = y ∧ x ∉ D := by
  obtain ⟨x, rfl⟩ := hsurj y
  by_cases hx : x ∈ supp (𝔸 := 𝔸) (I.ofName x)
  · exact ⟨x, rfl, Finset.disjoint_left.1 hy hx⟩
  · have h0 : supp (𝔸 := 𝔸) (I.ofName x) = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
      have hcx := supp_ofName_subset x hc
      rw [Finset.mem_singleton] at hcx
      exact hx (hcx ▸ hc)
    obtain ⟨x', hx'⟩ := Infinite.exists_notMem_finset D
    refine ⟨x', ?_, hx'⟩
    have h1 : FinPerm.swap x x' • I.ofName x = I.ofName x :=
      smul_eq_of_fixes_supp fun c hc => by rw [h0] at hc; simp at hc
    rw [← I.ofName_smul, FinPerm.swap_apply_left] at h1
    exact h1

namespace NoChoice

variable {A B : S.Ty} {Q : Assn I♭ (A :: B :: Γ)}

theorem proof_eq (h : NoChoice Q) {δ : I.env (B :: Γ)} {a a' : I.ty A} {q q' : W}
    (hq : q ∈ Q.sat (δ, a)) (hq' : q' ∈ Q.sat (δ, a')) : a = a' ∧ q = q' := by
  obtain rfl := h.heap δ a a' q q' hq hq'
  exact ⟨h.val δ (join_comm (join_emp q)) (join_comm (join_emp q)) hq hq', rfl⟩

theorem proof_supp_subset_fam (h : NoChoice Q) {δ : I.env (B :: Γ)} {a : I.ty A} {q : W}
    (hq : q ∈ Q.sat (δ, a)) : supp (𝔸 := 𝔸) (a, q) ⊆ supp (Q.fam δ) :=
  supp_subset fun π hπ => by
    have h1 : π • q ∈ (π • Q.fam δ).sat (π • a) := Fam.mem_smul_sat.2 hq
    rw [smul_eq_of_fixes_supp hπ] at h1
    obtain ⟨e1, e2⟩ := h.proof_eq (δ := δ) h1 hq
    show (π • a, π • q) = (a, q)
    rw [e1, e2]

end NoChoice

section Spec

variable {A : S.Ty} {Q : Assn I♭ (A :: .base I.loc :: Γ)}

theorem NoChoice.proof_supp_le (h : NoChoice Q) {γ : I.env Γ} {y : 𝔸} {a : I.ty A} {q : W}
    (hq : q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ))) :
    supp (𝔸 := 𝔸) (a, q) ⊆ supp γ ∪ {y} := by
  refine (h.proof_supp_subset_fam hq).trans ((supp_fam_subset Q _).trans ?_)
  rw [supp_prod]
  exact Finset.union_subset_union_right (supp_ofName_subset y)

theorem NoChoice.proof_supp_out_le (hW1 : NomSepAlg.W1 𝔸 W) (h : NoChoice Q) {γ : I.env Γ} {y : 𝔸}
    {a : I.ty A} {q v wq : W}
    (hq : q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ))) (hj : Join v q wq) :
    supp (𝔸 := 𝔸) (a, wq) ⊆ supp γ ∪ {y} ∪ supp v := by
  intro c hc
  rw [supp_prod, hW1 _ _ _ hj, Finset.mem_union, Finset.mem_union] at hc
  have hsub := h.proof_supp_le hq
  rw [supp_prod] at hsub
  rcases hc with hc | hc | hc
  · exact Finset.mem_union_left _ (hsub (Finset.mem_union_left _ hc))
  · exact Finset.mem_union_right _ hc
  · exact Finset.mem_union_left _ (hsub (Finset.mem_union_right _ hc))

theorem NoChoice.proof_sdiff_eq (h : NoChoice Q) {δ : I.env (.base I.loc :: Γ)} {a : I.ty A} {q : W}
    (hq : q ∈ Q.sat (δ, a)) : supp (𝔸 := 𝔸) (a, q) \ supp (Q.fam δ) = ∅ :=
  Finset.sdiff_eq_empty_iff_subset.2 (h.proof_supp_subset_fam hq)

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

omit hE hI in
theorem proof_specOut_canon (hnc : NoChoice Q) {γ : I.env Γ} {v : W} {o : Res 𝔸 (I.ty A × W)}
    (ho : o ∈ specOut Q γ v) : ∃ (y : 𝔸) (a : I.ty A) (q wq : W), y ∉ supp (𝔸 := 𝔸) γ ∧
      y ∉ supp (𝔸 := 𝔸) v ∧ q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ)) ∧
      Join v q wq ∧ o = Res.mk {y} (a, wq) := by
  obtain ⟨B, y, w', o', hex, hBγ, ⟨a, q, wq, hq, hj, -, rfl⟩, rfl⟩ := ho
  obtain ⟨rfl, hyB, hBw⟩ := exits_new hex
  have hq' : q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ)) := hq
  refine ⟨y, a, q, wq, Finset.disjoint_left.1 hBγ hyB, Finset.disjoint_left.1 hBw hyB, hq', hj, ?_⟩
  rw [hnc.proof_sdiff_eq hq', Res.nu_mk, Finset.union_empty]
  refine Res.mk_congr fun c hc => ⟨fun hcB => ?_, fun hcy => ?_⟩
  · have h1 := hnc.proof_supp_out_le hW1 hq' hj hc
    rw [Finset.mem_union, Finset.mem_union] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd h1 (Finset.disjoint_left.1 hBγ hcB)
    · exact h1
    · exact absurd h1 (Finset.disjoint_left.1 hBw hcB)
  · rw [Finset.mem_singleton] at hcy
    exact hcy ▸ hyB

omit hE hI hW1 in
theorem proof_specOut_intro (hnc : NoChoice Q) {γ : I.env Γ} {v : W} {y : 𝔸} {a : I.ty A} {q wq : W}
    (hyγ : y ∉ supp (𝔸 := 𝔸) γ) (hyv : y ∉ supp (𝔸 := 𝔸) v)
    (hq : q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ))) (hj : Join v q wq) :
    Res.mk {y} (a, wq) ∈ specOut Q γ v := by
  have hex : I.M.Exits (I.new : I.T 𝔸) v {y} y v := Machine.exits_op_iff.2
    ⟨newSet v, rfl, ⟨y, hyv, rfl⟩, by
      show ({y} : Finset 𝔸) ⊆ supp (𝔸 := 𝔸) ((y, v) : 𝔸 × W)
      rw [supp_prod, supp_name]
      exact Finset.subset_union_left, by
      show Disjoint _ (supp (𝔸 := 𝔸) (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W))
      rw [supp_newA]
      exact Finset.disjoint_empty_right _, Finset.disjoint_singleton_left.2 hyv⟩
  refine ⟨{y}, y, v, Res.mk ∅ (a, wq), hex, Finset.disjoint_singleton_left.2 hyγ, ?_, ?_⟩
  · refine ⟨a, q, wq, hq, hj, ?_, ?_⟩
    · rw [hnc.proof_sdiff_eq hq]
      exact Finset.disjoint_empty_left _
    · rw [hnc.proof_sdiff_eq hq]
  · rw [Res.nu_mk, Finset.union_empty]

omit hE hI in
theorem proof_spec_unique (hnc : NoChoice Q) {γ : I.env Γ} {v : W} {y₁ y₂ : 𝔸} {a₁ a₂ : I.ty A}
    {q₁ q₂ wq₁ wq₂ : W} (h₁γ : y₁ ∉ supp (𝔸 := 𝔸) γ) (h₁v : y₁ ∉ supp (𝔸 := 𝔸) v)
    (h₂γ : y₂ ∉ supp (𝔸 := 𝔸) γ) (h₂v : y₂ ∉ supp (𝔸 := 𝔸) v)
    (hq₁ : q₁ ∈ Q.sat (((γ, I.ofName y₁), a₁) : I.env (A :: .base I.loc :: Γ)))
    (hj₁ : Join v q₁ wq₁)
    (hq₂ : q₂ ∈ Q.sat (((γ, I.ofName y₂), a₂) : I.env (A :: .base I.loc :: Γ)))
    (hj₂ : Join v q₂ wq₂) :
    (Res.mk {y₁} (a₁, wq₁) : Res 𝔸 (I.ty A × W)) = Res.mk {y₂} (a₂, wq₂) := by
  let π : FinPerm 𝔸 := FinPerm.swap y₁ y₂
  have hfix : ∀ c : 𝔸, c ≠ y₁ → c ≠ y₂ → π c = c := fun c h1 h2 =>
    FinPerm.swap_apply_of_ne_of_ne h1 h2
  have hγ : π • γ = γ := smul_eq_of_fixes_supp fun c hc =>
    hfix c (fun e => h₁γ (e ▸ hc)) fun e => h₂γ (e ▸ hc)
  have hv : π • v = v := smul_eq_of_fixes_supp fun c hc =>
    hfix c (fun e => h₁v (e ▸ hc)) fun e => h₂v (e ▸ hc)
  have hq' := Q.smul_mem π _ q₁ hq₁
  have e : π • (((γ, I.ofName y₁), a₁) : I.env (A :: .base I.loc :: Γ)) =
      ((γ, I.ofName y₂), π • a₁) := by
    show ((π • γ, π • I.ofName y₁), π • a₁) = _
    rw [hγ, ← I.ofName_smul]
    show ((γ, I.ofName (FinPerm.swap y₁ y₂ y₁)), π • a₁) = _
    rw [FinPerm.swap_apply_left]
  rw [e] at hq'
  obtain ⟨ea, eq⟩ := hnc.proof_eq hq' hq₂
  have hwq : π • wq₁ = wq₂ := by
    have := NomSepAlg.join_smul π hj₁
    rw [hv, eq] at this
    exact join_func this hj₂
  have hsub := hnc.proof_supp_out_le hW1 hq₁ hj₁
  have hne : ∀ c ∈ supp (𝔸 := 𝔸) (a₁, wq₁), c ≠ y₁ → c ≠ y₂ := fun c hc h1 e => by
    have h2 := hsub hc
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at h2
    rcases h2 with (h2 | h2) | h2
    · exact h₂γ (e ▸ h2)
    · exact h1 h2
    · exact h₂v (e ▸ h2)
  refine Res.mk_eq_mk.2 ⟨π, ?_, fun c hc => ⟨fun hc1 => ?_, ⟨fun hc1 => ?_, fun hc2 => ?_⟩⟩⟩
  · show (π • a₁, π • wq₁) = (a₂, wq₂)
    rw [ea, hwq]
  · have h1 : c ≠ y₁ := fun e => hc1 (by show c ∈ ({y₁} : Finset 𝔸); rw [e]; exact Finset.mem_singleton_self _)
    exact hfix c h1 (hne c hc h1)
  · have h1 : c = y₁ := Finset.mem_singleton.1 hc1
    show π c ∈ ({y₂} : Finset 𝔸)
    rw [h1]
    show FinPerm.swap y₁ y₂ y₁ ∈ ({y₂} : Finset 𝔸)
    rw [FinPerm.swap_apply_left]
    exact Finset.mem_singleton_self _
  · show c ∈ ({y₁} : Finset 𝔸)
    rw [Finset.mem_singleton]
    by_contra h1
    have h2 := hne c hc h1
    have h3 : π c ∈ ({y₂} : Finset 𝔸) := hc2
    rw [hfix c h1 h2, Finset.mem_singleton] at h3
    exact h2 h3

end

end Spec

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem proof_outIs_specTm {A : S.Ty} {P : Assn I♭ Γ} {Q : Assn I♭ (A :: .base I.loc :: Γ)}
    (hP : ∀ γ, (P.sat γ).Subsingleton) (γ : I.env Γ) {p₀ fg w : W} (hp : p₀ ∈ P.sat γ)
    (hjw : Join p₀ fg w) : I.M.OutIs ((RTm.specTm P Q).den γ) w (specOut Q γ fg) := by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  let u : I.ty .unit := PUnit.unit
  let 𝓟 : Fam 𝔸 (I.ty .unit) W := (P.wk (A := .unit)).fam γ
  let it : RTm I♭ (.base I.loc :: .unit :: Γ) (.arr A) .reg :=
    .inhale A (Q.ren Ren.wk.lift.lift) (RTm.exit (.var .z))
  let nt : RTm I♭ (.unit :: Γ) (.arr A) .reg := .new it
  have eit : ∀ y : 𝔸, it.den (((γ, u), I.ofName y) : I.env (.base I.loc :: .unit :: Γ)) =
      I.inhale A (Q.fam ((γ, I.ofName y) : I.env (.base I.loc :: Γ))) := fun y => by
    show Tree.bind (I.inhale A ((Q.ren (Ren.wk (A := .unit)).lift.lift).fam
      (((γ, u), I.ofName y) : I.env (.base I.loc :: .unit :: Γ))))
      (fun x => Tree.ret (I.val (.var .z)
        ((((γ, u), I.ofName y), x) : I.env (A :: .base I.loc :: .unit :: Γ)))) = _
    rw [RTm.fam_ren, I.renEnv_lift, I.renEnv_wk]
    have e : (fun x : I.ty A => (Tree.ret (I.val (.var .z)
        ((((γ, u), I.ofName y), x) : I.env (A :: .base I.loc :: .unit :: Γ))) :
        I.T (I.ty A))) = Tree.ret := by
      funext x
      rw [I.val_var]
      rfl
    rw [e, Tree.bind_ret]
  have hD : supp (𝔸 := 𝔸) ((γ, u) : I.env (.unit :: Γ)) ⊆ supp γ := by
    rw [supp_cons]
    refine Finset.union_subset (Finset.Subset.refl _) ?_
    have hu : supp (𝔸 := 𝔸) (u : I.ty .unit) ⊆ ∅ := supp_subset fun _ _ => rfl
    exact hu.trans (Finset.empty_subset _)
  have hsnew : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (I.new : I.T 𝔸) := fun π _ => I.smul_new π
  have hnew : I.M.OutIs I.new fg (newSet fg) := Machine.outIs_op rfl
  have hR : I.M.OutIs (nt.den ((γ, u) : I.env (.unit :: Γ))) fg (specOut Q γ fg) :=
    Machine.OutIs.bind hM hN hsnew
      (funSupports_cont it ((γ, u) : I.env (.unit :: Γ)) I.ofName fun π x => I.ofName_smul π x)
      hnew (supp γ) hD
      (O' := fun _ y w' => inhaleSet (Q.fam ((γ, I.ofName y) : I.env (.base I.loc :: Γ))) w')
      (fun B y w' _ _ => by
        show I.M.OutIs (it.den (((γ, u), I.ofName y) : I.env (.base I.loc :: .unit :: Γ))) w' _
        rw [eit y]
        exact Machine.outIs_op rfl)
  have hdet : 𝓟.Determinate := fun _ _ p₁ _ p₂ a₁ a₂ j1 j2 h1 h2 => by
    have e : p₁ = p₂ := hP γ h1 h2
    subst e
    exact ⟨rfl, join_cancel j1 j2⟩
  refine hR.of_out_eq ?_
  exact Machine.out_op_bind_uniq hM hN (a := exhA (actSigOf S I.base) (.unit : S.Ty) 𝓟)
    (x := (u : I.ty .unit)) (funSupports_cont nt γ id fun _ _ => rfl) (by
      show orFault (exhaleSet (A := I.ty .unit) 𝓟 w) = _
      rw [exhaleSet_eq hdet (join_comm hjw) hp hW1, orFault_singleton]
      rfl)

theorem AgreeReg.proof_replace (hsurj : Function.Surjective I.ofName) {A : S.Ty} {P F : Assn I♭ Γ}
    {Q : Assn I♭ (A :: .base I.loc :: Γ)} {c : RTm I♭ Γ (.arr A) .reg} {ε φ : Fx}
    (hc : ValidReg .tot (.arr A (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) φ) c P ε)
    (hnb : ε.nb) (hP : ∀ γ, (P.sat γ).Subsingleton) (hnc : NoChoice Q)
    (r : RTm I♭ (A :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) c)
      (.exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift)
        ((r.ren Ren.wk.lift).ren Ren.wk.lift)))) (P.star F) := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  let K : LTyR I♭ Γ (.arr A) := .arr A (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) φ
  have hag : I.M.Agree (c.den γ) ((RTm.specTm P Q).den γ) ((P.star F).sat γ) := by
    rintro h ⟨p₀, f, hp, -, hj0⟩ g w hj
    obtain ⟨fg, -, hjw⟩ := join_assoc hj0 hj
    have hRw := proof_outIs_specTm hE hI hW1 (Q := Q) hP γ hp hjw
    have hT := (hc γ).1
    have htot := hT.2 p₀ hp fg w hjw
    obtain ⟨hnf, hsome, hsup⟩ := (hc γ).holds.2.2.2 hnb p₀ hp fg w hjw
    have hp₀ : supp (𝔸 := 𝔸) p₀ ⊆ supp γ := supp_subset fun π hπ =>
      hP γ (by have := P.smul_mem π γ p₀ hp; rwa [smul_eq_of_fixes_supp hπ] at this) hp
    have claim : ∀ o, I.M.ExitsTo (c.den γ) w o → o ∈ specOut Q γ fg := by
      rintro o ⟨B, x, w', hex, rfl⟩
      obtain ⟨B₁, x₁, w₁, hex₁, heq, hdis⟩ :=
        hex.exists_rep_disjoint hM (supp γ ∪ supp p₀ ∪ supp fg)
      rw [heq]
      have hB₁γ : Disjoint B₁ (supp (𝔸 := 𝔸) γ) :=
        hdis.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
      have hB₁fg : Disjoint B₁ (supp (𝔸 := 𝔸) fg) := hdis.mono_right Finset.subset_union_right
      obtain ⟨h₁, hj₁, hmem⟩ := hT.1.exits (K.supports_post γ) hp hjw hex₁
        (Finset.disjoint_union_right.2 ⟨hB₁fg, hB₁γ⟩)
      have hmem' : ∃ y : I.ty (.base I.loc),
          h₁ ∈ (Q.ren Ren.swap).sat (((γ, x₁), y) : I.env (.base I.loc :: A :: Γ)) ∧
          Disjoint (supp (𝔸 := 𝔸) y) (supp γ) := hmem
      obtain ⟨y, hqy, hfr⟩ := hmem'
      have hqy' : h₁ ∈ Q.sat (I.renEnv Ren.swap
          (((γ, x₁), y) : I.env (.base I.loc :: A :: Γ))) := hqy
      rw [I.renEnv_swap] at hqy'
      obtain ⟨l', rfl, hl'γ⟩ := proof_exists_name hsurj y (supp γ) hfr
      obtain ⟨h'', hj'', hs⟩ := hsup B₁ x₁ w₁ hex₁ hdis
      have e : h'' = h₁ := join_cancel hj'' hj₁
      rw [e] at hs
      have hs' : supp (𝔸 := 𝔸) (x₁, h₁) ⊆ supp γ ∪ B₁ := hs.trans (by
        intro b hb
        simp only [Finset.mem_union] at hb ⊢
        rcases hb with (hb | hb) | hb
        · exact Or.inl hb
        · exact Or.inl (hp₀ hb)
        · exact Or.inr hb)
      have key : ∃ y : 𝔸, y ∉ supp (𝔸 := 𝔸) γ ∧ y ∉ supp (𝔸 := 𝔸) fg ∧
          h₁ ∈ Q.sat (((γ, I.ofName y), x₁) : I.env (A :: .base I.loc :: Γ)) := by
        by_cases hl : l' ∈ supp (𝔸 := 𝔸) fg
        · have hl1 : l' ∉ supp (𝔸 := 𝔸) (x₁, h₁) := fun hcn => by
            rcases Finset.mem_union.1 (hs' hcn) with h | h
            · exact hl'γ h
            · exact Finset.disjoint_left.1 hB₁fg h hl
          obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
            (supp (𝔸 := 𝔸) γ ∪ supp fg ∪ supp (x₁, h₁))
          simp only [Finset.mem_union, not_or] at hy
          let π : FinPerm 𝔸 := FinPerm.swap l' y
          have hγ : π • γ = γ := smul_eq_of_fixes_supp fun b hb =>
            FinPerm.swap_apply_of_ne_of_ne (fun e => hl'γ (e ▸ hb)) fun e => hy.1.1 (e ▸ hb)
          have hxh : π • ((x₁, h₁) : I.ty A × W) = (x₁, h₁) := smul_eq_of_fixes_supp fun b hb =>
            FinPerm.swap_apply_of_ne_of_ne (fun e => hl1 (e ▸ hb)) fun e => hy.2 (e ▸ hb)
          have hx : π • x₁ = x₁ := congrArg Prod.fst hxh
          have hh : π • h₁ = h₁ := congrArg Prod.snd hxh
          have hmem := Q.smul_mem π _ h₁ hqy'
          have e : π • (((γ, I.ofName l'), x₁) : I.env (A :: .base I.loc :: Γ)) =
              ((γ, I.ofName y), x₁) := by
            show ((π • γ, π • I.ofName l'), π • x₁) = _
            rw [hγ, ← I.ofName_smul, hx]
            show ((γ, I.ofName (FinPerm.swap l' y l')), x₁) = _
            rw [FinPerm.swap_apply_left]
          rw [e, hh] at hmem
          exact ⟨y, hy.1.1, hy.1.2, hmem⟩
        · exact ⟨l', hl'γ, hl, hqy'⟩
      obtain ⟨y, hyγ, hyfg, hql⟩ := key
      have hjfg : Join fg h₁ w₁ := join_comm hj₁
      have hmk : (Res.mk B₁ (x₁, w₁) : Res 𝔸 (I.ty A × W)) = Res.mk {y} (x₁, w₁) :=
        Res.mk_congr fun b hb => ⟨fun hbB => by
          have h1 := hnc.proof_supp_out_le hW1 hql hjfg hb
          rw [Finset.mem_union, Finset.mem_union] at h1
          rcases h1 with (h1 | h1) | h1
          · exact absurd h1 (Finset.disjoint_left.1 hB₁γ hbB)
          · exact h1
          · exact absurd h1 (Finset.disjoint_left.1 hB₁fg hbB), fun hby => by
          rw [Finset.mem_singleton] at hby
          subst hby
          rw [supp_prod, hW1 _ _ _ hj₁, Finset.mem_union, Finset.mem_union] at hb
          have h2 : b ∈ supp (𝔸 := 𝔸) (x₁, h₁) := by
            rw [supp_prod, Finset.mem_union]
            rcases hb with hb | hb | hb
            · exact Or.inl hb
            · exact Or.inr hb
            · exact absurd hb hyfg
          rcases Finset.mem_union.1 (hs' h2) with h3 | h3
          · exact absurd h3 hyγ
          · exact h3⟩
      rw [hmk]
      exact proof_specOut_intro hnc hyγ hyfg hql hjfg
    refine Machine.out_eq_of_exits hnf hRw.1 htot.1 hRw.2.1 fun o =>
      ⟨fun ho => (hRw.2.2 o).2 (claim o ho), fun ho => ?_⟩
    have ho' := (hRw.2.2 o).1 ho
    obtain ⟨o₁, ho₁⟩ := hsome.elim (fun hd => absurd hd htot.1) id
    obtain ⟨y, a, q, wq, h1, h2, h3, h4, rfl⟩ := proof_specOut_canon hW1 hnc ho'
    obtain ⟨y', a', q', wq', h1', h2', h3', h4', e'⟩ := proof_specOut_canon hW1 hnc (claim o₁ ho₁)
    rw [proof_spec_unique hW1 hnc h1 h2 h1' h2' h3 h4 h3' h4', ← e']
    exact ho₁
  have key := Machine.Agree.prefix hM hN (c.supports_den γ) ((RTm.specTm P Q).supports_den γ)
    (funSupports_cont r γ id fun _ _ => rfl) hag
  have e₂ : (RTm.exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift)
      ((r.ren Ren.wk.lift).ren Ren.wk.lift)))).den γ =
      Tree.bind ((RTm.specTm P Q).den γ) fun x => r.den (γ, id x) := by
    show Tree.bind (I.exhale .unit ((P.wk (A := .unit)).fam γ)) (fun u => Tree.bind I.new
        fun y : 𝔸 => Tree.bind (I.inhale A ((Q.ren (Ren.wk (A := .unit)).lift.lift).fam
          (((γ, u), I.ofName y) : I.env (.base I.loc :: .unit :: Γ)))) fun x =>
          ((r.ren (Ren.wk (A := .unit)).lift).ren (Ren.wk (A := .base I.loc)).lift).den
            ((((γ, u), I.ofName y), x) : I.env (A :: .base I.loc :: .unit :: Γ))) =
      Tree.bind (Tree.bind (I.exhale .unit ((P.wk (A := .unit)).fam γ)) fun u => Tree.bind I.new
        fun y : 𝔸 => Tree.bind (I.inhale A ((Q.ren (Ren.wk (A := .unit)).lift.lift).fam
          (((γ, u), I.ofName y) : I.env (.base I.loc :: .unit :: Γ)))) fun x =>
          Tree.ret (I.val (.var .z)
            ((((γ, u), I.ofName y), x) : I.env (A :: .base I.loc :: .unit :: Γ))))
        fun x => r.den (γ, id x)
    rw [Tree.bind_assoc]
    congr 1
    funext u
    rw [Tree.bind_assoc]
    congr 1
    funext y
    rw [Tree.bind_assoc]
    congr 1
    funext x
    rw [Tree.ret_bind, RTm.den_ren, I.renEnv_lift, I.renEnv_wk, RTm.den_ren, I.renEnv_lift,
      I.renEnv_wk, I.val_var]
    rfl
  show I.M.Agree (Tree.bind (c.den γ) fun x => r.den (γ, x)) _ _
  rw [e₂]
  exact key

end

end Ref

end SSA.Designated
