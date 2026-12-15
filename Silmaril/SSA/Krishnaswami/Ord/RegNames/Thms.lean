module

public import Silmaril.SSA.Krishnaswami.Ord.RegNames.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.RegNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

section Names

variable {T : S.Ty → Type} {Γ₁ Γ₂ Γ₃ : Ctx S} {ν₁ : ∀ ⦃A : S.Ty⦄, Var Γ₁ A → T A}
  {ν₂ : ∀ ⦃A : S.Ty⦄, Var Γ₂ A → T A} {ν₃ : ∀ ⦃A : S.Ty⦄, Var Γ₃ A → T A}

/-- There is a name-preserving renaming when the names of the source are names of the target. -/
theorem exists_NP (h : names ν₁ ⊆ names ν₂) : ∃ σ : Ren Γ₁ Γ₂, NP ν₁ ν₂ σ :=
  proof_exists_NP h

end Names

section Ch

variable {N₀ N₁ N₂ R : Ctx S}

theorem catCh_appL (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var N₀ A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var N₀ A) {A : S.Ty} (y : Var N₂ A) :
    catCh ch₂ ch₁ y.appL = ch₂ y :=
  proof_catCh_appL ch₂ ch₁ y

theorem catCh_appR (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var N₀ A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var N₀ A) {A : S.Ty} (x : Var N₁ A) :
    catCh ch₂ ch₁ (Var.appR N₂ x) = ch₁ x :=
  proof_catCh_appR ch₂ ch₁ x

end Ch

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L}

/-! ## Names of label contexts -/

section Lab

variable {Ks Ks' C C' N₁ N₂ : Ctx S}

theorem labName_appL (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) {A : S.Ty} (c : Var C A) :
    P.labName C ch ν c.appL = .blk (ch c) :=
  proof_labName_appL ch ν c

theorem labName_appR (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) {A : S.Ty} (k : Var Ks A) :
    P.labName C ch ν (Var.appR C k) = ν k :=
  proof_labName_appR ch ν k

theorem NP_appLift {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {ν' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A}
    {lam : Ren Ks Ks'} (h : NP ν ν' lam) :
    NP (P.labName C ch ν) (P.labName C ch ν') (Ren.appLift C lam) :=
  proof_NP_appLift h

theorem NP_appMap {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A} (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A)
    {π : Ren C C'} (hπ : ∀ ⦃A : S.Ty⦄ (c : Var C A), ch' (π c) = ch c) :
    NP (P.labName C ch ν) (P.labName C' ch' ν) (Ren.appMap Ks π) :=
  proof_NP_appMap ν hπ

theorem NP_appR (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) : NP ν (P.labName C ch ν) (Ren.appR C) :=
  fun _ k => labName_appR ch ν k

theorem NP_assocInv (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var P.N A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var P.N A) (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    NP (P.labName N₂ ch₂ (P.labName N₁ ch₁ ν)) (P.labName (N₂ ++ N₁) (catCh ch₂ ch₁) ν)
      (Ren.assocInv N₂) :=
  proof_NP_assocInv ch₂ ch₁ ν

theorem NP_assoc (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var P.N A)
    (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var P.N A) (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    NP (P.labName (N₂ ++ N₁) (catCh ch₂ ch₁) ν) (P.labName N₂ ch₂ (P.labName N₁ ch₁ ν))
      (Ren.assoc N₂) :=
  proof_NP_assoc ch₂ ch₁ ν

/-- The names of `K'` are distinct when those of `K` are, the children are listed once, and no child
is a label of `K`. -/
theorem Inj_labName {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A}
    (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c') (hν : Inj ν)
    (hd : ∀ ⦃A : S.Ty⦄ (c : Var C A) (k : Var Ks A), ν k ≠ .blk (ch c)) :
    Inj (P.labName C ch ν) :=
  proof_Inj_labName hinj hν hd

end Lab

/-! ## Names of scopes -/

section Scope

variable {Γs Γs' : Ctx S}

theorem scopeName_extR (n : P.Node) (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) {A : S.Ty}
    (y : Var (P.bnd n) A) : P.scopeName n ν (Var.extR y) = .bnd n y :=
  proof_scopeName_extR n ν y

theorem scopeName_extL_appL (n : P.Node) (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) {A : S.Ty}
    (e : Var (ent n) A) : P.scopeName n ν (Var.extL e.appL) = P.entName n e :=
  proof_scopeName_extL_appL n ν e

theorem scopeName_extL_appR (n : P.Node) (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) {A : S.Ty}
    (x : Var Γs A) : P.scopeName n ν (Var.extL (Var.appR (ent n) x)) = ν x :=
  proof_scopeName_extL_appR n ν x

theorem NP_scope (n : P.Node) {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    {ν' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {σ : Ren Γs Γs'} (h : NP ν ν' σ) :
    NP (P.scopeName n ν) (P.scopeName n ν') (extLift (P.bnd n) (Ren.appLift (ent n) σ)) :=
  proof_NP_scope n h

/-- The weakening by the parameter and the bindings of a block preserves names. -/
theorem NP_wkExt (ℓ : Lab P.N) (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) :
    NP ν (P.scopeName (some ℓ) ν) (wkExt ℓ.1 (P.bnd (some ℓ))) :=
  fun _ x => scopeName_extL_appR (some ℓ) ν x

theorem ent_var_eq (n : P.Node) {A : S.Ty} (e e' : Var (ent n) A) : e = e' :=
  proof_ent_var_eq n e e'

theorem entName_ne_bnd (n m : P.Node) {A : S.Ty} (e : Var (ent n) A) (y : Var (P.bnd m) A) :
    P.entName n e ≠ .bnd m y :=
  proof_entName_ne_bnd n m e y

/-- The names of the scope `Γ, x : A, Δ` are distinct when those of `Γ` are and `Γ` has none of the
variables that `n` binds. -/
theorem Inj_scopeName (n : P.Node) {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} (hν : Inj ν)
    (hd : Disjoint (names ν) (P.flow.bound n)) : Inj (P.scopeName n ν) :=
  proof_Inj_scopeName n hν hd

end Scope

variable {keep : Lab P.N → Prop}

section Enum

variable {C C' N₁ N₂ R Ks : Ctx S} {X X₁ X₂ : Set (P.KLab keep)}

/-- Every set of blocks can be listed. -/
theorem Enum.exists (X : Set (P.KLab keep)) :
    ∃ (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A), Enum C ch X := by
  obtain ⟨C, ch, hinj, hq, hsurj⟩ := exists_enum P.N
    fun A x => ∃ hk : keep ⟨A, x⟩, (⟨⟨A, x⟩, hk⟩ : P.KLab keep) ∈ X
  exact ⟨C, ch, hinj, hq, fun x hx => hsurj x.1.2 ⟨x.2, hx⟩⟩

/-- The children of an instance of the rule dom. -/
theorem Enum.of_dom {par : P.KLab keep → Option (P.KLab keep)} {n : Option (P.KLab keep)}
    {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩)
    (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n)
    (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c')
    (hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2) :
    Enum C ch {x | par x = n} :=
  ⟨hinj, fun _ c => ⟨hk c, hpar c⟩, hsurj⟩

/-- A list of some of the blocks of another list maps into it. -/
theorem Enum.map {X' : Set (P.KLab keep)} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A} (h : Enum C ch X) (h' : Enum C' ch' X')
    (hsub : X ⊆ X') : ∃ π : Ren C C', ∀ ⦃A : S.Ty⦄ (c : Var C A), ch' (π c) = ch c :=
  Enum.proof_map h h' hsub

/-- Two lists of the same blocks are related by a map of labels. -/
theorem Enum.bij {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A} (h : Enum C ch X) (h' : Enum C' ch' X) :
    ∃ π : Ren C C', ∀ ⦃A : S.Ty⦄ (c : Var C A), ch' (π c) = ch c :=
  h.map h' subset_rfl

theorem Enum.mem_of_eq {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (h : Enum C ch X) {A : S.Ty}
    (c : Var C A) {y : Var P.N A} (hy : keep ⟨A, y⟩) (e : y = ch c) :
    (⟨⟨A, y⟩, hy⟩ : P.KLab keep) ∈ X := by
  subst e
  exact (h.mem c).2

theorem Enum.cat {ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var P.N A}
    {ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var P.N A} (h₂ : Enum N₂ ch₂ X₂) (h₁ : Enum N₁ ch₁ X₁)
    (hd : Disjoint X₂ X₁) : Enum (N₂ ++ N₁) (catCh ch₂ ch₁) (X₂ ∪ X₁) :=
  Enum.proof_cat h₂ h₁ hd

theorem Enum.cons {ch : ∀ ⦃A : S.Ty⦄, Var R A → Var P.N A} (h : Enum R ch X) (b : P.KLab keep)
    (hb : b ∉ X) : Enum (b.1.1 :: R) (consCh b.1.2 ch) (insert b X) :=
  Enum.proof_cons h b hb

/-- The names of `K'`, for children that list `X`. -/
theorem Enum.names_labName {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (h : Enum C ch X)
    (ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    names (P.labName C ch ν) = names ν ∪ (P.flowOn keep).lab '' X :=
  Enum.proof_names_labName h ν

theorem Enum.inj_labName {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (h : Enum C ch X)
    {ν : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} (hν : Inj ν)
    (hd : ∀ x ∈ X, (P.flowOn keep).lab x ∉ names ν) : Inj (P.labName C ch ν) :=
  Enum.proof_inj_labName h hν hd

end Enum

section Good

variable {Γ₀ K₀ K₁ C : Ctx S} {par : P.KLab keep → Option (P.KLab keep)}

/-- The inputs and the exits are good at `main`. -/
theorem Good.root (par : P.KLab keep → Option (P.KLab keep)) :
    Good par none P.inpName P.exitName := by
  refine ⟨fun A x y h => GVar.inp.inj h, fun A x y h => GLab.exit.inj h, fun m _ => ?_,
    fun c _ => (P.flowOn keep).lab_exit c⟩
  exact Set.disjoint_left.2 fun x hx hb => (P.flowOn keep).inp_disj hx hb

/-- A child of `n` is read in the scope of `n` with the bindings of `n`, and in any labels with
distinct names that have no block strictly below the child. -/
theorem Good.child {n : Option (P.KLab keep)} {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (hroot : Rooted par) (hg : Good par n ν₀ νK₀)
    {x : P.KLab keep} (hx : par x = n) {νK₁ : ∀ ⦃A : S.Ty⦄, Var K₁ A → P.LabName A}
    (hinj : Inj νK₁)
    (hK₁ : ∀ c, SAnc par (some x) (some c) → (P.flowOn keep).lab c ∉ names νK₁) :
    Good par (some x) (P.scopeName (n.map Subtype.val) ν₀) νK₁ :=
  Good.proof_child hroot hg hx hinj hK₁

/-- A child of `n` is read in the scope of `n` with the bindings of `n`, and in the labels of `n`
with the children of `n`. -/
theorem Good.child_dom {n : Option (P.KLab keep)} {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (hroot : Rooted par) (hg : Good par n ν₀ νK₀)
    {x : P.KLab keep} (hx : par x = n) {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    (hE : Enum C ch {y | par y = n}) :
    Good par (some x) (P.scopeName (n.map Subtype.val) ν₀) (P.labName C ch νK₀) :=
  Good.proof_child_dom hroot hg hx hE

end Good

end Iface

end SSA.Ord
