module

public import Silmaril.SSA.SignatureRestriction.Segment.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.SignatureRestriction.Runs.Thms
public import Silmaril.SSA.SignatureRestriction.Total.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.SignatureRestriction.Den.Thms
public import Silmaril.SSA.SignatureRestriction.Safety.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms

/-! X4 at Neel Krishnaswami’s typed SC assertions. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "ty" => tyEq (𝔸 := 𝔸) h I.base
local notation "exitEq" => labEq (𝔸 := 𝔸) h I.base
open Designated.SC
open scoped ProdAlg

local notation "mapR" => term h I hf hl T
local notation "mapL" => label h I hf hl T
local notation "mapP" => pre h I hf hl T
local notation "hb" => actionReplies h I hf hl

theorem pre_sat (H : CAssn T₀ Γ) (γ : (I₀).env Γ) :
    (mapP H).sat (elem (env Γ) γ) = H.sat γ := by
  exact congrArg H.sat (env_inverse h I hf hl γ)

theorem label_at (R : LTyR (T₀).parts Γ L) (γ : (I₀).env Γ) (a : (I₀).lab L) :
    (mapL R).at (elem (env Γ) γ) (elem (exitEq L) a) = R.at γ a := by
  induction R with
  | top => exact a.elim
  | arr A H φ =>
    exact (congrArg (mapP H).sat (elem_pair (env Γ) (ty A) γ a).symm).trans
      (pre_sat h I hf hl T H (γ, a))
  | @prod A B R S ih ih' =>
    cases a with
    | inl a => erw [elem_inl (exitEq A) (exitEq B)]; exact ih a
    | inr a => erw [elem_inr (exitEq A) (exitEq B)]; exact ih' a

variable {X Y : NomCat.{0,0} 𝔸}

private theorem shows_tree (e : X = Y) (D : Finset 𝔸) (c d : (T₀).Tr X) (p : Part 𝔸 W T.Fml) :
    Pool.ShowsLe I.Mt T.sem D (tree hb e c) (tree hb e d) p ↔
      Pool.ShowsLe (I₀).Mt (T₀).sem D c d p := by
  cases e
  rw [threadMachine h I hf hl]
  exact showsLe_iff hb

private theorem safe_tree (e : X = Y) (D : Finset 𝔸) (c : (T₀).Tr X) (p : Part 𝔸 W T.Fml)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml))
    (hc : Supports (↑D : Set 𝔸) c)
    (he : ∀ A x r, (elem e x, r) ∈ Q' A ↔ (x, r) ∈ Q A) :
    I.Mt.SafeDRev T.sem Q' (fun _ => ∅) D (tree hb e c) p ↔
      (I₀).Mt.SafeDRev (T₀).sem Q (fun _ => ∅) D c p := by
  cases e
  have eq : Q' = Q := funext fun A => Set.ext fun y => he A y.1 y.2
  subst Q'
  rw [threadMachine h I hf hl]
  exact ⟨safe_back hb hc, safe hb⟩

private theorem all_reg (H : CAssn T₀ Γ)
    {R : (I₀).env Γ → LPart 𝔸 W T.Fml → Finset 𝔸 → Prop}
    {S : I.env (h.ctx Γ) → LPart 𝔸 W T.Fml → Finset 𝔸 → Prop}
    (he : ∀ γ q D, supp γ ⊆ D → (S (elem (env Γ) γ) q D ↔ R γ q D)) :
    (∀ γ, ∀ q ∈ (mapP H).sat γ, ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → S γ q D) ↔
    (∀ γ, ∀ q ∈ H.sat γ, ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → R γ q D) := by
  constructor
  · intro hs γ q hq D hg hp
    apply (he γ q D hg).mp
    exact hs _ q ((pre_sat h I hf hl T H γ).symm ▸ hq) D (by erw [supp_elem]; exact hg) hp
  · intro hr γ q hq D hg hp
    obtain ⟨g, rfl⟩ := (elem_bijective (env Γ)).2 γ
    erw [supp_elem] at hg
    exact (he g q D hg).mpr (hr g q (pre_sat h I hf hl T H g ▸ hq) D hg hp)

theorem poolLeAt_iff (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    PoolLeAt (mapR r) (mapR u) (mapP H) ↔ PoolLeAt r u H := by
  refine all_reg h I hf hl T H ?_
  intro γ q D _
  have hr := den h I hf hl T r γ
  have hu := den h I hf hl T u γ
  erw [← hr, ← hu]
  exact shows_tree h I hf hl T (exitEq L) D _ _ q.1

theorem poolEqAt_iff (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    PoolEqAt (mapR r) (mapR u) (mapP H) ↔ PoolEqAt r u H := by
  rw [poolEqAt_iff_le, poolEqAt_iff_le, poolLeAt_iff, poolLeAt_iff]

theorem safeAt_iff (R : LTyR (T₀).parts Γ L) (γ : (I₀).env Γ) (D : Finset 𝔸)
    (c : (T₀).Tr ((I₀).lab L)) (q : LPart 𝔸 W T.Fml) (hc : Supports (↑D : Set 𝔸) c) :
    SafeAt (mapL R) (elem (env Γ) γ) D (tree hb (exitEq L) c) q ↔ SafeAt R γ D c q := by
  refine safe_tree h I hf hl T (exitEq L) D c q.1 _ _ hc ?_
  intro _ a p
  exact exists_congr fun _ => by erw [label_at h I hf hl T]

theorem validReg_iff (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CValidReg (mapL R) (mapR r) (mapP H) ↔ CValidReg R r H := by
  refine all_reg h I hf hl T H ?_
  intro γ q D hg
  have hr := den h I hf hl T r γ
  erw [← hr]
  exact safeAt_iff h I hf hl T R γ D _ q (supports_mono hg (r.supports_den γ))

variable {K : s.LTy}

private theorem all_lab (H : LTyR (T₀).parts Γ K)
    {R : (I₀).env Γ → (I₀).lab K → LPart 𝔸 W T.Fml → Finset 𝔸 → Prop}
    {S : I.env (h.ctx Γ) → I.lab (h.lty K) → LPart 𝔸 W T.Fml → Finset 𝔸 → Prop}
    (he : ∀ γ a q D, supp γ ∪ supp a ⊆ D →
      (S (elem (env Γ) γ) (elem (exitEq K) a) q D ↔ R γ a q D)) :
    (∀ γ a, ∀ q ∈ (mapL H).at γ a, ∀ D, supp γ ∪ supp a ⊆ D → supp q.1 ⊆ D → S γ a q D) ↔
    (∀ γ a, ∀ q ∈ H.at γ a, ∀ D, supp γ ∪ supp a ⊆ D → supp q.1 ⊆ D → R γ a q D) := by
  constructor
  · intro hs γ a q hq D hg hp
    apply (he γ a q D hg).mp
    exact hs _ _ q ((label_at h I hf hl T H γ a).symm ▸ hq) D
      (by erw [supp_elem, supp_elem]; exact hg) hp
  · intro hr γ a q hq D hg hp
    obtain ⟨g, rfl⟩ := (elem_bijective (env Γ)).2 γ
    obtain ⟨x, rfl⟩ := (elem_bijective (exitEq K)).2 a
    erw [supp_elem, supp_elem] at hg
    exact (he g x q D hg).mpr (hr g x q (label_at h I hf hl T H g x ▸ hq) D hg hp)

theorem lab_support (r : CTm T₀ Γ ξ L (.lab K)) (γ : (I₀).env Γ) (a : (I₀).lab K)
    {D : Finset 𝔸} (hg : supp γ ∪ supp a ⊆ D) : Supports (↑D : Set 𝔸) (r.den γ a) := by
  intro π hπ
  have ha : π • a = a :=
    supp_supports a π (fun x hx => hπ x (hg (Finset.mem_union_right _ hx)))
  exact (r.funSupports_den γ π (fun x hx => hπ x (hg (Finset.mem_union_left _ hx))) a).trans
    (congrArg _ ha)

theorem validLab_iff (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) :
    CValidLab (mapL R) (mapR r) (mapL H) ↔ CValidLab R r H := by
  refine all_lab h I hf hl T H ?_
  intro γ a q D hg
  erw [← den h I hf hl T r γ a]
  exact safeAt_iff h I hf hl T R γ D _ q (lab_support h I hf hl T r γ a hg)

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

local notation "target" => EqSem.pool T hE hI hW hL
local notation "source" => EqSem.pool T₀ (equivariant h I hf hl hE)
  (noInvent h I hf hl hI) hW (localActions h I hf hl hL)

theorem eqReg_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CEqReg target (mapL R) (mapR r) (mapR u) (mapP H) ↔ CEqReg source R r u H := by
  rw [ceqReg_pool_iff, ceqReg_pool_iff, validReg_iff, validReg_iff, poolEqAt_iff]

/-- Refinement as each language's own designated choice equation. -/
theorem refinement_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CEqReg target (mapL R) (CTm.choice (mapR r) (mapR u)) (mapR u) (mapP H) ↔
      CEqReg source R (CTm.choice r u) u H := by
  rw [ceqReg_pool_le_iff, ceqReg_pool_le_iff, validReg_iff, validReg_iff, poolLeAt_iff]

private theorem poolRel_tree (e : X = Y) (D : Finset 𝔸) (c d : (T₀).Tr X) (p : Part 𝔸 W T.Fml)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml))
    (hc : Supports (↑D : Set 𝔸) c) (hd : Supports (↑D : Set 𝔸) d)
    (he : ∀ A x r, (elem e x, r) ∈ Q' A ↔ (x, r) ∈ Q A) :
    PoolRel T Q' (fun _ => ∅) D (tree hb e c) (tree hb e d) p ↔
      PoolRel T₀ Q (fun _ => ∅) D c d p := by
  unfold PoolRel
  refine and_congr (safe_tree h I hf hl T e D c p Q Q' hc he)
    (and_congr (safe_tree h I hf hl T e D d p Q Q' hd he) ?_)
  cases e
  rw [threadMachine h I hf hl]
  change Pool.EquivSRev _ _ _ D (Tree.relabel _ hb c) (Tree.relabel _ hb d) p ↔
    Pool.EquivSRev (I.Mt.restrict _) T.sem _ D c d p
  unfold Pool.EquivSRev
  erw [le_iff hb, le_iff hb]
  exact ⟨fun z => ⟨⟨hc, hd, z.1⟩, ⟨hd, hc, z.2⟩⟩, fun z => ⟨z.1.2.2, z.2.2.2⟩⟩

theorem eqLab_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) :
    CEqLab target (mapL R) (mapR r) (mapR u) (mapL H) ↔ CEqLab source R r u H := by
  refine all_lab h I hf hl T H ?_
  intro γ a q D hg
  erw [← den h I hf hl T r γ a, ← den h I hf hl T u γ a]
  refine poolRel_tree h I hf hl T (exitEq L) D _ _ q.1 _ _
    (lab_support h I hf hl T r γ a hg) (lab_support h I hf hl T u γ a hg) ?_
  intro A x p
  exact and_congr (exists_congr fun _ => by erw [label_at h I hf hl T]) Iff.rfl

private theorem total_tree (e : X = Y) (D : Finset 𝔸) (c : (T₀).Tr X) (p : Part 𝔸 W T.Fml)
    (Q : SSA.PostT 𝔸 W T.Fml X) (Q' : SSA.PostT 𝔸 W T.Fml Y)
    (hc : Supports (↑D : Set 𝔸) c) (m : WithTop ℕ) (O : Finset ℕ)
    (he : ∀ O' A x r, (elem e x, r) ∈ Q' O' A ↔ (x, r) ∈ Q O' A) :
    I.Mt.SafeDTotRev True T.sem T.lvl Q' (fun _ _ => ∅) D (tree hb e c) p m O ↔
      (I₀).Mt.SafeDTotRev True (T₀).sem (T₀).lvl Q (fun _ _ => ∅) D c p m O := by
  cases e
  have eq : Q' = Q := funext fun O' => funext fun A => Set.ext fun y => he O' A y.1 y.2
  subst Q'
  rw [threadMachine h I hf hl]
  exact ⟨fun h' => (total_iff hb).mpr ⟨hc, h'⟩, fun h' => ((total_iff hb).mp h').2⟩

theorem safeAtT_iff (R : LTyR (T₀).parts Γ L) (γ : (I₀).env Γ) (D : Finset 𝔸)
    (c : (T₀).Tr ((I₀).lab L)) (q : LPart 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ)
    (hc : Supports (↑D : Set 𝔸) c) :
    SafeAtT (mapL R) (elem (env Γ) γ) D (tree hb (exitEq L) c) q m O ↔
      SafeAtT R γ D c q m O := by
  refine total_tree h I hf hl T (exitEq L) D c q.1 _ _ hc m O ?_
  intro O' _ a p
  exact and_congr (by erw [label_at h I hf hl T]) Iff.rfl

theorem validRegT_iff (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CValidRegT (mapL R) (mapR r) (mapP H) ↔ CValidRegT R r H := by
  refine all_reg h I hf hl T H ?_
  intro γ q D hg
  erw [← den h I hf hl T r γ]
  exact forall_congr' fun m => forall_congr' fun O =>
    imp_congr_right fun _ => safeAtT_iff h I hf hl T R γ D _ q m O (supports_mono hg (r.supports_den γ))

theorem validLabT_iff (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) :
    CValidLabT (mapL R) (mapR r) (mapL H) ↔ CValidLabT R r H := by
  refine all_lab h I hf hl T H ?_
  intro γ a q D hg
  erw [← den h I hf hl T r γ a]
  exact forall_congr' fun m => forall_congr' fun O =>
    imp_congr_right fun _ => safeAtT_iff h I hf hl T R γ D _ q m O (lab_support h I hf hl T r γ a hg)

/-- The SC safety clause of X1's image. No law on grades is needed for this clause. -/
theorem judgment_safe_iff {E : CEffAlg T₀} {G : CEffAlg T}
    (u : ∀ {Δ : Ctx s}, E.E Δ → G.E (h.ctx Δ)) (j : CJudg T₀ E) :
    ((annotations h I hf hl T).image u j).Safe ↔ j.Safe := by
  cases j with
  | reg μ R r H _ =>
    cases μ
    · exact validReg_iff h I hf hl T R r H
    · exact validRegT_iff h I hf hl T R r H
  | lab μ R r H =>
    cases μ
    · exact validLab_iff h I hf hl T R r H
    · exact validLabT_iff h I hf hl T R r H
  | eqReg _ R r s H => exact and_congr (validReg_iff h I hf hl T R r H) (validReg_iff h I hf hl T R s H)
  | eqLab _ R r s H => exact and_congr (validLab_iff h I hf hl T R r H) (validLab_iff h I hf hl T R s H)

private theorem stuck_tree (e : X = Y) (D : Finset 𝔸) (c d : (T₀).Tr X) (p : Part 𝔸 W T.Fml) :
    Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (tree hb e c) (tree hb e d) p ↔
      Pool.ShowsStuckS (I₀).Mt (T₀).sem (fun _ => ∅) D c d p := by
  cases e
  rw [threadMachine h I hf hl]
  exact showsStuck_iff hb

/-- The one-way comparison includes possible stuckness. No (I0) or typing premise. -/
theorem poolLeAtR_iff (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    PoolLeAtR (mapR r) (mapR u) (mapP H) ↔ PoolLeAtR r u H := by
  refine all_reg h I hf hl T H ?_
  intro γ q D _
  erw [← den h I hf hl T r γ, ← den h I hf hl T u γ]
  exact and_congr (shows_tree h I hf hl T (exitEq L) D _ _ _) (stuck_tree h I hf hl T (exitEq L) D _ _ _)

theorem poolEqAtR_iff (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    PoolEqAtR (mapR r) (mapR u) (mapP H) ↔ PoolEqAtR r u H := by
  rw [poolEqAtR_iff_le, poolEqAtR_iff_le, poolLeAtR_iff, poolLeAtR_iff]

local notation "targetR" => EqSem.poolR T hE hI hW hL
local notation "sourceR" => EqSem.poolR T₀ (equivariant h I hf hl hE)
  (noInvent h I hf hl hI) hW (localActions h I hf hl hL)

theorem eqRegR_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CEqReg targetR (mapL R) (mapR r) (mapR u) (mapP H) ↔ CEqReg sourceR R r u H := by
  rw [ceqReg_poolR_iff, ceqReg_poolR_iff, validReg_iff, validReg_iff, poolEqAtR_iff]

private theorem poolRelR_tree (e : X = Y) (D : Finset 𝔸) (c d : (T₀).Tr X) (p : Part 𝔸 W T.Fml)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml))
    (hc : Supports (↑D : Set 𝔸) c) (hd : Supports (↑D : Set 𝔸) d)
    (he : ∀ A x r, (elem e x, r) ∈ Q' A ↔ (x, r) ∈ Q A) :
    PoolRelR T Q' (fun _ => ∅) D (tree hb e c) (tree hb e d) p ↔
      PoolRelR T₀ Q (fun _ => ∅) D c d p := by
  unfold PoolRelR
  refine and_congr (safe_tree h I hf hl T e D c p Q Q' hc he)
    (and_congr (safe_tree h I hf hl T e D d p Q Q' hd he) ?_)
  cases e
  rw [threadMachine h I hf hl]
  change Pool.EquivR _ _ _ D (Tree.relabel _ hb c) (Tree.relabel _ hb d) p ↔
    Pool.EquivR (I.Mt.restrict _) T.sem _ D c d p
  unfold Pool.EquivR
  erw [leR_iff hb, leR_iff hb]
  exact ⟨fun z => ⟨⟨hc, hd, z.1⟩, ⟨hd, hc, z.2⟩⟩, fun z => ⟨z.1.2.2, z.2.2.2⟩⟩

theorem eqLabR_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) :
    CEqLab targetR (mapL R) (mapR r) (mapR u) (mapL H) ↔ CEqLab sourceR R r u H := by
  refine all_lab h I hf hl T H ?_
  intro γ a q D hg
  erw [← den h I hf hl T r γ a, ← den h I hf hl T u γ a]
  refine poolRelR_tree h I hf hl T (exitEq L) D _ _ q.1 _ _
    (lab_support h I hf hl T r γ a hg) (lab_support h I hf hl T u γ a hg) ?_
  intro A x p
  exact and_congr (exists_congr fun _ => by erw [label_at h I hf hl T]) Iff.rfl

include hI hW in
private theorem teq_tree (e : X = Y) (D : Finset 𝔸) (c d : (T₀).Tr X) (p : Part 𝔸 W T.Fml)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml))
    (hc : Supports (↑D : Set 𝔸) c) (hd : Supports (↑D : Set 𝔸) d)
    (he : ∀ A x r, (elem e x, r) ∈ Q' A ↔ (x, r) ∈ Q A) :
    I.Mt.TEqRev T.sem Q' (fun _ => ∅) D (tree hb e c) (tree hb e d) p ↔
      (I₀).Mt.TEqRev (T₀).sem Q (fun _ => ∅) D c d p := by
  cases e
  have eq : Q' = Q := funext fun A => Set.ext fun y => he A y.1 y.2
  subst Q'
  rw [threadMachine h I hf hl]
  have hI' := Model.mt_noInvent hI hW
  exact ⟨teq_back hb hI' hW hc hd, teq hb hI' hW⟩

include hI hW in
/-- Equality at the type can be tested entirely in the target model. -/
theorem teqAt_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    TEqAt (mapL R) (mapR r) (mapR u) (mapP H) ↔ TEqAt R r u H := by
  refine all_reg h I hf hl T H ?_
  intro γ q D hg
  have hr := den h I hf hl T r γ
  have hu := den h I hf hl T u γ
  erw [← hr, ← hu]
  refine teq_tree h I hf hl T hI hW (exitEq L) D _ _ q.1 _ _
    (supports_mono hg (r.supports_den γ)) (supports_mono hg (u.supports_den γ)) ?_
  intro A x p
  exact and_congr (exists_congr fun _ => by erw [label_at h I hf hl T]) Iff.rfl

local notation "targetT" => EqSem.ofTEq T hE hI hW
local notation "sourceT" => EqSem.ofTEq T₀ (equivariant h I hf hl hE) (noInvent h I hf hl hI) hW

theorem innerReg_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CEqReg targetT (mapL R) (mapR r) (mapR u) (mapP H) ↔ CEqReg sourceT R r u H := by
  rw [ceqReg_ofTEq_iff_teqAt, ceqReg_ofTEq_iff_teqAt]
  exact teqAt_iff h I hf hl T hI hW R r u H

theorem innerLab_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) :
    CEqLab targetT (mapL R) (mapR r) (mapR u) (mapL H) ↔ CEqLab sourceT R r u H := by
  refine all_lab h I hf hl T H ?_
  intro γ a q D hg
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  refine and_congr (iff_of_true (monotone_namesPost _) (monotone_namesPost _)) (and_congr Iff.rfl ?_)
  erw [← den h I hf hl T r γ a, ← den h I hf hl T u γ a]
  refine teq_tree h I hf hl T hI hW (exitEq L) D _ _ q.1 _ _
    (lab_support h I hf hl T r γ a hg) (lab_support h I hf hl T u γ a hg) ?_
  intro A x p
  exact and_congr (exists_congr fun _ => by erw [label_at h I hf hl T]) Iff.rfl

end SSA.SignatureRestriction.Proofs
