module

public import Silmaril.SSA.Refinement.RunValidity.Runs
public import Silmaril.SSA.Krishnaswami9BA.Conc.ValidTot.Thms

/-! Run triples for **Neel Krishnaswami**'s indexed concurrent calculus.
See decision 67, `notes/concurrent/invariant-safety.md` §§1, 3, and
`NOTICES/KrishnaswamiSSA`. The holding, entry knowledge and exit token
projection are those of `scPart`. Only the test on the tree changes. -/

@[expose] public section

namespace SSA.Refinement.RunValidity

open Nom Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- The relation underlying partial triples. This is a `SafeRel`, without
a claim that all the independent laws of `Safety.Moded` have been proved. -/
def runPart (T : ThrModelD16 I) : Ref.SafeRel T where
  Rs := LPart A W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe Post D c q := ValidRuns I.Mt T.sem (fun _ => postP Post q.2) (fun _ => ∅) D c q.1

abbrev Region (L : LTyRD16 T.parts Γ l) (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :=
  (runPart T).ValidReg L r P

abbrev Label (L : LTyRD16 T.parts Γ l) (t : CTm9BA T Γ ξ l (.lab k)) (K : LTyRD16 T.parts Γ k) :=
  (runPart T).ValidLab L t K

theorem at_of_safe {Q : PostL T l} {s : Finset A} {c : T.Tr (I.lab l)}
    {P : Set (LPart A W T.Fml)} (h : (scPart T).ValidAt Q s c P) :
    (runPart T).ValidAt Q s c P :=
  fun q hq D hd hk => of_fixed (h q hq D hd hk)

theorem at_of_total {Q : PostL T l} {s : Finset A} {c : T.Tr (I.lab l)}
    {P : Set (LPart A W T.Fml)} (h : (scTot T).ValidAt Q s c P) :
    (runPart T).ValidAt Q s c P :=
  at_of_safe (scTot_forget h)

theorem ret : (runPart T).Ret :=
  fun he hk hp => of_fixed (scPart_ret he hk hp)

theorem cons : (runPart T).Cons :=
  fun h hp => ValidRuns.conseq hp (fun _ y ⟨O, hy⟩ => ⟨O, h y.1 hy⟩)

theorem knMono : (runPart T).KnMono :=
  fun hd hk => Finset.Subset.trans hk hd

variable {L L' : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k} {P : CAssnD16 T Γ}
  {r r' : CTm9BA T Γ ξ l .reg} {t t' : CTm9BA T Γ ξ l (.lab k)}

theorem region_of_safe (h : CValidReg9BA L r P) : Region L r P :=
  fun γ => at_of_safe (h γ)

theorem label_of_safe (h : CValidLab9BA L t K) : Label L t K :=
  fun γ e => at_of_safe (s := supp γ ∪ supp e) (h γ e)

theorem region_of_total (h : CValidRegT9BA L r P) : Region L r P :=
  fun γ => at_of_total (h γ)

theorem label_of_total (h : CValidLabT9BA L t K) : Label L t K :=
  fun γ e => at_of_total (s := supp γ ∪ supp e) (h γ e)

/-- Change the stoup across refinement. The lower program need only
satisfy an existing run triple, with any exit condition. -/
theorem Region.refine_exit (hl : Region L r P) (hu : Region L' r' P)
    (hle : ∀ γ, ∀ q ∈ P.sat γ, ∀ D, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1) : Region L' r P :=
  fun γ q hq D hd hk => ValidRuns.refine_exit (hl γ q hq D hd hk)
    ((hle γ q hq D hd hk).finRev) (hu γ q hq D hd hk)

theorem Label.refine_exit (hl : Label L t K) (hu : Label L' t' K)
    (hle : ∀ γ e, ∀ q ∈ K.at γ e, ∀ D, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
      Pool.ShowsLe I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1) : Label L' t K :=
  fun γ e q hq D hd hk => ValidRuns.refine_exit (hl γ e q hq D hd hk)
    ((hle γ e q hq D hd hk).finRev) (hu γ e q hq D hd hk)

/-- For the full released preorder, the lower obligations come from the
domain of the order. No lower typing is required. -/
theorem Region.down (hu : Region L r' P)
    (hle : ∀ γ, ∀ q ∈ P.sat γ, ∀ D, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.LeSRev I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1) : Region L r P :=
  fun γ q hq D hd hk => ValidRuns.down (hu γ q hq D hd hk) (hle γ q hq D hd hk) monotone_const

theorem Label.down (hu : Label L t' K)
    (hle : ∀ γ e, ∀ q ∈ K.at γ e, ∀ D, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
      Pool.LeSRev I.Mt T.sem (fun _ => ∅) D (t.den γ e) (t'.den γ e) q.1) : Label L t K :=
  fun γ e q hq D hd hk =>
    ValidRuns.down (hu γ e q hq D hd hk) (hle γ e q hq D hd hk) monotone_const

end SSA.Refinement.RunValidity
