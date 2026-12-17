module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankSpawn
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankIteration
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Thms

/-!
# Structural rules for the SC equality of observer tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

namespace MarkProofs

open Pool.UniformSwap.Proofs

include he hi hw hl

theorem bind : ∀ {X Y : Type} [Nominal A X] [Nominal A Y]
    {Q : Finset A → Set (X × Part A W T.Fml)} {Q' : Finset A → Set (Y × Part A W T.Fml)}
    {Sp : Finset A → Set (Part A W T.Fml)} {D sd : Finset A} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part A W T.Fml},
    Monotone Q → Monotone Q' → Monotone Sp →
    FunSupports (↑sd : Set A) d → FunSupports (↑sd : Set A) d' → sd ⊆ D → supp p ⊆ D →
    MarkEq I.Mt T.sem Q (fun _ => ∅) D c c' p →
    (∀ D' x p', D ⊆ D' → Supports (↑D' : Set A) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      MarkEq I.Mt T.sem Q' Sp D' (d x) (d' x) p') →
    MarkEq I.Mt T.sem Q' Sp D (Tree.bind c d) (Tree.bind c' d') p := by
  intro X Y _ _ Q R Sp D sd c c' d d' p hq hr hs hd he' sub hp m post
  have both := (EqSem.ofSafe T he hw).bind hq hr hs hd he' sub hp ⟨m.safe, m.safe'⟩
    (fun U z r h n m => ⟨(post U z r h n m).safe, (post U z r h n m).safe'⟩)
  have f := hd.mono (Finset.coe_subset.mpr sub)
  have g := he'.mono (Finset.coe_subset.mpr sub)
  exact ⟨both.1, both.2,
    demands_bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      T.sem_smul hq hr hs f g m post,
    demands_bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      T.sem_smul hq hr hs g f (mark_symm m) (fun U z r h n m => mark_symm (post U z r h n m))⟩

theorem fork : ∀ {X : Type} [Nominal A X] {Q : Finset A → Set (X × Part A W T.Fml)}
    {Sp : Finset A → Set (Part A W T.Fml)} {D : Finset A} {p : Part A W T.Fml}
    {P Qf : T.Fml}
    {κ κ' : (thrSigF A T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X},
    I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF A T.Fml I.sig).Act) κ) p →
    I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF A T.Fml I.sig).Act) κ') p →
    (∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      MarkEq I.Mt T.sem (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc) →
    (∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      MarkEq I.Mt T.sem Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') →
    MarkEq I.Mt T.sem Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF A T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF A T.Fml I.sig).Act) κ') p := by
  intro X _ Q Sp D p P Qf κ κ' a b child parent
  exact ⟨a, b,
    demands_fork hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      T.sem_smul (a.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)) child parent,
    demands_fork hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      T.sem_smul (b.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))
        (fun _ h _ _ hP hj => mark_symm (child _ h _ _ hP hj))
        (fun _ h _ _ _ hP hj hh => mark_symm (parent _ h _ _ _ hP hj hh))⟩

omit hi hl

theorem frame : ∀ {X : Type} [Nominal A X] {Q : Finset A → Set (X × Part A W T.Fml)}
    {D : Finset A} {c c' : T.Tr X} {p f pf : Part A W T.Fml},
    Monotone Q → supp pf ⊆ D → MarkEq I.Mt T.sem Q (fun _ => ∅) D c c' p → Join p f pf →
    MarkEq I.Mt T.sem (Machine.framePostD Q f) (fun _ => ∅) D c c' pf := by
  intro X _ Q D c c' p f pf hq hp m j
  have both := (EqSem.ofSafe T he hw).frame hq hp ⟨m.safe, m.safe'⟩ j
  exact ⟨both.1, both.2, demands_frame hw T.sem_smul m j, demands_frame hw T.sem_smul (mark_symm m) j⟩

theorem forget : ∀ {X : Type} [Nominal A X] {Q₀ : Set (X × Part A W T.Fml)} {D s : Finset A}
    {c c' : T.Tr X} {p : Part A W T.Fml},
    Supports (↑D : Set A) Q₀ → Supports (↑D : Set A) c → Supports (↑D : Set A) c' →
    supp p ⊆ D → MarkEq I.Mt T.sem (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p →
    MarkEq I.Mt T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c c' p := by
  intro X _ Q D s a b p hq ha hb hp m
  have both := (EqSem.ofSafe T he hw).forget hq ha hb hp ⟨m.safe, m.safe'⟩
  exact ⟨both.1, both.2, demands_forget hw (Model.mt_equivariant he) T.sem_smul ha m.forward,
    demands_forget hw (Model.mt_equivariant he) T.sem_smul hb m.backward⟩

end MarkProofs

end SSA.Designated.SC
