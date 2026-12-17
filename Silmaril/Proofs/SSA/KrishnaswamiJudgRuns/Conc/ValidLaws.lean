module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqLawSatRuns.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSafeRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

namespace JudgRunsProofs

variable {T : ThrModel I.toInterpretation 𝒩}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

abbrev Both {X : Type} [Nominal 𝔸 X] (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  Pool.ValidRuns I.Mt T.sem Q Sp D c p ∧ Pool.ValidRuns I.Mt T.sem Q Sp D c' p

include hE hI hW1 hL in
theorem bind : ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D sd : Finset 𝔸} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part 𝔸 W T.Fml},
    Monotone Q → Monotone Q' → Monotone Sp →
    FunSupports (↑sd : Set 𝔸) d → FunSupports (↑sd : Set 𝔸) d' → sd ⊆ D → supp p ⊆ D →
    Both (T := T) Q (fun _ => ∅) D c c' p →
    (∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      Both (T := T) Q' Sp D' (d x) (d' x) p') →
    Both (T := T) Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  fun _ _ _ hd hd' hsd _ hc hk =>
    ⟨Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) T.sem_smul hd hsd
        (hc.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _)
        fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).1,
      Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) T.sem_smul hd' hsd
        (hc.2.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _)
        fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).2⟩

include hE hI hW1 hL in
theorem dagger : ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)},
    Monotone Q → Monotone J →
    FunSupports (↑sc : Set 𝔸) c → FunSupports (↑sc : Set 𝔸) c' →
    (∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Both (T := T) (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p) →
    ∀ {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml}, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → supp p ⊆ D → (x, p) ∈ J D →
      Both (T := T) Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p :=
  fun hQ _ hc hc' h _ _ _ hsc hx _ hm =>
    ⟨Pool.ValidRuns.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ hD => hQ hD) hc
        (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).1) hsc hx hm,
      Pool.ValidRuns.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ hD => hQ hD) hc'
        (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2) hsc hx hm⟩

include hE hW1 in
theorem forget : ∀ {X : Type} [Nominal 𝔸 X] {Q₀ : Set (X × Part 𝔸 W T.Fml)} {D s : Finset 𝔸}
    {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    Supports (↑D : Set 𝔸) Q₀ → Supports (↑D : Set 𝔸) c → Supports (↑D : Set 𝔸) c' →
    supp p ⊆ D → Both (T := T) (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p →
    Both (T := T) (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  fun hQ hc hc' _ h =>
    ⟨(Pool.ValidRuns.forget_const hW1 (Model.mt_equivariant hE) T.sem_smul hc hQ
        (supports_emptyParts _) h.1).names hW1,
      (Pool.ValidRuns.forget_const hW1 (Model.mt_equivariant hE) T.sem_smul hc' hQ
        (supports_emptyParts _) h.2).names hW1⟩

end JudgRunsProofs

end SSA.Designated.Ref
