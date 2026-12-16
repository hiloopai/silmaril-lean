module

public import Silmaril.SSA.Krishnaswami.Par.Known.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Known

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Known.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Kn

variable {𝔸 : Type u}

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem supp_kn_none : supp (𝔸 := 𝔸) (Kn.none : Kn 𝔸) = ∅ :=
  proof_supp_kn_none

/-- The names of `some K` are `K`. -/
theorem supp_kn_some (K : Finset 𝔸) : supp (𝔸 := 𝔸) (Kn.some K) = K :=
  proof_supp_kn_some K

variable {W : Type u} [NomSepAlg 𝔸 W]

omit [Infinite 𝔸] in
/-- The join of a part that has the known names with one that has none. -/
theorem known_join_some {h : W} {K : Finset 𝔸} {g w : W × Kn 𝔸} :
    Join ((h, (Kn.some K : Kn 𝔸)) : W × Kn 𝔸) g w ↔
      Join h g.1 w.1 ∧ g.2 = (Kn.none : Kn 𝔸) ∧ w.2 = (Kn.some K : Kn 𝔸) :=
  proof_known_join_some

theorem supp_knownState (w : W) (K : Finset 𝔸) :
    supp (𝔸 := 𝔸) (w, (Kn.some K : Kn 𝔸)) = supp w ∪ K :=
  proof_supp_knownState w K

/-- (W1) for the states with the known names. -/
theorem knownAlg_W1 (hW1 : NomSepAlg.W1 𝔸 W) : NomSepAlg.W1 𝔸 (W × Kn 𝔸) :=
  proof_knownAlg_W1 hW1

/-- (W2) for the states with the known names. -/
theorem knownAlg_W2 (hW2 : NomSepAlg.W2 𝔸 W) : NomSepAlg.W2 𝔸 (W × Kn 𝔸) :=
  proof_knownAlg_W2 hW2

end Kn

section Sets

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type u} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-! ### The steps are equivariant -/

theorem keepSet_smul (π : FinPerm 𝔸) {O : Set (Res 𝔸 (A × W))} {k : Kn 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ keepSet O k) :
    π • o ∈ keepSet ((π • ·) '' O) (π • k) :=
  proof_keepSet_smul π h

theorem keepSet_equivariant (π : FinPerm 𝔸) (O : Set (Res 𝔸 (A × W))) (k : Kn 𝔸) :
    (π • ·) '' keepSet O k = keepSet ((π • ·) '' O) (π • k) :=
  proof_keepSet_equivariant π O k

theorem takeKSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ takeKSet 𝓟 w K) :
    π • o ∈ takeKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) :=
  proof_takeKSet_smul π h

theorem giveKSet_smul (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ giveKSet 𝓟 w K) :
    π • o ∈ giveKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) :=
  proof_giveKSet_smul π h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem map_map_inv (π : FinPerm 𝔸) (K : Finset 𝔸) :
    (K.map π.toEmbedding).map π⁻¹.toEmbedding = K :=
  proof_map_map_inv π K

theorem takeKSet_equivariant (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (w : W) (K : Finset 𝔸) :
    (π • ·) '' takeKSet 𝓟 w K = takeKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) :=
  proof_takeKSet_equivariant π 𝓟 w K

theorem giveKSet_equivariant (π : FinPerm 𝔸) (𝓟 : Fam 𝔸 A W) (w : W) (K : Finset 𝔸) :
    (π • ·) '' giveKSet 𝓟 w K = giveKSet (π • 𝓟) (π • w) (K.map π.toEmbedding) :=
  proof_giveKSet_equivariant π 𝓟 w K

/-! ### The names of the outcomes -/

/-- An outcome that keeps the known names has its names among those of the outcome it comes
from, and the known names. -/
theorem keepSet_supp {O : Set (Res 𝔸 (A × W))} {k : Kn 𝔸} {s : Finset 𝔸}
    (hO : ∀ o ∈ O, supp (𝔸 := 𝔸) o ⊆ s) {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ keepSet O k) :
    supp (𝔸 := 𝔸) o ⊆ s ∪ supp k :=
  proof_keepSet_supp hO h

/-- (I8) for `take`. -/
theorem takeKSet_supp {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸} {o : Res 𝔸 (A × (W × Kn 𝔸))}
    (h : o ∈ takeKSet 𝓟 w K) : supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ (supp w ∪ K) :=
  proof_takeKSet_supp h

/-- (I8) for `give`. -/
theorem giveKSet_supp (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ giveKSet 𝓟 w K) :
    supp (𝔸 := 𝔸) o ⊆ supp 𝓟 ∪ (supp w ∪ K) :=
  proof_giveKSet_supp hW1 h

/-! ### Representatives -/

/-- An outcome of `take`, by a representative whose bound names avoid a given frame and a given
set: the heap that was added, and the part after it. -/
theorem takeKSet_rep (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {F : Set W} (sF : Finset 𝔸)
    {h g w : W} {K : Finset 𝔸} (hh : h ∈ F) (hj : Join h g w)
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (ho : o ∈ takeKSet 𝓟 w K) :
    ∃ B₁ x₁ h' w₁ K', o = Res.mk B₁ (x₁, (w₁, Kn.some K')) ∧ Disjoint B₁ (supp g) ∧
      Disjoint B₁ (supp 𝓟 ∪ sF) ∧ Join h' g w₁ ∧ h' ∈ star (𝓟.sat x₁) F :=
  proof_takeKSet_rep hW1 sF hh hj ho

/-- The step of `give` for a determinate family: one outcome. -/
theorem giveKSet_eq {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Determinate) {w w₀ p : W} {e : A} {K : Finset 𝔸}
    (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) (hW1 : NomSepAlg.W1 𝔸 W) :
    giveKSet 𝓟 w K = {Res.mk ∅ (e, (w₀, Kn.some (K ∪ supp p)))} :=
  proof_giveKSet_eq hd hj hp hW1

/-- A step of `take` here is a step of the `take` of par 8.7: forget the known names, and
that the new names are bound. -/
theorem takeKSet_take {𝓟 : Fam 𝔸 A W} {w : W} {K B : Finset 𝔸} {a : A} {wp : W} {k : Kn 𝔸}
    (h : Res.mk B (a, (wp, k)) ∈ takeKSet 𝓟 w K) (hdP : Disjoint B (supp 𝓟))
    (hdw : Disjoint B (supp w)) (hdK : Disjoint B K) : Res.mk ∅ (a, wp) ∈ takeSet 𝓟 w :=
  proof_takeKSet_take h hdP hdw hdK

/-- A step of `give` here is a step of `exhale`: forget the known names. -/
theorem giveKSet_exhale {𝓟 : Fam 𝔸 A W} {w : W} {K : Finset 𝔸}
    {o : Res 𝔸 (A × (W × Kn 𝔸))} (h : o ∈ giveKSet 𝓟 w K) :
    ∃ B a w' k, o = Res.mk B (a, (w', k)) ∧ ∃ B₀, Res.mk B₀ (a, w') ∈ exhaleSet 𝓟 w := by
  obtain ⟨a, w', p, hj, hp, rfl⟩ := h
  exact ⟨_, a, w', _, rfl, _, a, w', p, hj, hp, rfl⟩

end Sets

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

/-- The machine with the known names is equivariant. -/
theorem withKnown_equivariant (h₀ : M.Equivariant) : (M.withKnown El).Equivariant :=
  proof_withKnown_equivariant h₀

/-- (I8) The machine with the known names invents no name. -/
theorem withKnown_noInvent (h₀ : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M.withKnown El).NoInvent :=
  proof_withKnown_noInvent h₀ hW1

section Rules

omit [Infinite 𝔸] in
theorem supports_knPost {X : Type u} [Nominal 𝔸 X] {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) : Supports (↑sQ : Set 𝔸) (knPost (𝔸 := 𝔸) Q) :=
  proof_supports_knPost hQ

theorem supp_knownNone (g : W) : supp (𝔸 := 𝔸) (g, (Kn.none : Kn 𝔸)) = supp g :=
  proof_supp_knownNone g

/-- The rule `acquire` of par 8.1, for `take` with the known names: from `F` to `𝓟 ∗ F`. -/
theorem triple_takeK (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) {F : Set W}
    {sF : Finset 𝔸} (hF : Supports (↑sF : Set 𝔸) F) :
    (M.withKnown El).Triple
      (Tree.op (R := (knownSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := knownSig 𝔸 S El W) (.inr (.take s)) 𝓟))
      (kn F) (knPost (inhalePost 𝓟 F)) :=
  proof_triple_takeK hW1 𝓟 hF

/-- The rule `release`, for `give` of a determinate family: from `𝓟(e) ∗ F` to `F`. -/
theorem triple_giveK (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    (M.withKnown El).TripleTotal
      (Tree.op (R := (knownSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := knownSig 𝔸 S El W) (.inr (.give s)) 𝓟))
      (kn (star (𝓟.sat e) F)) (knPost {q : El s × W | q.2 ∈ F ∧ q.1 = e}) :=
  proof_triple_giveK hW1 hd e hF

/-- A triple of an action of the machine holds in the machine with the known names. -/
theorem Triple.withKnown {a : S.Act} {P : Set W} {Q : Set (S.Ret a.kind × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple (Tree.op a) P Q) :
    (M.withKnown El).Triple
      (Tree.op (R := (knownSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := knownSig 𝔸 S El W) (.inl a.kind) a.arg))
      (kn P) (knPost Q) :=
  Triple.proof_withKnown hQ hT

end Rules

/-! ## Agreement composes -/

/-- [theory 3.7] in the machine with the known names: agreement of outcomes is kept by `;`,
for threads that `take` and `give`. -/
theorem agree_bind_known (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {c c' : Tree (knownSig 𝔸 S El W).R X} {d d' : X → Tree (knownSig 𝔸 S El W).R Y}
    {P : Set (W × Kn 𝔸)} {Q : Set (X × (W × Kn 𝔸))} {s s' sd sd' sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hs' : Supports (↑s' : Set 𝔸) c')
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hc : (M.withKnown El).Triple c P Q)
    (hcc : (M.withKnown El).Agree c c' P)
    (hdd : ∀ x, (M.withKnown El).Agree (d x) (d' x) {h | (x, h) ∈ Q}) :
    (M.withKnown El).Agree (Tree.bind c d) (Tree.bind c' d') P :=
  Agree.bind (withKnown_equivariant hE) (withKnown_noInvent hI hW1) hs hs' hd hd' hQ hc hcc hdd

end Machine

end SSA
