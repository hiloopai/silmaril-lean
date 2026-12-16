module

public import Silmaril.SSA.Krishnaswami.Par.Refine.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Refine

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Refine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem RefAt.trans {c c' c'' : Tree S.R X} {w : W} (h₁ : M.RefAt c c' w)
    (h₂ : M.RefAt c' c'' w) : M.RefAt c c'' w :=
  RefAt.proof_trans h₁ h₂

/-- Two trees have the same `out` at a state iff each refines the other there. -/
theorem out_eq_iff_refAt {c c' : Tree S.R X} {w : W} :
    M.out c w = M.out c' w ↔ M.RefAt c c' w ∧ M.RefAt c' c w :=
  proof_out_eq_iff_refAt

/-- `;` is monotone in its prefix.  This needs (I8): what follows an outcome must not depend on
the representative. -/
theorem RefAt.bind_left (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} (h : M.RefAt c c' w) :
    M.RefAt (Tree.bind c d) (Tree.bind c' d) w :=
  RefAt.proof_bind_left hE hI hs hd h

/-- `;` is monotone in its continuation.  The continuations need refine only at the states in
which the prefix exits, with names apart from `D`.  (I8) is not a hypothesis. -/
theorem RefAt.bind_right' (hE : M.Equivariant) {c : Tree S.R X} {d d' : X → Tree S.R Y}
    {s sd' : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    {w : W} (D : Finset 𝔸)
    (h : ∀ B₁ x w', M.Exits c w B₁ x w' → Disjoint B₁ D → M.RefAt (d x) (d' x) w') :
    M.RefAt (Tree.bind c d) (Tree.bind c d') w :=
  RefAt.proof_bind_right' hE hs hd' D h

/-! ## On a precondition -/

theorem Refines.refl (c : Tree S.R X) (P : Set W) : M.Refines c c P :=
  fun _ _ _ w _ => RefAt.refl c w

theorem Refines.trans {c c' c'' : Tree S.R X} {P : Set W} (h₁ : M.Refines c c' P)
    (h₂ : M.Refines c' c'' P) : M.Refines c c'' P :=
  fun h hh g w hj => (h₁ h hh g w hj).trans (h₂ h hh g w hj)

theorem Refines.mono {c c' : Tree S.R X} {P P' : Set W} (h : M.Refines c c' P) (hP : P' ⊆ P) :
    M.Refines c c' P' :=
  fun h₀ hh g w hj => h h₀ (hP hh) g w hj

/-- `≈` is refinement both ways. -/
theorem agree_iff_refines {c c' : Tree S.R X} {P : Set W} :
    M.Agree c c' P ↔ M.Refines c c' P ∧ M.Refines c' c P :=
  ⟨fun h => ⟨fun h₀ hh g w hj => (out_eq_iff_refAt.1 (h h₀ hh g w hj)).1,
      fun h₀ hh g w hj => (out_eq_iff_refAt.1 (h h₀ hh g w hj)).2⟩,
    fun h h₀ hh g w hj => out_eq_iff_refAt.2 ⟨h.1 h₀ hh g w hj, h.2 h₀ hh g w hj⟩⟩

/-- A triple of `c'` is a triple of every tree that refines it. -/
theorem Refines.triple {c c' : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (h : M.Refines c c' P) (hT : M.Triple c' P Q) : M.Triple c P Q :=
  Refines.proof_triple h hT

/-- Safety with nothing shared goes down a refinement, for a tree whose actions may be moved to
another frame. -/
theorem Refines.safe (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c c' : Tree S.R X} (hA : Acts 𝒜 c) {h : W}
    (href : M.Refines c c' {h}) {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) {D D' : Finset 𝔸}
    (hsafe : M.Safe {emp} D' c' h (fun _ => Q)) (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ⊆ D) : M.Safe {emp} D c h (fun _ => Q) :=
  (href.triple (Safe.triple₀ hE hQ (P := {h}) (by rintro h₀ rfl; exact ⟨D', hsafe⟩))).safe hW h𝒜
    hA hQ hs hsQ rfl

/-- If `c'` neither faults nor diverges, a tree that refines it does not diverge. -/
theorem Refines.not_diverges {c c' : Tree S.R X} {P : Set W} (h : M.Refines c c' P)
    {h₀ g w : W} (hh : h₀ ∈ P) (hj : Join h₀ g w) (hf : ¬ M.Faults c' w)
    (hd : ¬ M.Diverges c' w) : ¬ M.Diverges c w := by
  rcases h h₀ hh g w hj with hf' | ⟨-, -, hdv⟩
  · exact (hf hf').elim
  · exact fun hc => hd (hdv hc)

/-- `;` is monotone, for continuations that refine at every state. -/
theorem Refines.bind (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d d' : X → Tree S.R Y} {s sd' : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd' : FunSupports (↑sd' : Set 𝔸) d') {P : Set W} (h : M.Refines c c' P)
    (h' : ∀ x w, M.RefAt (d x) (d' x) w) :
    M.Refines (Tree.bind c d) (Tree.bind c' d') P :=
  fun h₀ hh g w hj =>
    (RefAt.bind_right' hE hs hd' ∅ fun _ x w' _ _ => h' x w').trans
      ((h h₀ hh g w hj).bind_left hE hI hs hd')

/-- `;` is monotone in its continuation, for continuations that refine from the states of a
postcondition of the prefix. -/
theorem Refines.bind_post (hE : M.Equivariant) {c : Tree S.R X} {d d' : X → Tree S.R Y}
    {s sd' : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    {P : Set W} {Q : Set (X × W)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hT : M.Triple c P Q) (h' : ∀ x, M.Refines (d x) (d' x) {h | (x, h) ∈ Q}) :
    M.Refines (Tree.bind c d) (Tree.bind c d') P :=
  fun h₀ hh g w hj => RefAt.bind_right' hE hs hd' (supp g ∪ sQ) fun B₁ x w' hex hdis => by
    obtain ⟨h₁, hj₁, hm⟩ := hT.exits hQ hh hj hex hdis
    exact h' x h₁ hm g w' hj₁

/-! ## Beside a local thread -/

/-- `∥` is monotone for `⊑`, in its first thread, beside a local thread: the outcomes of the pool of
`c₁` and `c₂` are outcomes of the pool of `c₁'` and `c₂`, and that pool diverges if this one does. -/
theorem par_mono (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W}
    (href : M.Refines c₁ c₁' {h₁}) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W}
    {s₁ s₁' s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₁' : Supports (↑s₁' : Set 𝔸) c₁') (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o → M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w → M.PDiv D c₁' c₂ w) :=
  proof_par_mono hE hI hW hJ hJ' hL href hc₁ hc₁' hc₂ hu hw hs₁ hs₁' hs₂ hD

/-! ## Beside an environment -/

theorem RefAlong.refl (c : Tree S.R X) (h : W) : M.RefAlong c c h :=
  ⟨fun _ _ _ _ _ _ _ ho => ho, fun _ _ _ _ _ hc => hc, fun _ _ _ _ _ hd => hd,
    fun _ _ _ _ hi => hi⟩

theorem RefAlong.trans {c c' c'' : Tree S.R X} {h : W} (h₁ : M.RefAlong c c' h)
    (h₂ : M.RefAlong c' c'' h) : M.RefAlong c c'' h :=
  RefAlong.proof_trans h₁ h₂

/-- `≈_∥` is `⊑_∥` both ways. -/
theorem agreeAlong_iff {c c' : Tree S.R X} {h : W} :
    M.AgreeAlong c c' h ↔ M.RefAlong c c' h ∧ M.RefAlong c' c h :=
  proof_agreeAlong_iff

/-- `∥` is monotone for `⊑_∥`, in its first thread: the outcomes of the pool of `c₁` and `c₂` are
outcomes of the pool of `c₁'` and `c₂`, and that pool diverges if this one does. -/
theorem par_mono_along (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W} (href : M.RefAlong c₁ c₁' h₁)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W} {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o → M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w → M.PDiv D c₁' c₂ w) :=
  proof_par_mono_along hI hW hJ hL href hc₁ hc₂ hu hw hs₂ hD

/-! ## The interleaving of two trees -/

/-- `∥` is monotone for `⊑`, as a statement about trees: beside a local thread, the interleaving
of `c₁` and `c₂` refines that of `c₁'` and `c₂`, at `h₁ · h₂ · u`. -/
theorem Sched.inter_mono (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hJ' : M.PersInv J') (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X}
    {h₁ u : W} (href : M.Refines c₁ c₁' {h₁}) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W}
    (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D c₁ c₂ w) (g' : Known D c₁' c₂ w) :
    M.RefAt (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂) w :=
  Sched.proof_inter_mono 𝒮 hE hI hW hJ hJ' hL href hc₁ hc₁' hc₂ hu hw g g'

/-- `∥` is monotone for `⊑_∥`, as a statement about trees. -/
theorem Sched.inter_mono_along (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W}
    (href : M.RefAlong c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D c₁ c₂ w) (g' : Known D c₁' c₂ w) :
    M.RefAt (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂) w :=
  Sched.proof_inter_mono_along 𝒮 hE hI hW hJ hL href hc₁ hc₂ hu hw g g'

end Machine

end SSA
