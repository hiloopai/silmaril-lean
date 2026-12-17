module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClSeq.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolStartPart.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClLaws.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (TotClBelow)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

theorem TotCl.proof_fold (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    (hF : M.SafeDTFRev True sem lvl (TotCl M sem lvl) Q Sp D c p m O) :
    TotCl M sem lvl Q Sp D c p m O := by
  refine TotCl.step (ValidRuns.fold hW hM hE hI hsem
    (fun _ _ h12 _ hy => hy.imp fun O' hy => hQ O' _ _ h12 hy)
    (fun _ _ h12 _ hy => hy.imp fun O' hy => hSp O' _ _ h12 hy) ?_) hF
  exact
    { sup := hF.sup
      ret := fun x e => ⟨O, hF.ret x e⟩
      stop := fun κ e => ⟨O, hF.stop κ e⟩
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, -, hst⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
        exact ⟨h', hj', hr.validRuns⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, -, h⟩ := hF.fork P Qf κ e
        exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
          ⟨(h a ha).1.validRuns.conseq (fun _ _ hy => hy.elim fun _ hy' => False.elim hy')
              (fun _ _ hy => hy.elim fun _ hy' => hy'.1),
            fun pp' hpp => ((h a ha).2 pp' hpp).validRuns⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, -, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, fun pq hpq p' hp' => (h pq hpq p' hp').validRuns⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, h.validRuns⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, -, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' => (h ℓ hl p' hp').validRuns⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, -, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, fun pR hpR p₁ p' h1 h2 => (h pR hpR p₁ p' h1 h2).validRuns⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', -, h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => (h p' hp').validRuns⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => (h pR hpR p' hp').validRuns⟩ }

theorem TotCl.proof_weaken {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D D' : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q Sp D c p m O) (hD : D ⊆ D')
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) :
    TotCl M sem lvl Q' Sp' D' c p m O := by
  have hv : ∀ {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D D' : Finset 𝔸}
      {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml},
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        c p → D ⊆ D' → (∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂) →
      (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) →
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q' O' D'}) (fun D' => {r | ∃ O', r ∈ Sp' O' D'})
        D' c p :=
    fun h hD hQ hSp => (h.conseq (fun D'' _ hy => hy.imp fun O' hy => hQ O' D'' D'' subset_rfl hy)
      (fun D'' _ hy => hy.imp fun O' hy => hSp O' D'' D'' subset_rfl hy)).mono hD
  refine TotCl.induction (P := fun Q Sp D c p m O => ∀ (Q' : PostT 𝔸 W Fml X)
    (Sp' : PostP 𝔸 W Fml) (D' : Finset 𝔸), D ⊆ D' →
      (∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂) → (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) →
      TotCl M sem lvl Q' Sp' D' c p m O) ?_ ?_ ?_ hs Q' Sp' D' hD hQ hSp
  · intro Q Sp D c p m O hval hns Q' Sp' D' hD hQ hSp
    exact TotCl.of_not_hasStart (hv hval hD hQ hSp) fun h => hns h.any
  · intro Q Sp D c p m O hval hF Q' Sp' D' hD hQ hSp
    refine TotCl.step (hv hval hD hQ hSp)
      { sup := supports_mono hD hF.sup
        bot := hF.bot
        ret := fun x e => hQ O D D' hD (hF.ret x e)
        stop := fun κ e => hSp O D D' hD (hF.stop κ e)
        base := fun k v κ e g w hj => by
          obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
          refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
          obtain ⟨h', hj', hr⟩ := hst B b w' hstep (hd.mono_right hD)
          exact ⟨h', hj', hr.2 Q' Sp' _
            (Finset.union_subset_union_left (Finset.union_subset_union_left hD)) hQ hSp⟩
        fork := fun P Qf κ e => by
          obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
          refine ⟨hP, pc, pp, hpc, hj, hn, fun a ha => ?_⟩
          have ha' : a ∉ D := fun h' => ha (hD h')
          exact ⟨(h a ha').1.2 _ _ _ (Finset.insert_subset_insert a hD)
              (fun _ _ _ _ => Set.Subset.rfl) (fun _ _ _ _ => Set.Subset.rfl),
            fun pp' hpp => ((h a ha').2 pp' hpp).2 Q' Sp' _ (Finset.insert_subset_insert a hD)
              hQ hSp⟩
        join := fun a κ e => by
          obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
          exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hp' =>
            (h pq hpq p' hp').2 Q' Sp' _ (Finset.union_subset_union_left hD) hQ hSp⟩
        detach := fun a κ e => by
          obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
          exact ⟨Qf, p₀, hj, he, h.2 Q' Sp' _ hD hQ hSp⟩
        newlock := fun Rf κ e => by
          obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
          exact ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hl p' hp' =>
            (h ℓ (fun h' => hl (hD h')) p' hp').2 Q' Sp' _ (Finset.insert_subset_insert ℓ hD)
              hQ hSp⟩
        acquire := fun ℓ κ e => by
          obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
          exact ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 =>
            (h pR hpR p₁ p' h1 h2).2 Q' Sp' _ (Finset.union_subset_union_left hD) hQ hSp⟩
        release := fun ℓ κ e => by
          obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
          exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' =>
            (h p' hp').2 Q' Sp' _ hD hQ hSp⟩
        destroy := fun ℓ κ e => by
          obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
          exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
            (h pR hpR p' hp').2 Q' Sp' _ (Finset.union_subset_union_left hD) hQ hSp⟩ }
  · intro Q Sp D c p m O hval hB Q' Sp' D' hD hQ hSp
    obtain ⟨Y, iY, c₀, c₀', k, D₁, rfl, hD₁, hk, hle, -, hP⟩ := hB
    exact TotCl.below (hv hval hD hQ hSp) (Finset.subset_union_right (s₁ := D₁))
      (FunSupports.mono hk (Finset.coe_subset.2 Finset.subset_union_left))
      (hle.mono Finset.subset_union_left)
      (hP Q' Sp' (D₁ ∪ D') Finset.subset_union_left hQ hSp)

theorem TotCl.proof_conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : TotCl M sem lvl Q' Sp' D c p m O := by
  have hv : ∀ {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
      {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml},
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        c p → (∀ O D, Q O D ⊆ Q' O D) → (∀ O D, Sp O D ⊆ Sp' O D) →
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q' O' D'}) (fun D' => {r | ∃ O', r ∈ Sp' O' D'})
        D c p :=
    fun h hQ hS => h.conseq (fun D'' _ hy => hy.imp fun O' hy => hQ O' D'' hy)
      (fun D'' _ hy => hy.imp fun O' hy => hS O' D'' hy)
  refine TotCl.induction (P := fun Q Sp D c p m O => ∀ (Q' : PostT 𝔸 W Fml X)
    (Sp' : PostP 𝔸 W Fml), (∀ O D, Q O D ⊆ Q' O D) → (∀ O D, Sp O D ⊆ Sp' O D) →
      TotCl M sem lvl Q' Sp' D c p m O) ?_ ?_ ?_ hs Q' Sp' hQ hS
  · intro Q Sp D c p m O hval hns Q' Sp' hQ hS
    exact TotCl.of_not_hasStart (hv hval hQ hS) hns
  · intro Q Sp D c p m O hval hF Q' Sp' hQ hS
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact (hF.bot rfl trivial).elim
    · exact TotCl.step (hv hval hQ hS) (Machine.safeDTF_retRev hF.sup (hQ O D (hF.ret x rfl)))
    · exact TotCl.step (hv hval hQ hS) (hF.node_map hF.sup (fun h => hS O D h)
        (fun _ _ _ _ _ h => h.2 Q' Sp' hQ hS) (fun _ _ _ _ _ h => h.1))
  · intro Q Sp D c p m O hval hB Q' Sp' hQ hS
    obtain ⟨Y, iY, c₀, c₀', k, D₁, rfl, hD₁, hk, hle, -, hP⟩ := hB
    exact TotCl.below (hv hval hQ hS) hD₁ hk hle (hP Q' Sp' hQ hS)

theorem TotCl.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) (hj : Join p f pf) :
    TotCl M sem lvl (Machine.framePostT Q f) (fun _ _ => ∅) D c pf m O := by
  have e : Machine.frameStop (fun _ _ => (∅ : Set (Part 𝔸 W Fml))) f = fun _ _ => ∅ := by
    funext O D
    ext y
    delta Machine.frameStop
    simp
  have hv : ∀ {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p pf : Part 𝔸 W Fml},
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
        (fun D' => {r | ∃ O', r ∈ (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (∅ : Set (Part 𝔸 W Fml))) O' D'}) D c p →
      Join p f pf →
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Machine.framePostT Q f O' D'})
        (fun D' => {r | ∃ O', r ∈ (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (∅ : Set (Part 𝔸 W Fml))) O' D'}) D c pf :=
    by
      intro Q D c p pf h hj
      have h0 : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
          (fun _ => (∅ : Set (Part 𝔸 W Fml))) D c p :=
        h.conseq (fun _ => subset_rfl) fun _ _ hr => hr.elim fun _ h => h
      refine (h0.frame hW hsem hj).conseq ?_ fun _ _ hr => hr.elim
      rintro D' y ⟨p', hp, O', hy⟩
      exact ⟨O', p', hp, hy⟩
  refine TotCl.induction (P := fun Q Sp D c p m O => Sp = (fun _ _ => ∅) → ∀ pf, Join p f pf →
    TotCl M sem lvl (Machine.framePostT Q f) (fun _ _ => ∅) D c pf m O) ?_ ?_ ?_ hs rfl pf hj
  · rintro Q Sp D c p m O hval hns rfl pf hj
    exact TotCl.of_not_hasStart (hv hval hj) fun h => hns (Vf103e7f4.SC.Pool.HasStart.of_join h hj)
  · rintro Q Sp D c p m O hval hF rfl pf hj
    have hF' := hF.frame (R' := TotCl M sem lvl) hj
      (fun _ _ _ _ _ hj' h => by rw [e]; exact h.2 rfl _ hj') (fun _ _ _ _ h => h.1)
    rw [e] at hF'
    exact TotCl.step (hv hval hj) hF'
  · rintro Q Sp D c p m O hval hB rfl pf hj
    obtain ⟨Y, iY, c₀, c₀', k, D₁, rfl, hD₁, hk, hle, -, hP⟩ := hB
    exact TotCl.below (hv hval hj) hD₁ hk (SSA.SC.Pool.LeRet.frame_runs hW hsem hle hj) (hP rfl pf hj)

theorem TotCl.proof_names (hW1 : NomSepAlg.W1 𝔸 W) {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hp : supp p ⊆ D) (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) :
    TotCl M sem lvl (fun O D => {y | y ∈ Q O D ∧ supp y.2 ⊆ D}) (fun _ _ => ∅) D c p m O := by
  have hW : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW1
  have hl : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp a ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_left
  have hr : ∀ {a b z : Part 𝔸 W Fml}, Join a b z → supp b ⊆ supp z := fun {a b z} h => by
    rw [hW _ _ _ h]
    exact Finset.subset_union_right
  have hz : ∀ {a b z : Part 𝔸 W Fml} {E : Finset 𝔸}, Join a b z → supp a ⊆ E → supp b ⊆ E →
      supp z ⊆ E := fun {a b z E} h ha hb => by
    rw [hW _ _ _ h]
    exact Finset.union_subset ha hb
  have hv : ∀ {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml},
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
        (fun D' => {r | ∃ O', r ∈ (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (∅ : Set (Part 𝔸 W Fml))) O' D'}) D c p →
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D' ∧ supp y.2 ⊆ D'})
        (fun D' => {r | ∃ O', r ∈ (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (∅ : Set (Part 𝔸 W Fml))) O' D'}) D c p :=
    fun h => (ValidRuns.names hW1 h).conseq (fun _ _ ⟨⟨O', hy⟩, hs⟩ => ⟨O', hy, hs⟩)
      fun _ => subset_rfl
  refine TotCl.induction (P := fun Q Sp D c p m O => Sp = (fun _ _ => ∅) → supp p ⊆ D →
    TotCl M sem lvl (fun O D => {y | y ∈ Q O D ∧ supp y.2 ⊆ D}) (fun _ _ => ∅) D c p m O)
    ?_ ?_ ?_ hs rfl hp
  · rintro Q Sp D c p m O hval hns rfl hp
    exact TotCl.of_not_hasStart (hv hval) hns
  · rintro Q Sp D c p m O hval hF rfl hp
    refine TotCl.step (hv hval)
      { sup := hF.sup
        bot := hF.bot
        ret := fun x e => ⟨hF.ret x e, hp⟩
        stop := fun κ e => hF.stop κ e
        base := fun k v κ e g w hj => by
          obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
          refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
          obtain ⟨h', hj', hr'⟩ := hst B b w' hstep hd
          have hsub : D ⊆ D ∪ supp w ∪ supp ((b, w') : S.Ret k × W) := fun a ha =>
            Finset.mem_union_left _ (Finset.mem_union_left _ ha)
          have hnames : supp ((h', p.2) : Part 𝔸 W Fml)
              ⊆ D ∪ supp w ∪ supp ((b, w') : S.Ret k × W) := by
            rw [supp_prod]
            refine Finset.union_subset (fun a ha => Finset.mem_union_right _ ?_) fun a ha =>
              hsub (hp (by
                rw [show p = (p.1, p.2) from rfl, supp_prod]
                exact Finset.mem_union_right _ ha))
            rw [supp_prod, hW1 _ _ _ hj']
            exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
          exact ⟨h', hj', hr'.2 rfl hnames⟩
        fork := fun P Qf κ e => by
          subst e
          obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ rfl
          have harg : supp (𝔸 := 𝔸) ((P, Qf) : Fml × Fml) ⊆ D :=
            supp_subset (Machine.supports_arg (Tree.supports_node_act hF.sup))
          have hQf : supp Qf ⊆ D := fun a ha => harg (by
            rw [supp_prod]
            exact Finset.mem_union_right _ ha)
          refine ⟨hP, pc, pp, hpc, hj, hn, fun a ha => ⟨(h a ha).1.1, fun pp' hpp => ?_⟩⟩
          refine ((h a ha).2 pp' hpp).2 rfl
            (hz hpp ((hr hj).trans (hp.trans (Finset.subset_insert a D))) ?_)
          rw [supp_hdl]
          exact Finset.insert_subset_insert a hQf
        join := fun a κ e => by
          obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
          exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hp' => (h pq hpq p' hp').2 rfl
            (hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left))
              Finset.subset_union_right)⟩
        detach := fun a κ e => by
          obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
          exact ⟨Qf, p₀, hj, he, h.2 rfl ((hl hj).trans hp)⟩
        newlock := fun Rf κ e => by
          subst e
          obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ rfl
          have hRf : supp (𝔸 := 𝔸) (Rf : Fml) ⊆ D :=
            supp_subset (Machine.supports_arg (Tree.supports_node_act hF.sup))
          refine ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hℓ p' hp' => (h ℓ hℓ p' hp').2 rfl
            (hz hp' ((hr hj).trans (hp.trans (Finset.subset_insert ℓ D))) ?_)⟩
          rw [supp_cell]
          exact Finset.insert_subset_insert ℓ hRf
        acquire := fun ℓ κ e => by
          obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
          have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
          refine ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 =>
            (h pR hpR p₁ p' h1 h2).2 rfl ?_⟩
          refine hz h2 (hz h1 ((hl hj).trans (hp.trans Finset.subset_union_left)) ?_)
            Finset.subset_union_right
          rw [supp_cell] at hcl ⊢
          exact hcl.trans Finset.subset_union_left
        release := fun ℓ κ e => by
          obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
          have hcl : supp (cell W ℓ cl) ⊆ D := (hr hj).trans hp
          refine ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' =>
            (h p' hp').2 rfl ?_⟩
          refine hz hp' ((hr hj').trans ((hl hj).trans hp)) ?_
          rw [supp_cell] at hcl ⊢
          exact hcl
        destroy := fun ℓ κ e => by
          obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
          exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => (h pR hpR p' hp').2 rfl
            (hz hp' ((hl hj).trans (hp.trans Finset.subset_union_left))
              Finset.subset_union_right)⟩ }
  · rintro Q Sp D c p m O hval hB rfl hp
    obtain ⟨Y, iY, c₀, c₀', k, D₁, rfl, hD₁, hk, hle, -, hP⟩ := hB
    exact TotCl.below (hv hval) hD₁ hk hle (hP rfl (hp.trans hD₁))

theorem TotCl.proof_forget_names (hW1 : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : TotCl M sem lvl (fun O _ => Q₀ O) (fun _ _ => ∅) (D ∪ s) c p m O) :
    TotCl M sem lvl (Machine.namesPostT Q₀) (fun _ _ => ∅) D c p m O := by
  have h1 : TotCl M sem lvl (Machine.namesPostT Q₀) (fun _ _ => ∅) (D ∪ s) c p m O :=
    TotCl.proof_names hW1 (hp.trans Finset.subset_union_left) hs
  have hv0 := hs.validRuns
  have hQ' : Supports (↑D : Set 𝔸) {y : X × Part 𝔸 W Fml | ∃ O', y ∈ Q₀ O'} :=
    supports_set fun π hπ y hy => hy.imp fun O' hy => (hQ O').smul_mem hπ hy
  have hS' : Supports (↑D : Set 𝔸) (∅ : Set (Part 𝔸 W Fml)) :=
    supports_set fun _ _ _ h => h.elim
  have hv1 := ValidRuns.forget_const hW1 hE hsem hc hQ' hS'
    (hv0.conseq (fun _ => subset_rfl) fun _ _ hr => hr.elim fun _ h => h)
  have hv2 : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Machine.namesPostT Q₀ O' D'})
      (fun D' => {r | ∃ O', r ∈ (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (∅ : Set (Part 𝔸 W Fml))) O' D'}) D c p :=
    (ValidRuns.names hW1 hv1).conseq (fun _ _ ⟨⟨O', hy⟩, hs⟩ => ⟨O', hy, hs⟩)
      fun _ _ hr => hr.elim
  exact TotCl.of_le hv2 Finset.subset_union_left
    (LeR.refl (hv0.conseq (fun _ _ _ => trivial) fun _ _ hr => hr.elim fun _ h => h)) h1

end SSA.V5f8fd950.SC.Pool
