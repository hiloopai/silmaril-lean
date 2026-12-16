module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Parts.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  {X : Type u} [Nominal 𝔸 X]

variable {M sem}

section Basic

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDFRev.proof_mono {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p, R Q Sp D c p → R' Q Sp D c p) (hF : M.SafeDFRev sem R Q Sp D c p) :
    M.SafeDFRev sem R' Q Sp D c p where
  sup := hF.sup
  ret := hF.ret
  stop := hF.stop
  base k v κ e g w hj := by
    obtain ⟨hnf, hst⟩ := hF.base k v κ e g w hj
    refine ⟨hnf, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    exact ⟨h', hj', hR _ _ _ _ _ hr⟩
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
    exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
      ⟨hR _ _ _ _ _ (h a ha).1, fun pp' hpp => hR _ _ _ _ _ ((h a ha).2 pp' hpp)⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
    exact ⟨Qf, p₀, hj, fun pq hpq p' hp' => hR _ _ _ _ _ (h pq hpq p' hp')⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
    exact ⟨Qf, p₀, hj, he, hR _ _ _ _ _ h⟩
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
    exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' => hR _ _ _ _ _ (h ℓ hl p' hp')⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
    exact ⟨cl, p₀, hh, hj, fun pR hpR p₁ p' h1 h2 => hR _ _ _ _ _ (h pR hpR p₁ p' h1 h2)⟩
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => hR _ _ _ _ _ (h p' hp')⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => hR _ _ _ _ _ (h pR hpR p' hp')⟩

theorem SafeDRev.proof_unfold (hs : M.SafeDRev sem Q Sp D c p) : M.SafeDFRev sem (M.SafeDRev sem) Q Sp D c p := by
  obtain ⟨R, hR, hstep⟩ := hs
  exact (hstep Q Sp D c p hR).proof_mono fun Q Sp D c p hr => ⟨R, hr, hstep⟩

theorem SafeDRev.proof_weaken (hs : M.SafeDRev sem Q Sp D c p) (hD : D ⊆ D')
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) :
    M.SafeDRev sem Q' Sp' D' c p := by
  refine ⟨fun Q' Sp' D' c p => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸), D ⊆ D' ∧
      (∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) ∧ (∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) ∧
      M.SafeDRev sem Q Sp D c p, ⟨Q, Sp, D, hD, hQ, hSp, hs⟩, ?_⟩
  rintro Q' Sp' D' c p ⟨Q, Sp, D, hD, hQ, hSp, hs⟩
  have hF := hs.proof_unfold
  exact
    { sup := supports_mono hD hF.sup
      ret := fun x e => hQ D D' hD (hF.ret x e)
      stop := fun κ e => hSp D D' hD (hF.stop κ e)
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', hr⟩ := hst B b w' hstep (hd.mono_right hD)
        exact ⟨h', hj', Q, Sp, _,
          Finset.union_subset_union_left (Finset.union_subset_union_left hD), hQ, hSp, hr⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
        refine ⟨hP, pc, pp, hpc, hj, fun a ha => ?_⟩
        have ha' : a ∉ D := fun h' => ha (hD h')
        exact ⟨⟨_, _, _, Finset.insert_subset_insert a hD, fun _ _ _ => Set.Subset.rfl,
            fun _ _ _ => Set.Subset.rfl, (h a ha').1⟩,
          fun pp' hpp => ⟨Q, Sp, _, Finset.insert_subset_insert a hD, hQ, hSp,
            (h a ha').2 pp' hpp⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, fun pq hpq p' hp' =>
          ⟨Q, Sp, _, Finset.union_subset_union_left hD, hQ, hSp, h pq hpq p' hp'⟩⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, Q, Sp, _, hD, hQ, hSp, h⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' =>
          ⟨Q, Sp, _, Finset.insert_subset_insert ℓ hD, hQ, hSp,
            h ℓ (fun h' => hl (hD h')) p' hp'⟩⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, fun pR hpR p₁ p' h1 h2 =>
          ⟨Q, Sp, _, Finset.union_subset_union_left hD, hQ, hSp, h pR hpR p₁ p' h1 h2⟩⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => ⟨Q, Sp, _, hD, hQ, hSp, h p' hp'⟩⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
          ⟨Q, Sp, _, Finset.union_subset_union_left hD, hQ, hSp, h pR hpR p' hp'⟩⟩ }

end Basic

theorem SafeDRev.proof_safeT {tot : Prop} (ht : ¬ tot) (lvl : Fml → ℕ)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs : M.SafeDRev sem Q Sp D c p)
    (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeT tot sem lvl (fun _ D => Q D) (fun _ D => Sp D) D (Tree.forget c) p m O := by
  refine ⟨fun Q' Sp' D c' p _ _ => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (c : Tree (thrSigF 𝔸 Fml S).R X),
      c' = Tree.forget c ∧ (∀ O D, Q D ⊆ Q' O D) ∧ (∀ O D, Sp D ⊆ Sp' O D) ∧
      M.SafeDRev sem Q Sp D c p,
    ⟨Q, Sp, c, rfl, fun _ _ => Set.Subset.rfl, fun _ _ => Set.Subset.rfl, hs⟩, ?_⟩
  rintro Q' Sp' D c' p m O ⟨Q, Sp, c, rfl, hQ, hSp, hs⟩
  have hF := hs.proof_unfold
  exact
    { sup := Tree.forget_supports hF.sup
      bot := fun _ => ht
      ret := fun x e => hQ O D (hF.ret x (Tree.forget_eq_ret e))
      stop := fun κ' e => by
        obtain ⟨v, κ, rfl, -, -⟩ := Tree.forget_eq_node e
        exact hSp O D (hF.stop κ rfl)
      base := fun k v κ' e g w hj => by
        obtain ⟨v₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨hnf, hst⟩ := hF.base k v₀ κ rfl g w hj
        refine ⟨hnf, fun h => (ht h).elim, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
        exact ⟨h', hj', Q, Sp, κ b, rfl, hQ, hSp, hr⟩
      fork := fun κ' e => by
        obtain ⟨⟨P, Qf⟩, κ, rfl, -, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨-, pc, pp, -, hj, h⟩ := hF.fork P Qf κ rfl
        have hsup : Supports (↑D : Set 𝔸) Qf := fun π hπ =>
          congrArg Prod.snd (supports_arg (Tree.supports_node_act hF.sup) π hπ)
        refine ⟨Qf, pc, pp, supp_subset hsup, hj, fun h => (ht h).elim, fun a ha => ?_⟩
        exact ⟨⟨fun _ => ∅, fun _ => sem Qf, _, rfl, fun _ _ => Set.Subset.rfl,
            fun _ _ q hq => ⟨hq, fun h => (ht h).elim⟩, (h a ha).1⟩,
          fun pp' hpp => ⟨Q, Sp, _, rfl, hQ, hSp, (h a ha).2 pp' hpp⟩⟩
      join := fun a κ' e => by
        obtain ⟨a₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a₀ κ rfl
        exact ⟨Qf, p₀, hj, fun h => (ht h).elim, fun pq hpq p' hp' =>
          ⟨Q, Sp, _, rfl, hQ, hSp, h pq hpq p' hp'⟩⟩
      detach := fun a κ' e => by
        obtain ⟨a₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a₀ κ rfl
        exact ⟨Qf, p₀, hj, he, Q, Sp, _, rfl, hQ, hSp, h⟩
      newlock := fun κ' e => by
        obtain ⟨Rf, κ, rfl, -, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨-, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ rfl
        have hsup : Supports (↑D : Set 𝔸) (show Fml from Rf) :=
          supports_arg (S' := thrSigF 𝔸 Fml S) (k := .inr .newlock)
            (Tree.supports_node_act hF.sup)
        exact ⟨Rf, pR, p₀, supp_subset hsup, hm, hj, fun h => (ht h).elim, fun ℓ hl p' hp' =>
          ⟨Q, Sp, _, rfl, hQ, hSp, h ℓ hl p' hp'⟩⟩
      acquire := fun ℓ κ' e => by
        obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ₀ κ rfl
        exact ⟨cl, p₀, hh, hj, fun h => (ht h).elim, fun pR hpR p₁ p' h1 h2 =>
          ⟨Q, Sp, _, rfl, hQ, hSp, h pR hpR p₁ p' h1 h2⟩⟩
      release := fun ℓ κ' e => by
        obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨cl, p₀, pR, p₁, hh, -, hj, hm, hj', h⟩ := hF.release ℓ₀ κ rfl
        exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', fun h => (ht h).elim, fun p' hp' =>
          ⟨Q, Sp, _, rfl, hQ, hSp, h p' hp'⟩⟩
      destroy := fun ℓ κ' e => by
        obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ₀ κ rfl
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => ⟨Q, Sp, _, rfl, hQ, hSp, h pR hpR p' hp'⟩⟩ }

end Machine

end SSA
