module

public import Silmaril.SSA.MixedSafety.After.Defs
public import Silmaril.SSA.MixedSafety.Stage.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 F L X I : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  [Nominal 𝔸 L] [Nominal 𝔸 X] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L} {app : F → Val 𝔸 → L}
  {Q : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X} {Z : RPostS 𝔸 (Atomic.CMem 𝔸 F) L}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : Atomic.APart 𝔸 F L}
  {i : I} {P : Fam 𝔸 (El i) (State 𝔸 F)}

/-- Exact framed test. No hypothesis on the family or the continuation.
The returned part and the view are unchanged, but the known names grow. -/
theorem observe_iff {d : El i → SSA.Tree (thrSigF 𝔸 L (signature 𝔸 F El)).R X} :
    let c := SSA.Tree.node (⟨.inl (.inr (.observe i)), P⟩ : (thrSigF 𝔸 L (signature 𝔸 F El)).Act) d
    ASafeG El sem app Q Z D V c p ↔ Supports (↑D : Set 𝔸) c ∧ supp (𝔸 := 𝔸) V ⊆ D ∧
      ∀ g m, Join p.1 g m → ∃ b, read P (physical F m.1) = some b ∧
        ASafeG El sem app Q Z (D ∪ supp m ∪ supp ((b, V), m)) V (d b) p := by
  dsimp only
  refine (base_iff (show atFamG El sem app (.inr (.observe i)) = none from rfl)).trans ?_
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun g => forall_congr' fun m => imp_congr_right fun hj => ?_
  have hs : (parts 𝔸 F El).step ⟨.inr (.observe i), (P, V)⟩ m =
      (read P (physical F m.1)).map fun b => {Res.mk ∅ ((b, V), m)} :=
    ghost_reply El _ _ _ state_w1 (.observe i) P V m
  constructor
  · rintro ⟨hn, hk⟩
    cases hr : read P (physical F m.1) with
    | none => rw [hr] at hs; exact (hn hs).elim
    | some b =>
      rw [hr] at hs
      obtain ⟨t, ht, h⟩ := hk ∅ b V m ((singleton_step hs).mpr ⟨rfl, rfl, rfl⟩)
        (Finset.disjoint_empty_left _)
      cases join_cancel hj ht
      exact ⟨b, rfl, h⟩
  · rintro ⟨b, hr, hb⟩
    rw [hr] at hs
    refine ⟨(fun h => by cases hs.symm.trans h), ?_⟩
    intro B x V' m' hx _
    obtain ⟨_, eq, rfl⟩ := (singleton_step hs).mp hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨p.1, hj, hb⟩

private theorem probe_perm (π : FinPerm 𝔸) (x : X) (hf : π • P = P) :
    π • probe (L := L) El i P x = probe El i P (π • x) := by
  unfold probe
  erw [Tree.smul_node]
  change (SSA.Tree.node (⟨.inl (.inr (.observe i)), π • P⟩ : (thrSigF 𝔸 L (signature 𝔸 F El)).Act)
    (fun b : El i => π • Tree.ret (x, π⁻¹ • b)) :
      SSA.Tree (thrSigF 𝔸 L (signature 𝔸 F El)).R (X × El i)) = _
  rw [hf]
  congr 1
  funext b
  erw [Tree.smul_ret, Prod.smul_mk, smul_inv_smul]

/-- A mixed rule for arbitrary atomic computations. Every allowed
return must own a witness for the ghost reply and imply the new post. -/
theorem readAfter_safe {c : SSA.Tree (thrSigF 𝔸 L (Atomic.asig 𝔸)).R X}
    {R : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L (X × El i)}
    (hs : Atomic.Protocols.ASafe sem app Q Z D V c p) (hf : P.Functional) (hn : NoCell P)
    (hp : supp (𝔸 := 𝔸) P ⊆ D) (hR : ∀ a b, a ⊆ b → R a ⊆ R b)
    (hr : ∀ D' x V' p', D ⊆ D' → (x, V', p') ∈ Q D' →
      ∃ b, Reads P (logical p'.1) b ∧ ((x, b), V', p') ∈ R D') :
    ASafeG El sem app R Z D V (readAfter El i P c) p := by
  have hsup : FunSupports (↑D : Set 𝔸) (probe (L := L) (X := X) El i P) :=
    fun π hπ x => probe_perm El π x ((supports_mono hp (supp_supports P)) π hπ)
  refine RSafeX.bind hsup Finset.Subset.rfl ((atomic_iff El).mpr hs) ?_
  intro D' x V' p' hd hx hv hq
  obtain ⟨b, hb, hpost⟩ := hr D' x V' p' hd hq
  have hxs := Tree.supports_ret_iff.mp hx
  apply (observe_iff El).mpr
  refine ⟨?_, hv, ?_⟩
  · intro π hπ
    change π • probe El i P x = probe El i P x
    rw [hsup π (fun a ha => hπ a (hd ha)), hxs π hπ]
  · intro g m hj
    have hwhole := reads_frame hb (logical_join hj)
    refine ⟨b, read_some.mpr ⟨hf, noCell_visible hn _ m.2 b hwhole⟩, ?_⟩
    apply rSafeX_ret_iff.mpr
    have hd' : D' ⊆ D' ∪ supp m ∪ supp ((b, V'), m) :=
      Finset.subset_union_left.trans Finset.subset_union_left
    refine ⟨Tree.supports_ret_iff.mpr ?_, hv.trans hd', hR _ _ hd' hpost⟩
    have hb' : supp (𝔸 := 𝔸) b ⊆ D' ∪ supp m ∪ supp ((b, V'), m) := by
      rw [supp_prod (b, V') m, supp_prod b V']
      exact (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_right
    exact fun π hπ => Prod.ext (supports_mono hd' hxs π hπ)
      (supports_mono hb' (supp_supports b) π hπ)

end Silmaril.Proofs.SSA.MixedSafety
