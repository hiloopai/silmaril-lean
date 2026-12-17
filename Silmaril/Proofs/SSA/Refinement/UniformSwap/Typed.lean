module

public import Silmaril.SSA.Refinement.UniformSwap.Typed.Defs

/-!
# Exact source-only criteria for typed SC feedback

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

namespace Proofs

omit pure in
private theorem typed_square (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m')
    (map : ∀ x, h.den γ x = Tree.ret (τ x)) (sp : FunSupports (↑(supp (𝔸 := A) γ) : Set A) τ) :
    Pool.UniformSwap.Square I.Mt T.sem (postD M γ o) (Machine.namesPost (postD M' γ o))
      (supp γ) ((withExit s t).den γ) ((withExit s t').den γ) τ := by
  obtain ⟨H, body⟩ := withExit_square he hi hw hl hs ht ht' hh eq γ o τ map sp
  refine ⟨H, ?_, fun D a p h₁ h₂ h₃ => (body D a p h₁ h₂ h₃).1⟩
  intro π hπ x p hx
  have fix := supports_postD M γ o π fun a ha => hπ a (Finset.mem_coe.mp ha)
  rw [← fix]
  exact Set.smul_mem_smul_set hx

theorem swaps_of_feedback (e : CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M) :
    PrivateSwaps M (.fix s t) h := by
  intro γ x q y a hx hy h₁ h₂ D hd b hb
  obtain ⟨τ, map, sp⟩ := pure.exists_map γ
  have H := typed_square he hi hw hl hs ht ht' hh eq γ q.2 τ map sp
  have w : Pool.UniformSwap.Swaps I.Mt T.sem (postD M γ q.2) (supp γ) ((withExit s t).den γ) τ := by
    apply H.swaps_of_equiv
    rintro x' p ⟨O, hO⟩ V hV
    obtain ⟨env, part⟩ := Finset.union_subset_iff.mp hV
    have cmp := (e γ x' (p, q.2.set O) hO V env part).2.2
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop, round_loop] at cmp
    exact cmp
  obtain ⟨O, hO⟩ := q.2.exists_set
  have v : τ x = y := Tree.ret_inj ((map x).symm.trans hy)
  rw [← v] at h₂
  rw [round_loop, round_loop]
  exact w x q.1 ⟨O, by rw [hO]; exact hx⟩ D hd a h₁ h₂ b hb

theorem no_isolation (sw : PrivateSwaps M (.fix s t) h) : ¬ IsolatedInput M (.fix s t) h := by
  rintro ⟨γ, x, q, y, a, hx, hy, h₁, h₂, isolated⟩
  obtain ⟨τ, map, sp⟩ := pure.exists_map γ
  have H := typed_square he hi hw hl hs ht ht' hh eq γ q.2 τ map sp
  have w : Pool.UniformSwap.Swaps I.Mt T.sem (postD M γ q.2) (supp γ) ((withExit s t).den γ) τ := by
    rintro x' p ⟨O, hO⟩ D hd k h₁ h₂ b hb
    rw [← round_loop, ← round_loop]
    exact sw γ x' (p, q.2.set O) _ k hO (map x') h₁ h₂ D hd b hb
  have v : τ x = y := Tree.ret_inj ((map x).symm.trans hy)
  rw [← v] at h₂
  rw [show (CTm.fix s t).den γ = Tree.dagger ((withExit s t).den γ) from funext (round_loop γ)] at isolated
  obtain ⟨O, hO⟩ := q.2.exists_set
  exact H.noIsolation w x q.1 ⟨O, by rw [hO]; exact hx⟩ a h₁ h₂ isolated

theorem feedback (ok : ¬ IsolatedInput M (.fix s t) h) :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M := by
  apply (feedback_iff_infinite he hi hw hl pure hs ht ht' hh eq).mpr
  intro γ x q hx D env part
  obtain ⟨τ, map, sp⟩ := pure.exists_map γ
  have H := typed_square he hi hw hl hs ht ht' hh eq γ q.2 τ map sp
  have f : Pool.UniformSwap.NoIsolation I.Mt T.sem (postD M γ q.2) (supp γ) ((withExit s t).den γ) τ := by
    rintro x' p ⟨O, hO⟩ a h₁ h₂ test
    apply ok
    refine ⟨γ, x', (p, q.2.set O), τ x', a, hO, map x', h₁, h₂, ?_⟩
    rw [show (CTm.fix s t).den γ = Tree.dagger ((withExit s t).den γ) from funext (round_loop γ)]
    exact test
  obtain ⟨O, hO⟩ := q.2.exists_set
  have hq : (x, q.1) ∈ postD M γ q.2 := ⟨O, by rw [hO]; exact hx⟩
  have cmp := (H.forward f hq (Finset.union_subset env part)).shows
  rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop, round_loop]
  exact ⟨cmp.divAt, cmp.infs⟩

theorem finite_fiber {γ : I.env Γ} {x y : I.lab m} {q : LPart A W T.Fml}
    (hx : q ∈ M.at γ x) (hy : q ∈ M.at γ y) (same : h.den γ x = h.den γ y)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D) (dy : supp γ ∪ supp y ⊆ D) (dp : supp q.1 ⊆ D) :
    ShowsFinS I.Mt T.sem (fun _ => ∅) D ((CTm.fix s t).den γ x) ((CTm.fix s t).den γ y) q.1
    := by
  have left := (feedback_partial he hi hw hl pure hs ht ht' hh eq γ x q hx D dx dp).1
  have right := (feedback_partial he hi hw hl pure hs ht ht' hh eq γ y q hy D dy dp).2.shows
  rw [CTm.den_ssubst_lab, same, ← CTm.den_ssubst_lab] at left
  constructor
  · intro E act U q' t T o sub start stop fit σ' e' r
    exact right.ends E U q' t T o sub start stop (fits_one_iff.mp fit) σ' e'
      (left.ends E U q' t T o sub start stop fit σ' e' r)
  · intro E act U q' t T o sub start stop fit e' r
    exact right.covers E U q' t T o sub start stop (fits_one_iff.mp fit) e'
      (left.covers E U q' t T o sub start stop fit e' r)

end Proofs

end SSA.Designated.Ref.UniformSwap
