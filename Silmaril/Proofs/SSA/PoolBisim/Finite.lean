module

public import Silmaril.Proofs.SSA.PoolBisim.Perm
public import Silmaril.Proofs.SSA.PoolBisim.Extract

/-!
# Eliminating edits in finite runs

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}
  {G D : Finset 𝔸} {x y : Pos S E}
  {Z : Cfg 𝔸 S W Fml X → E.Q → Prop}

/-- Freshen a finite run without changing a goal invariant under renaming. -/
theorem reach_rigid (law : Laws M sem E F K)
    (hZ : ∀ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) → ∀ σ q, Z σ q → Z (π • σ) (π • q))
    (hr : (game M sem E F G).Reach x y) (hz : Z y.1 y.2.1) (hG : K ⊆ G) (hD : G ⊆ D) :
    ∃ w, (rigid M sem E F D).Reach (D, x) w ∧ Z w.2.1 w.2.2.1 := by
  have sim := rigid_sim (law.mono hG) hD
  have hr₀ : ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧ x = (π • x.1, π • x.2.1, x.2.2) :=
    ⟨1, fun _ _ => rfl, by rw [one_smul, one_smul]⟩
  obtain ⟨w, hw, π, hπ, he⟩ := sim.reach (v := (D, x)) hr₀ hr
  refine ⟨w, hw, ?_⟩
  rw [he]
  exact hZ π (fun a ha => hπ a (hG ha)) _ _ hz

theorem Finish.rigid (law : Laws M sem E (fun _ => False) K)
    (hZ : ∀ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) → ∀ σ q, Z σ q → Z (π • σ) (π • q))
    (h : Finish M sem E K Z x) :
    ∃ G, K ⊆ G ∧ ∀ D, G ⊆ D →
      ∃ w, (PoolBisim.Proofs.rigid M sem E (fun _ => False) D).Reach (D, x) w ∧ Z w.2.1 w.2.2.1 :=
  let ⟨G, _, hg, hr, hz⟩ := h
  ⟨G, hg, fun _ hd => reach_rigid law hZ hr hz hg hd⟩

/-- Match the ordinary steps up to the next thread action. Each such
action decreases the budget, even when the continuations were edited. -/
theorem Finish.extract {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {n : Nat}
    (law : Laws M sem E (fun _ => False) K)
    (hZ : ∀ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) → ∀ σ q, Z σ q → Z (π • σ) (π • q))
    (hnomark : ∀ q B N l q', ¬ E.move q B N l true q')
    (closed : ∀ σ τ q n, (∃ D, Known E D σ q) → Fits sem σ (E.part q) → Swap M sem σ τ →
      Finish M sem E K Z (τ, q, n) → Finish M sem E K Z (σ, q, n))
    (h : Finish M sem E K Z (σ, q, n)) (D : Finset 𝔸) :
    ∃ y, (sys M sem E).Reach (D, σ, q) y ∧ Z y.2.1 y.2.2 := by
  have go : ∀ i x, Finish M sem E K Z x → x.2.2 = i → ∀ v, Tracks (E := E) K x v →
      ∃ w, (sys M sem E).Reach v w ∧ Z w.2.1 w.2.2 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rintro x ⟨G, y, hG, hr, hy⟩
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro _ v ⟨π, hπ, he⟩
        exact ⟨v, Sys.Reach.refl v, by rw [he]; exact hZ π hπ _ _ hy⟩
      | @head x z hs hr rec =>
        intro hi v hv
        rcases hs with hs | ⟨b, hm⟩
        · obtain ⟨v', z', hs', htr, hp, _, he⟩ :=
            tracks_turn law (P := Finish M sem E K Z) closed hv hG hs ⟨G, y, hG, hr, hy⟩
          have next : ∃ w, (sys M sem E).Reach v' w ∧ Z w.2.1 w.2.2 := by
            rcases he with ⟨rfl, hn⟩ | hF | hn
            · exact rec (hn.trans hi) v' htr
            · exact hF.elim
            · exact ih _ (hi ▸ hn) _ hp rfl v' htr
          obtain ⟨w, hr', hw⟩ := next
          exact ⟨w, (Sys.Reach.step hs').trans hr', hw⟩
        · obtain ⟨v', hm', htr⟩ := tracks_move law hv hG hm
          obtain ⟨B, N, l, _, _, hmove, _, _, hb | hn⟩ := hm
          · exact (hnomark _ _ _ _ _ (hb ▸ hmove)).elim
          · obtain ⟨w, hr', hw⟩ := rec (hn.trans hi) v' htr
            exact ⟨w, (Sys.Reach.move hm').trans hr', hw⟩
  exact go n (σ, q, n) h rfl (D, σ, q) ⟨1, fun _ _ => rfl, by rw [one_smul, one_smul]⟩

end SSA.PoolBisim.Proofs
