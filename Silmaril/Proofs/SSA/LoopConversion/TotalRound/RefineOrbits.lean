module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Defs
public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.SingleEvent

/-! Refining step orbits to fix the names of the observer word.
Independent lemmas for Neel Krishnaswami's SSA-v2 pool semantics. -/

@[expose] public section
namespace SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
open Nom SepAlg Pool PoolTraces.History Sys.MarkRank
open scoped ProdAlg
noncomputable section
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {s t v : Pos S E} {e : Event E} {w : List (Event E)} {K : Finset A}

def crossing (K D : Finset A) (π : FinPerm A) : Finset (A × A) :=
  (K ∩ D).image fun a => (a, π a)

omit [Infinite A] in
theorem crosses {D G : Finset A} {π ρ : FinPerm A} (eq : crossing K D π = crossing K G ρ)
    {a : A} (ha : a ∈ K) (hd : a ∈ D) : a ∈ G ∧ π a = ρ a := by
  have hi : (a, π a) ∈ crossing K G ρ := eq ▸ Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, hd⟩, rfl⟩
  obtain ⟨b, hb, same⟩ := Finset.mem_image.mp hi
  obtain ⟨rfl, p⟩ := Prod.mk.inj same
  exact ⟨(Finset.mem_inter.mp hb).2, p.symm⟩

omit [Infinite A] in
/-- Two representatives with the same incidences on the finite word
differ by a permutation that fixes the word literally. -/
theorem align_atoms {D G : Finset A} {π ρ : FinPerm A}
    (eq : crossing K D π = crossing K G ρ) (map : D.map π.toEmbedding = G.map ρ.toEmbedding) :
    ∃ τ : FinPerm A, (∀ a ∈ K, τ a = a) ∧
      (∀ a ∈ D, τ a = (ρ⁻¹ * π) a) ∧ D.map τ.toEmbedding = G := by
  let f := ρ⁻¹ * π
  have im : D.map f.toEmbedding = G := by
    have eq : f.toEmbedding = π.toEmbedding.trans ρ⁻¹.toEmbedding := rfl
    rw [eq, ← Finset.map_map, map, FinPerm.map_map_inv]
  obtain ⟨τ, agree, rest⟩ := exists_perm_extend D (fun a => f a) f.injective.injOn
  have fix (a) (m : a ∈ K) : τ a = a := by
    by_cases h : a ∈ D
    · rw [agree a h]
      simp only [f, FinPerm.mul_apply, (crosses eq m h).2, FinPerm.inv_apply_self]
    apply rest a h
    intro b hb g
    have ins : a ∈ G := im ▸ Finset.mem_map.mpr ⟨b, hb, g⟩
    exact h (crosses eq.symm m ins).1
  have same : D.map τ.toEmbedding = D.map f.toEmbedding := by
    ext a
    simp only [Finset.mem_map, FinPerm.toEmbedding_apply]
    constructor <;> rintro ⟨i, hi, rfl⟩
    · exact ⟨i, hi, (agree i hi).symm⟩
    exact ⟨i, hi, agree i hi⟩
  exact ⟨τ, fix, agree, same.trans im⟩

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

include hw he hs in
theorem step_reps (br : LocalDivergence.FiniteBranching M sem X)
    (kn : Known E s.1 s.2.1 s.2.2) (gd : Good M sem s.1 s.2.1 (E.part s.2.2)) (pins : Anchors K w) :
    ∃ f : Finset (Pos S E), (∀ z ∈ f, (sys M sem E).step s z) ∧
      ∀ y, (sys M sem E).step s y → ∃ z ∈ f, Includes M sem E y w z w := by
  classical
  let H := s.1 ∪ K
  obtain ⟨C, rep⟩ := br _ _ _ gd kn.pool (kn.env.supp_part subset_rfl kn.state)
  let names := C.biUnion Prod.fst
  let B := C ×ˢ (H ×ˢ names).powerset
  let belongs (y : Pos S E) (code : (Finset A × Cfg A S W F X) × Finset (A × A)) :=
    ∃ π : FinPerm A, (y.1.map π.toEmbedding, π • y.2.1) = code.1 ∧
      crossing H y.1 π = code.2 ∧ y.2.2 = s.2.2
  have covers (y) (h : (sys M sem E).step s y) : ∃ i ∈ B, belongs y i := by
    cases h with
    | @mk D σ θ q j B N x hf st fresh =>
      obtain ⟨π, _, hc⟩ := rep _ _ _ _ st (fresh.mono_right Finset.subset_union_left)
      have eq : D ∪ N ∪ supp x.1 = D ∪ N := Finset.union_eq_left.mpr
        ((kn.whole_sub hs hf).trans Finset.subset_union_left)
      rw [eq]
      let val := ((D ∪ N).map π.toEmbedding, π • θ)
      have sub : crossing H (D ∪ N) π ⊆ H ×ˢ names := by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨ha, hn⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_product.mpr ⟨ha, Finset.mem_biUnion.mpr ⟨val, hc, Finset.mem_map.mpr ⟨a, hn, rfl⟩⟩⟩
      exact ⟨(val, crossing H (D ∪ N) π),
        Finset.mem_product.mpr ⟨hc, Finset.mem_powerset.mpr sub⟩, π, rfl, rfl, rfl⟩
  obtain ⟨F, hit, choose⟩ := finite_reps B ((sys M sem E).step s) belongs covers
  refine ⟨F, hit, fun y hy => ?_⟩
  obtain ⟨z, hz, _, ⟨π, hm, hc, hyq⟩, ⟨ρ, jm, jc, hzq⟩⟩ := choose _ hy
  obtain ⟨nm, pm⟩ := Prod.mk.inj (hm.trans jm.symm)
  obtain ⟨τ, fix, eq, mp⟩ := align_atoms (hc.trans jc.symm) nm
  have pool : τ • y.2.1 = z.2.1 := by
    rw [(kn.step hw hy).pool.smul_eq_of_eqOn eq, mul_smul, pm, inv_smul_smul]
  have ob : τ • y.2.2 = z.2.2 := by
    rw [hyq, hzq, kn.state τ (fun a ha => fix a (Finset.mem_union_left _ ha))]
  have same : stSmul τ y = z := Prod.ext mp (Prod.ext pool ob)
  exact ⟨z, hz, same ▸ includes_perm he hs (kn.env.mono Finset.subset_union_left) fix
    (pins.mono Finset.subset_union_right)⟩
end
end SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
