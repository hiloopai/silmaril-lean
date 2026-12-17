module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolAdequacyTot.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem LeRet.proof_tripleTotal_closed_runs (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {Pre : Set W}
    {𝒬 : Set (X × W)}
    (hle : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧ LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c'))) Pre 𝒬) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre 𝒬 := by
  have key : ∀ h ∈ Pre, ∀ g w, Join h g w →
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w ∧
      (∀ B x w', M.withSched.Exits (run (St.init (Tree.forget c))) w B x w' →
        ∃ B' x' w'', M.withSched.Exits (run (St.init (Tree.forget c'))) w B' x' w'' ∧
          Res.mk B (x, w') = Res.mk B' (x', w'')) ∧
      (M.withSched.Diverges (run (St.init (Tree.forget c))) w →
        M.withSched.Diverges (run (St.init (Tree.forget c'))) w) ∧
      (M.withSched.Blocked (run (St.init (Tree.forget c))) w →
        M.withSched.Blocked (run (St.init (Tree.forget c'))) w) := by
    intro h hh g w hj
    obtain ⟨D, hD, hle⟩ := hle h hh
    have hle' : LeRet M sem (D ∪ supp g) c c' ((h, emp) : Part 𝔸 W Fml) :=
      LeR.mono hle Finset.subset_union_left
    have hh' : supp h ⊆ D ∪ supp g := hD.trans Finset.subset_union_left
    have hg' : supp g ⊆ D ∪ supp g := Finset.subset_union_right
    obtain ⟨O, O', h1, h2, h12⟩ := V4b3f8f5b.SC.Pool.LeRet.out_closed_runs hE hI hW1 hle' hh' hg' hj
    obtain ⟨P, P', h3, h4, h34⟩ := V4b3f8f5b.SC.Pool.LeRet.outPlus_closed_runs hE hI hW1 hnb hle' hh' hg' hj
    have hnf : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := fun hf => by
      rw [Machine.out, ite_eq_left hf] at h1
      cases h1
    have hnf' : ¬ M.withSched.Faults (run (St.init (Tree.forget c'))) w := fun hf => by
      rw [Machine.out, ite_eq_left hf] at h2
      cases h2
    rw [Machine.out, ite_eq_right hnf] at h1
    rw [Machine.out, ite_eq_right hnf'] at h2
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h2
    refine ⟨hnf, fun B x w' he => ?_, fun hd => ?_, fun hb => ?_⟩
    · rcases h12 (Or.inl ⟨B, x, w', he, rfl⟩) with ⟨B', x', w'', he', e⟩ | ⟨-, e⟩
      · exact ⟨B', x', w'', he', Option.some.inj e⟩
      · cases e
    · rcases h12 (Or.inr ⟨hd, rfl⟩) with ⟨B', x', w'', -, e⟩ | ⟨hd', -⟩
      · cases e
      · exact hd'
    · rw [Machine.outPlus, Machine.out, ite_eq_right hnf] at h3
      rw [Machine.outPlus, Machine.out, ite_eq_right hnf'] at h4
      obtain rfl := Option.some.inj h3
      obtain rfl := Option.some.inj h4
      rcases h34 (Or.inr ⟨hb, rfl⟩) with ⟨r, -, e⟩ | ⟨hb', -⟩
      · cases e
      · exact hb'
  refine ⟨fun h hh g w hj => ?_, fun h hh g w hj => ?_⟩
  · obtain ⟨hnf, hex, -, -⟩ := key h hh g w hj
    refine ⟨hnf, fun B x w' he => ?_⟩
    obtain ⟨B', x', w'', he', e⟩ := hex B x w' he
    obtain ⟨B₁, x₁, h', w₁, e₁, hdis, hav, hj₁, hQ⟩ := (ht.1 h hh g w hj).2 B' x' w'' he'
    exact ⟨B₁, x₁, h', w₁, e.trans e₁, hdis, hav, hj₁, hQ⟩
  · obtain ⟨-, -, hdiv, hblk⟩ := key h hh g w hj
    exact ⟨fun hd => (ht.2 h hh g w hj).1 (hdiv hd), fun hb => (ht.2 h hh g w hj).2 (hblk hb)⟩

theorem LeRet.proof_run_tripleTotal_below [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {lvl : Fml → ℕ}
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬)
    {Pre : Set W}
    (hle : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧ LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      M.SafeDTotRev True sem lvl (retPost True 𝒬) (fun _ _ => ∅) D c'
        ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) :=
  LeRet.proof_tripleTotal_closed_runs hE hI hW1 hnb hle
    (Machine.run_tripleTotal (tot := True) (sem := sem) (lvl := lvl) trivial hE hW1 h𝒬
      fun h hh => by
        obtain ⟨D, hD, hs⟩ := H h hh
        exact ⟨D, hD, hs.safeTot⟩)

end Pool

end SSA
