module

public import Silmaril.SSA.Krishnaswami9BA.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]
  {R : Over M Mem} {P : Set W}
variable {Fml : Type} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {𝒬 : Set (X × Part 𝔸 W Fml)}

theorem proof_validRuns_poolTripleV
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧
      ValidRuns M sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) :
    R.PoolTripleV (St.init (Tree.forget c)) (R.upPre P) (plusR (R.upQ (fun _ => 𝒬) ∅)) := by
  rintro V p g m ⟨hh, hcur⟩ hj
  obtain ⟨D, hD, hv⟩ := hs _ hh
  refine ⟨validRuns_not_rfaults hv hD (R.curAt_of_cur ⟨g, join_comm hj⟩ hcur),
    fun B x V' m' hex F => ?_⟩
  obtain ⟨B₁, x₁, V₁, pm, r, p', m₁, τ, heq, hd, hj', hp', hV, hc, hq⟩ :=
    validRuns_exits_main hv hD hj hcur hex F
  exact ⟨B₁, x₁, V₁, p', m₁, heq, hd, hj', hV, pm, τ, ⟨hq, hc⟩, Sub.of_join_left hp'⟩

end RAV

end SSA
