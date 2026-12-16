module

public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Safety
public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Exits

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
  {p f m m' : Mem} {V V' : RA.View 𝔸} {B : Finset 𝔸} {x : X}

theorem exits_frame (hv : ValidRuns M sem Post (fun _ => ∅) s c (R.erase p, emp))
    (hj : Join p f m) (hc : R.Cur V p)
    (hex : RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B x V' m') (F : Finset 𝔸) :
    Sub f m' ∧ ∃ B₁ x₁ V₁ m₁ D' pm r p' τ,
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧
      RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B₁ x₁ V₁ m₁ ∧
      Join p' f m₁ ∧ Join pm r p' ∧ V ≤ V₁ ∧ R.Cur V₁ pm ∧
      s ⊆ D' ∧ (x₁, (R.erase pm, τ)) ∈ Post D' := by
  obtain ⟨t⟩ : Nonempty 𝔸 := inferInstance
  obtain ⟨D, sub, inv⟩ := start hv hj hc t
  obtain ⟨B₁, x₁, V₁, m₁, D', σ', pm, rest, τ, _, eq, ex, hd, path, _, _, _, post, cur, split,
    frame⟩ := exits inv hex F
  obtain ⟨⟨r, hr⟩, kept⟩ := frame f ⟨p, hj⟩ ⟨emp, join_comm (join_emp _)⟩
  obtain ⟨p', hp', hj'⟩ := join_assoc' split hr
  have grows := reach_names ((reach_still_iff (u := .unit) (u' := .unit)).mpr ⟨B₁, path⟩)
  exact ⟨kept, B₁, x₁, V₁, m₁, D', pm, r, p', τ, eq, hd, ex, hj', hp', ex.view_le R, cur,
    sub.trans grows, post⟩

variable {P : Set W} {Q : Set (X × Part 𝔸 W Fml)}

theorem poolTripleV (hv : ∀ h ∈ P, ∃ s, ValidRuns M sem (fun _ => Q) (fun _ => ∅) s c (h, emp)) :
    R.PoolTripleV (St.init (Tree.forget c)) (R.upPre P) (plusR (R.upQ (fun _ => Q) ∅)) := by
  intro V p f m pre hj
  obtain ⟨s, valid⟩ := hv _ pre.1
  refine ⟨not_faults valid ⟨p, ⟨f, join_comm hj⟩, rfl, pre.2⟩, fun B x V' m' ex F => ?_⟩
  obtain ⟨_, B₁, x₁, V₁, m₁, D', pm, r, p', τ, eq, hd, _, hj', hp, le, cur, _, post⟩ :=
    exits_frame valid hj pre.2 ex F
  exact ⟨B₁, x₁, V₁, p', m₁, eq, hd, hj', le, pm, τ, ⟨post, cur⟩, r, join_comm hp⟩

end SSA.Refinement.ClosedOver.Proofs
