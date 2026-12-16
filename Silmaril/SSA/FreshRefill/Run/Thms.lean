module

public import Silmaril.SSA.FreshRefill.Defs

import Silmaril.Proofs.SSA.FreshRefill.Run

/-! New proofs on Neel Krishnaswami's ghost machine, theory §§5.1–3.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FreshRefill

open Nom SepAlg Ref Machine

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}

theorem exists_choices (n : ℕ) (γ : I.env Γ) (D : Finset N) :
    ∃ δ B, Choices I n γ D δ B :=
  Proofs.exists_choices n γ D

variable {n : ℕ} {γ : I.env Γ} {D B : Finset N} {δ : I.env (context I n Γ)}

theorem count (h : Choices I n γ D δ B) : B.card = n ∧ Disjoint B D :=
  Proofs.count h

theorem pre_holds (h : Choices I n γ D δ B) (hs : supp (𝔸 := N) γ ⊆ D)
    {F : Assn I Γ} {p : W} (hp : p ∈ F.sat γ) : p ∈ (freshPre n F).sat δ :=
  Proofs.pre_holds h hs hp

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 N W)

include he hi h1 in
/-- Use any one fresh vector. Only the exits are restricted. Faulting,
blocking and divergence agree separately, even on unsafe inputs. -/
theorem behavior (h : Choices I n γ D δ B) (r : RTm I (context I n Γ) k .reg) (w : W)
    (hs : supp (𝔸 := N) γ ∪ supp w ⊆ D) :
    (I.M.Faults ((generate n r).den γ) w ↔ I.M.Faults (r.den δ) w) ∧
    (I.M.Blocked ((generate n r).den γ) w ↔ I.M.Blocked (r.den δ) w) ∧
    (I.M.Diverges ((generate n r).den γ) w ↔ I.M.Diverges (r.den δ) w) ∧
    (∀ o, I.M.ExitsTo ((generate n r).den γ) w o ↔ ∃ u, I.M.ExitsTo (r.den δ) w u ∧ o = Res.nu B u) :=
  Proofs.behavior he hi h1 h r w hs

end SSA.FreshRefill
