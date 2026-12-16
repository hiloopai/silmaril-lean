module

public import Silmaril.SSA.FreshRefill.Run.Thms

/-! Fresh availability and the total vector rule in Neel Krishnaswami's
sequential calculus, theory §§5.1–2. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FreshRefill.Proofs

open Nom SepAlg Ref Machine

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}

theorem available_zero (P : Assn I (A :: Γ)) : Available 0 P ↔ P.Avail := by
  exact ⟨fun h γ w => h γ w γ ∅ ⟨rfl, rfl⟩, fun h _ w δ _ _ => h δ w⟩

theorem available_one (P : Assn I (A :: .base I.loc :: Γ)) :
    Available 1 P ↔ P.AvailNu := by
  constructor
  · intro h γ w x he hw
    exact h γ w (γ, I.ofName x) {x}
      ⟨x, by simp only [Finset.mem_union, not_or]; exact ⟨he, hw⟩, ∅, ⟨rfl, rfl⟩, rfl⟩
  · rintro h γ w δ B ⟨x, hx, C, ⟨rfl, _⟩, _⟩
    rw [Finset.mem_union, not_or] at hx
    exact h γ w x hx.1 hx.2

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)
    {n : ℕ} (P : Assn I (A :: context I n Γ))

include he hi h1 h2 in
/-- At any one fresh tuple, existence of a compatible part characterizes
absence of *every* blocking path through the prefix. -/
theorem nonblocking_iff {γ : I.env Γ} {w : W} {δ : I.env (context I n Γ)} {B : Finset N}
    (hc : Choices I n γ (supp γ ∪ supp w) δ B) :
    ¬ I.M.Blocked ((introNames n P).den γ) w ↔ ∃ a p, p ∈ P.sat (δ, a) ∧ ∃ t, Join w p t := by
  rw [introNames, (behavior he hi h1 hc _ w (Finset.Subset.refl _)).2.1]
  have ret : (RTm.inhale A P (RTm.exit (.var .z))).den δ = I.inhale A (P.fam δ) := by
    simp only [RTm.den, Model.val, Model.var, Tree.bind_ret]
  rw [ret]
  change ¬ I.M.Blocked (Tree.op (inhA _ A (P.fam δ))) w ↔ _
  rw [blocked_op_iff]
  change ¬ some (inhaleSet (P.fam δ) w) = some ∅ ↔ _
  rw [Option.some.injEq]
  exact Set.nonempty_iff_ne_empty.symm.trans (ResourceLaws.inhale_iff h2 (P.fam δ) w)

include he hi h1 h2 in
theorem available_iff : Available n P ↔ ∀ γ w, ¬ I.M.Blocked ((introNames n P).den γ) w := by
  constructor
  · intro h γ w
    obtain ⟨δ, B, hc⟩ := exists_choices n γ (supp γ ∪ supp w)
    exact (nonblocking_iff he hi h1 h2 P hc).mpr (h γ w δ B hc)
  · exact fun h γ w _ _ hc => (nonblocking_iff he hi h1 h2 P hc).mp (h γ w)

include he hi h1 h2 in
/-- Existential and universal readings of the fresh vector coincide. -/
theorem available_exists : Available n P ↔ ∀ (γ : I.env Γ) (w : W),
    ∃ δ B, Choices I n γ (supp γ ∪ supp w) δ B ∧
      ∃ a p, p ∈ P.sat (δ, a) ∧ ∃ t, Join w p t := by
  constructor
  · intro h γ w
    obtain ⟨δ, B, hc⟩ := exists_choices n γ (supp γ ∪ supp w)
    exact ⟨δ, B, hc, h γ w δ B hc⟩
  · intro h
    refine (available_iff he hi h1 h2 P).mpr fun γ w => ?_
    obtain ⟨δ, B, hc, a⟩ := h γ w
    exact (nonblocking_iff he hi h1 h2 P hc).mpr a

include he hi h1 in
private theorem valid_new {L : LTyR I Γ k} {F : Assn I Γ} {ε : Fx} {m : Mode}
    {r : RTm I (context I n Γ) k .reg}
    (hr : ValidReg m (liftExit n L) r (freshPre n F) ε) :
    ValidReg m L (generate n r) F (grade n ε) := by
  induction n generalizing Γ with
  | zero => exact hr
  | succ _ ih => exact ValidReg.new he hi h1 (ih hr)

include he hi h1 h2 in
/-- The vector new-inhale total rule. No precision or determinism is
required. The continuation is checked with all generated names in scope. -/
theorem total {L : LTyR I Γ k} {F : Assn I Γ} {ε : Fx}
    {r : RTm I (A :: context I n Γ) k .reg} (hav : Available n P)
    (hr : ValidReg .tot (liftExit n L).wk r (P.star (freshPre n F).wk) ε) :
    ValidReg .tot L (generate n (.inhale A P r)) F (grade n (Fx.none.both ε)) := by
  have part := valid_new he hi h1 (L := L) (F := F) (ValidReg.inhale he hi h1 hr.forget)
  intro γ
  refine ⟨⟨(part γ).1, fun p hp g w j => ?_⟩, (part γ).2⟩
  obtain ⟨δ, B, hc⟩ := exists_choices n γ (supp γ ∪ supp w)
  have bound := behavior he hi h1 hc (.inhale A P r) w (Finset.Subset.refl _)
  rw [bound.2.1, bound.2.2.1]
  have hp' := pre_holds hc Finset.subset_union_left hp
  obtain ⟨a, q, hq, hfit⟩ := hav γ w δ B hc
  refine total_bind_at (withGhost_equivariant he) (c := I.inhale A (P.fam δ))
    (supports_inhale P δ) (supports_postOf (P.star (freshPre n F).wk) δ id fun _ _ => rfl)
    (triple_inhale (M₀ := I.mach) h1 (P.fam δ) ((freshPre n F).supports δ)) hp' j
    ⟨not_diverges_op, not_blocked_inhale (M₀ := I.mach) h2 _ hq hfit⟩ ∅ ?_
  intro _ x v p' _ _ j' h
  exact (hr (δ, x)).1.2 p' h g v j'

end SSA.FreshRefill.Proofs
