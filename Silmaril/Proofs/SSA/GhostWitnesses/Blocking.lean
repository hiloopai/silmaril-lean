module

public import Silmaril.SSA.ResourceLaws.Refill.Thms

/-! Exact blocking test for Neel Krishnaswami's sequential ghost machine,
theory §§5.2–3, 8.4. No change to the effect algebra. -/

public section

namespace SSA.GhostWitnesses.Proofs

open Nom SepAlg Machine Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty}
  (Q : Assn I Γ) (R : Assn I (A :: Γ)) (γ : I.env Γ)

private theorem unit_supp (u : I.ty .unit) : supp (𝔸 := 𝔸) u = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

private theorem remove_iff (w g : W) :
    I.M.Exits (I.exhale .unit (Q.wk.fam γ)) w ∅ .unit g ↔ ∃ p ∈ Q.sat γ, Join g p w := by
  constructor
  · intro ex
    obtain ⟨O, h, t, _⟩ := exits_op_iff.mp ex
    have e : exhaleSet (Q.wk.fam γ) w = O := orFault_eq_some h
    rw [← e] at t
    obtain ⟨u, g', p, j, hp, eq⟩ := t
    have same : g' = g := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty eq.symm).1
    exact ⟨p, hp, same ▸ j⟩
  · rintro ⟨p, hp, j⟩
    have e : Res.mk ∅ (PUnit.unit, g) ∈ exhaleSet ((Q.wk (A := .unit)).fam γ) w := by
      refine ⟨.unit, g, p, j, hp, ?_⟩
      rw [unit_supp (I := I), Finset.empty_sdiff]
    apply exits_op_iff.mpr
    refine ⟨_, ?_, e, Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
    exact ite_eq_right (Set.nonempty_of_mem e).ne_empty

/-- A blocking path exists exactly when some removal leaves no nominal
refill. Ambiguous removals are allowed. An impossible exhale faults. -/
theorem blocked_iff (he : I.mach.Equivariant) (w : W) :
    I.M.Blocked ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => I.inhale A (R.fam γ)) w ↔
      ∃ g p, p ∈ Q.sat γ ∧ Join g p w ∧ inhaleSet (R.fam γ) g = ∅ := by
  have eqv : I.M.Equivariant := withGhost_equivariant he
  constructor
  · intro b
    rcases Halts.of_bind eqv eqv.block (supports_exhale (Q.wk (A := .unit)) γ) b ∅ with
      k | ⟨B, u, g, ex, _, k⟩
    · change I.M.Blocked (I.exhale .unit (Q.wk.fam γ)) w at k
      have bad := blocked_op_iff.mp k
      change orFault (exhaleSet ((Q.wk (A := .unit)).fam γ) w) = some ∅ at bad
      rw [orFault_eq_some bad, orFault] at bad
      simp at bad
    · obtain ⟨O, h, t, _⟩ := exits_op_iff.mp ex
      have e : exhaleSet ((Q.wk (A := .unit)).fam γ) w = O := orFault_eq_some h
      rw [← e] at t
      obtain ⟨a, g', p, j, hp, eq⟩ := t
      rw [unit_supp (I := I), Finset.empty_sdiff] at eq
      have same : g = g' := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty eq).1
      subst g'
      change I.M.Blocked (I.inhale A (R.fam γ)) g at k
      exact ⟨g, p, hp, j, Option.some.inj (blocked_op_iff.mp k)⟩
  · rintro ⟨g, p, hp, j, e⟩
    have x := (remove_iff Q γ w g).mpr ⟨p, hp, j⟩
    have b : I.M.Blocked (I.inhale A (R.fam γ)) g := blocked_op_iff.mpr (congrArg some e)
    exact Halts.bind_right (fun π h _ => supports_inhale R γ π h) x (Finset.disjoint_empty_left _) b

/-- W2 makes room necessary as well as sufficient to exclude every
blocking path of the refill, across environments and whole states. -/
theorem room_nonblocking (he : I.mach.Equivariant) (h2 : NomSepAlg.W2 𝔸 W) :
    Q.Room R ↔ ∀ γ w, ¬ I.M.Blocked
      ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => I.inhale A (R.fam γ)) w := by
  rw [ResourceLaws.room_iff h2]
  constructor
  · rintro h γ w b
    obtain ⟨g, p, hp, j, e⟩ := (blocked_iff Q R γ he w).mp b
    exact (h γ p hp g w j).ne_empty e
  · intro h γ p hp g w j
    exact Set.nonempty_iff_ne_empty.mpr fun e => h γ w ((blocked_iff Q R γ he w).mpr ⟨g, p, hp, j, e⟩)

/-- Havoc alone never blocks under W2. This does not certify safety
without an owned part, or nonblocking of the continuation. -/
theorem havoc_never_blocked (he : I.mach.Equivariant) (h2 : NomSepAlg.W2 𝔸 W) (w : W) :
    ¬ I.M.Blocked (I.havocT (Q.wk.fam γ)) w := by
  have room : Q.Room (Q.wk (A := .unit)) := fun _ p hp g u j => ⟨.unit, p, hp, u, j⟩
  exact (room_nonblocking Q Q.wk he h2).mp room γ w

end SSA.GhostWitnesses.Proofs
