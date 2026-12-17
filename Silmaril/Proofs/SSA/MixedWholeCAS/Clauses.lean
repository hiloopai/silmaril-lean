module

public import Silmaril.SSA.MixedWholeCAS.Rules.Defs
public import Silmaril.SSA.MixedSafety.Family.Thms

public section

namespace SSA.MixedWholeCAS.Proofs

open Nom SepAlg RAV RAV.Atomic Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {A F L : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  {sem : RSem A (CMem A F) L} {app : F → Val A → L}

theorem owns_smul (π : FinPerm A) {a : A} {p : APart A F L} (h : Owns a p) :
    Owns (π a) (π • p) := by
  obtain ⟨f, t, g, j⟩ := h
  have h' := NomSepAlg.join_smul π j
  rw [smul_acell, ACell.smul_full] at h'
  exact ⟨π • f, t, π • g, h'⟩

theorem names : (clauses sem app).Names := by
  have h := atFam_names (semR := sem) (app := app)
  rintro (k | (_ | _ | _ | _)) C e <;> try exact h _ C e
  cases e
  exact fun hv hV hp c => ⟨c.1, h _ (casCl sem app) rfl hv hV hp c.2⟩

theorem equiv (h : (Protocols.atFam sem app).Equiv) : (clauses sem app).Equiv := by
  rintro (k | (_ | _ | _ | _)) C e <;> try exact h _ C e
  cases e
  exact fun π {_ _ _ _ _} c => ⟨owns_smul π c.1, h _ (casCl sem app) rfl π c.2⟩

theorem forget (h : (Protocols.atFam sem app).Forget) : (clauses sem app).Forget := by
  rintro (k | (_ | _ | _ | _)) C e <;> try exact h _ C e
  cases e
  exact fun hv hV hp hk c => ⟨c.1, h _ (casCl sem app) rfl hv hV hp hk c.2⟩

/-- Ownership to add at one instruction, before any continuation runs. -/
@[expose] def guardAt : (k : (gsigW A F).Kind) → (gsigW A F).Arg k → APart A F L → Prop
  | .inl (.inr .cas), v, p => Owns v.1 p
  | _, _, _ => True

variable {k : (gsigW A F).Kind} {v : (gsigW A F).Arg k} {D : Finset A} {V : RA.View A}
  {p : APart A F L} {Q : RPostQ A (CMem A F) L ((gsigW A F).Ret k)} {Sp : RPostS A (CMem A F) L}

local notation "El" => SSA.Ref.TyDen (Std.base A)

/-- For an isolated instruction all recursive obligations are returns, so
the original rule already discharges them. -/
theorem one (hg : guardAt k v p)
    (h : ASafeW sem app Q Sp D V (Tree.node ⟨.inl k, v⟩ Tree.ret) p) :
    Safe sem app El Q Sp D V (Tree.node ⟨.inl k, v⟩ Tree.ret) p := by
  let E := ghostFamily El (StW A F) (clauses sem app)
  have ret : ∀ D' V' (x : (gsigW A F).Ret k) p',
      ASafeW sem app Q Sp D' V' (Tree.ret x) p' → Safe sem app El Q Sp D' V' (Tree.ret x) p' :=
    fun _ _ _ _ r => rSafeX_ret_iff.mpr (rSafeX_ret_iff.mp r)
  cases e : E k with
  | none =>
    have old : atFamW sem app k = none := by
      rcases k with ((k | (_ | _ | _ | _)) | k) <;> first | rfl | cases e
    obtain ⟨sup, hv, hs⟩ := (base_iff old).mp h
    refine (base_iff e).mpr ⟨sup, hv, fun g m j => ?_⟩
    obtain ⟨ok, step⟩ := hs g m j
    refine ⟨ok, fun B b W n s fresh => ?_⟩
    obtain ⟨t, j', r⟩ := step B b W n s fresh
    exact ⟨t, j', ret _ _ _ _ r⟩
  | some C =>
    have lift : ∃ H, atFamW sem app k = some H ∧
        ∀ K, H.holds v D V p K → C.holds v D V p K := by
      rcases k with ((k | (_ | _ | _ | _)) | k) <;> cases e
      all_goals refine ⟨_, rfl, fun _ hx => ?_⟩
      all_goals first | exact hx | exact ⟨hg, hx⟩
    obtain ⟨H, old, up⟩ := lift
    obtain ⟨sup, hv, hs⟩ := (rSafeX_extra_iff old).mp h
    exact (rSafeX_extra_iff e).mpr ⟨sup, hv, up _ (H.mono ret hs)⟩

end SSA.MixedWholeCAS.Proofs
