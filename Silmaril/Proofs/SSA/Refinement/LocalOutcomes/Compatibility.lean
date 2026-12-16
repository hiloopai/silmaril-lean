module

public import Silmaril.SSA.Refinement.LocalOutcomes.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms

/-! New Silmaril proofs comparing (T) with **Neel Krishnaswami**'s
faults and stuck observation in *ssa-v2*, refinement §§4.1, 4.11–4.12,
revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. -/

public section

universe u

namespace SSA.Pool.LocalOutcomes.CompatibilityProofs

open Nom SepAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p z : Part 𝔸 W Fml} {o : Option Fml}
  {σ : Cfg 𝔸 S W Fml X} {E : Pool.Env 𝔸 W Fml X} {q q' : E.Q}

theorem thrFault_iff : ThrFault M sem D c p o ↔ ThreadFault M sem D o c p := by
  constructor
  · intro h
    cases h with
    | act eq j bad => exact ⟨_, _, eq, fun ok => ok ⟨_, _, j, .inl bad⟩⟩
    | frame eq j st dis bad =>
      exact ⟨_, _, eq, fun ok => ok ⟨_, _, j, .inr ⟨_, _, _, st, dis, fun ⟨h, hj⟩ => bad h hj⟩⟩⟩
    | stop eq bad => exact ⟨_, _, eq, fun ⟨Q, hq, hp⟩ => bad Q hq hp⟩
    | fork eq bad | join eq bad | detach eq bad | newlock eq bad | acquire eq bad
    | release eq bad | destroy eq bad => exact ⟨_, _, eq, bad⟩
  · rintro ⟨⟨k | k, v⟩, κ, eq, bad⟩
    · obtain ⟨_, _, j, hn | ⟨_, _, _, st, dis, hn⟩⟩ := Classical.not_not.mp bad
      · exact .act eq j hn
      · exact .frame eq j st dis (fun h hj => hn ⟨h, hj⟩)
    cases k with
    | fork => cases v; exact .fork eq bad
    | stop => exact .stop eq (fun Q hq hp => bad ⟨Q, hq, hp⟩)
    | join => exact .join eq bad
    | detach => exact .detach eq bad
    | newlock => exact .newlock eq bad
    | acquire => exact .acquire eq bad
    | release => exact .release eq bad
    | destroy => exact .destroy eq bad

theorem lfault_iff : LFault M sem D σ ↔ LocalFault M sem D σ := by
  simp only [LFault, LocalFault, thrFault_iff]

theorem thrFault_base_iff {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
    ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o ↔ ActionFault M D ⟨k, v⟩ p.1 := by
  rw [thrFault_iff, threadFault_node]
  exact not_not

theorem thrFault_iff_empty (hw : NomSepAlg.W1 𝔸 W) :
    ThrFault M sem D c p o ↔ ThrFault M sem ∅ c p o := by
  have same : ∀ a, Permitted M sem D o p a ↔ Permitted M sem ∅ o p a := by
    rintro ⟨k | k, v⟩
    · exact not_congr (actionFault_iff_empty hw)
    · cases k <;> rfl
  simp only [thrFault_iff, ThreadFault, same]

theorem lfault_iff_empty (hw : NomSepAlg.W1 𝔸 W) :
    LFault M sem D σ ↔ LFault M sem ∅ σ := by
  simp only [LFault, thrFault_iff_empty hw]

theorem dead_iff (fit : FitsAt sem σ (E.part q) z) (nf : ¬ LFault M sem D σ) :
    (sys M sem E).Dead (D, σ, q) ↔
      (∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c) ∧
      (∀ b v, ¬ (sys M sem E).move (D, σ, q) b v) := by
  rw [lfault_iff] at nf
  constructor
  · rintro ⟨nb, disabled⟩
    exact (disabled_iff fit nf nb).mp disabled
  · rintro ⟨wait, still⟩
    have nb : ¬ σ.AtBot := by
      rintro ⟨t, p, ht⟩
      obtain ⟨a, κ, eq, _⟩ := wait t _ p ht
      exact Tree.bot_ne_node a κ eq
    exact ⟨nb, (disabled_iff fit nf nb).mpr ⟨wait, still⟩⟩

private theorem fits_endpoint {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (fit : Fits sem u.2.1 (E.part u.2.2)) (hr : (sys M sem E).Reach u v) :
    Fits sem v.2.1 (E.part v.2.2) := by
  cases hr with
  | refl => exact fit
  | tail _ tr =>
    rcases tr with step | ⟨_, move⟩
    · cases step with
      | mk hf st _ => exact st.fits ⟨_, hf⟩
    · cases move with
      | mk _ _ _ hf _ => exact hf

theorem stuckAt_iff (fit : Fits sem σ (E.part q))
    (nf : ∀ D' σ', (sys M sem E).Reach (D, σ, q) (D', σ', q') → ¬ LFault M sem D' σ') :
    StuckAt M sem E D σ q q' ↔
      ∃ D' σ' z', (sys M sem E).Reach (D, σ, q) (D', σ', q') ∧
        σ'.pool.dom ≠ ∅ ∧ FitsAt sem σ' (E.part q') z' ∧
        (∀ t c p, σ'.pool.val t = some (c, p) → Waits M σ' z'.1 c) ∧
        (∀ b v, ¬ (sys M sem E).move (D', σ', q') b v) := by
  constructor
  · rintro ⟨D', σ', hr, live, dead⟩
    obtain ⟨z', hz⟩ := fits_endpoint fit hr
    exact ⟨D', σ', z', hr, live, hz, (dead_iff hz (nf D' σ' hr)).mp dead⟩
  · rintro ⟨D', σ', _, hr, live, hz, rest⟩
    exact ⟨D', σ', hr, live, (dead_iff hz (nf D' σ' hr)).mpr rest⟩

end SSA.Pool.LocalOutcomes.CompatibilityProofs
