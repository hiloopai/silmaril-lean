module

public import Silmaril.Proofs.SSA.ThreadLaws.Together

/-! Reserve a fresh id while preserving exact observables at the original pool.
The renaming argument follows Neel Krishnaswami’s PoolLe.of_sreach and ShowsLeS.forget. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {Q : Fml} {c : Option (Tree (thrSigF 𝔸 Fml S).R X)}
  {d e : Tree (thrSigF 𝔸 Fml S).R X} {pc pp p g z : Part 𝔸 W Fml}
  {s : 𝔸} {B N : Finset 𝔸}
local notation "PoolCfg" => Cfg 𝔸 S W Fml X
local notation "SlotValue" => Option (Fml × ThrE (Part 𝔸 W Fml))
local notation "U" => sys M sem E
variable {D' : Finset 𝔸} {o : Obs S E}
  (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hE hsem in
theorem reserve (hk : Known E D' σ q) (hk' : Known E D τ q) (hd : D ⊆ D')
    (h : ∀ o : Obs S E, o.seen U (insert a D', σ, q) → o.seen U (D, τ, q))
    (ho : o.seen U (D', σ, q)) : o.seen U (D, τ, q) := by
  have hR : MoreRel E D' {a} (D', σ, q) (insert a D', σ, q) := by
    refine ⟨subset_rfl, hk, 1, fun _ _ => rfl, ?_⟩
    rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl), one_smul, one_smul, Finset.union_singleton]
  have hS := more_sim (M := M) hW hE hsem hk.env {a}
  cases o with
  | ends ξ q' =>
    obtain ⟨he, _, hr⟩ := ho
    obtain ⟨_, hr', _, _, π, hπ, rfl⟩ := hS.reach hR hr
    exact Ends.rename hE hsem hk' (fun x hx => hπ x (hd hx))
      (h (.ends (π • ξ) (π • q')) ⟨by simp [he], _, hr'⟩)
  | covers q' =>
    obtain ⟨_, _, hr⟩ := ho
    obtain ⟨_, hr', _, _, π, hπ, rfl⟩ := hS.reach hR hr
    exact Covers.rename hE hsem hk' (fun x hx => hπ x (hd hx)) (h (.covers (π • q')) ⟨_, _, hr'⟩)
  | divAt q' =>
    obtain ⟨_, _, hr, hv⟩ := ho
    obtain ⟨_, hr', hh⟩ := hS.reach hR hr
    have hv' := hS.div hh hv
    obtain ⟨_, _, π, hπ, rfl⟩ := hh
    exact DivAt.rename hE hsem hk' (fun x hx => hπ x (hd hx)) (h (.divAt (π • q')) ⟨_, _, hr', hv'⟩)
  | infs => exact h .infs (hS.inf hR ho)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem unreserve (ho : o.seen U (insert a D, σ, q)) : o.seen U (D, σ, q) := by
  let R := fun u v : State => v.1 ⊆ u.1 ∧ v.2 = u.2
  have hR : R (insert a D, σ, q) (D, σ, q) := ⟨Finset.subset_insert _ _, rfl⟩
  have hS : (U).Sim U R := fewer_sim
  cases o with
  | ends =>
    obtain ⟨he, _, hr⟩ := ho
    obtain ⟨⟨_, _⟩, hr', _, rfl⟩ := hS.reach hR hr
    exact ⟨he, _, hr'⟩
  | covers =>
    obtain ⟨_, _, hr⟩ := ho
    obtain ⟨⟨_, _⟩, hr', _, rfl⟩ := hS.reach hR hr
    exact ⟨_, _, hr'⟩
  | divAt =>
    obtain ⟨_, _, hr, hv⟩ := ho
    obtain ⟨⟨_, _⟩, hr', hh⟩ := hS.reach hR hr
    have hv' := hS.div hh hv
    obtain ⟨_, rfl⟩ := hh
    exact ⟨_, _, hr', hv'⟩
  | infs => exact hS.inf hR ho

variable {child : Tree (thrSigF 𝔸 Fml S).R X} {v : Part 𝔸 W Fml}

theorem pair_park (ha : a ∉ D) (hj : Join pc pp p) (hh : Join pp (hdl W a Q) v)
    (hl : Waiting M sem E t e p (D, σ.setThr t e p, q))
    (hr : Waiting M sem E t d v (insert a D, park σ t a Q child d pc v, q)) :
    Pair M sem E t a Q (some child) d e pc v p (insert a D)
      (σ.setThr t e p) (park σ t a Q child d pc v) q := by
  have hp := (Cfg.supports_thr hl.known.pool hl.val).2.2
  have hp' := join_hdl_of_not_mem Q (fun hm => ha (handle_dom hp hm))
  obtain ⟨w, hw, hw'⟩ := join_assoc hj hp'
  obtain rfl := join_func hw hh
  exact ⟨⟨hl.val, (park_set _ _ _ _).symm⟩, ⟨_, join_comm hw', hp'⟩, Finset.mem_insert_self _ _,
    by rw [Finset.erase_insert ha]; exact hl.known, hr.known, hl.good.mono (Finset.subset_insert _ _),
    hr.good⟩

end SSA.Pool.ThreadLaws
