module

public import Silmaril.Proofs.SSA.PoolBisim.Core

/-!
# Safety at a thread action with precise current locks

The case analysis adapts Neel Krishnaswami's proof of `Machine.SafeDF.gives`
in *ssa-v2*, `lean/SSA/Thread/TEqRefl.lean`. See `NOTICES/KrishnaswamiSSA`.
Here we need safety only. The table will supply precision again at the next
action, even when a received part has locks. This removes the global
hypothesis about the meaning of every formula.
-/

public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {p : Part 𝔸 W Fml}

theorem safe_gives {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : SafeAt M sem G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hL : LocksPrecise sem p) {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}
    {G' : Finset 𝔸} {p' : Part 𝔸 W Fml} (hg : Gives sem G p k v r m G' p') :
    SafeAt M sem G' (κ r) p' := by
  have hF := hs.unfold
  have hdl_eq : ∀ {a : 𝔸} {Qf Qf' : Fml} {p₀ p₀' : Part 𝔸 W Fml}, Join p₀ (hdl W a Qf) p →
      Join p₀' (hdl W a Qf') p → Qf = Qf' ∧ p₀ = p₀' := fun {a Qf Qf' p₀ p₀'} hj hj' => by
    have e := (hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj'))
    obtain rfl : Qf = Qf' := congrArg Excl.val (Option.some.inj e)
    exact ⟨rfl, join_cancel hj hj'⟩
  cases k with
  | fork =>
    obtain ⟨P, Qf⟩ := v
    obtain ⟨hP, pc, pp, hpc, hj, hcl⟩ := hF.fork P Qf κ rfl
    obtain ⟨pc', pp', hpc', hj', a, ha, rfl, h⟩ := hg
    obtain rfl : pc = pc' := hP p pc pc' hpc hpc' (Sub.of_join_left hj) (Sub.of_join_left hj')
    obtain rfl : pp = pp' := join_cancel (join_comm hj) (join_comm hj')
    obtain ⟨hch, hpar⟩ := hcl a ha
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hj''⟩
    · exact hch.conseq (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    · exact hpar _ hj''
  | stop => exact hg.elim
  | join =>
    obtain ⟨_, _, hj, hall⟩ := hF.join v κ rfl
    obtain ⟨_, _, pq, hj', hpq, hj'', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := hdl_eq hj hj'
    exact hall pq hpq p' hj''
  | detach =>
    obtain ⟨_, _, hj, _, hr⟩ := hF.detach v κ rfl
    obtain ⟨_, hj', _, rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := hdl_eq hj hj'
    exact hr
  | newlock =>
    obtain ⟨hP, pR, p₀, hpR, hj, hall⟩ := hF.newlock v κ rfl
    obtain ⟨pR', p₀', hpR', hj', hℓ, hj'', rfl, rfl⟩ := hg
    obtain rfl : pR = pR' := hP p pR pR' hpR hpR' (Sub.of_join_left hj) (Sub.of_join_left hj')
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj')
    exact hall r hℓ p' hj''
  | acquire =>
    obtain ⟨cl, _, _, hj, hall⟩ := hF.acquire v κ rfl
    obtain ⟨cl', _, pR, p₁', hcl', hj', hpR, hj₁', hj₂', rfl, rfl⟩ := hg
    obtain ⟨cz, hz, _⟩ := cell_sub (Sub.of_join_right hj')
    have hzh : cz.held = false := cell_unheld hj' hcl' hj₁' hz
    obtain rfl : p₁' = (p.1, p.2.1, p.2.2.1.insert v (cz.setHeld true), p.2.2.2) :=
      join_func hj₁' (cell_set hj' hz (Or.inr hzh) true)
    have efml : cl'.fml = cl.fml := (join_cell_fml hj' hz).symm.trans (join_cell_fml hj hz)
    exact hall pR (efml ▸ hpR) _ p' (cell_set hj hz (Or.inr hzh) true) hj₂'
  | release =>
    obtain ⟨cl, _, pR, _, hcl, hj, hpR, hjR, hall⟩ := hF.release v κ rfl
    obtain ⟨cl', _, pR', _, hcl', hj', hpR', hjR', hj'', rfl, rfl⟩ := hg
    obtain ⟨cz, hz, _⟩ := cell_sub (Sub.of_join_right hj)
    have efml : cl'.fml = cl.fml := (join_cell_fml hj' hz).symm.trans (join_cell_fml hj hz)
    have hprec : Precise sem cl.fml := join_cell_fml hj hz ▸ hL v cz hz
    obtain rfl : pR = pR' := hprec p pR pR' hpR (efml ▸ hpR')
      (Sub.trans (Sub.of_join_left hjR) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjR') (Sub.of_join_left hj'))
    obtain ⟨x, hx1, hx2⟩ := join_assoc hjR (cell_set hj hz (Or.inl hcl) false)
    obtain ⟨x', hx1', hx2'⟩ := join_assoc hjR' (cell_set hj' hz (Or.inl hcl') false)
    obtain rfl : x = x' := join_cancel (join_comm hx2) (join_comm hx2')
    obtain rfl : p' = x := join_func hj'' hx1'
    exact hall p' hx1
  | destroy =>
    obtain ⟨Rf, p₀, hj, hall⟩ := hF.destroy v κ rfl
    obtain ⟨Rf', p₀', pR, hj', hpR, hj'', rfl, rfl⟩ := hg
    have e := (cell_full_sub (Sub.of_join_right hj)).symm.trans (cell_full_sub (Sub.of_join_right hj'))
    obtain rfl : Rf = Rf' := congrArg LCell.fml (Option.some.inj e)
    obtain rfl : p₀ = p₀' := join_cancel hj hj'
    exact hall pR hpR p' hj''

end SSA.PoolBisim.Proofs
