module

public import Silmaril.Proofs.SSA.ThreadLaws.Reserve

/-! The repaired fork-join law on a scoped tree, including partial and nonlocal children. -/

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

open Silmaril.SSA.ThreadLaws

variable {Y Z : Type} {P Q : Fml} {D₀ B : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Tree (thrSigF 𝔸 Fml S).R Y}
  {r : Y → Tree (thrSigF 𝔸 Fml S).R X} {pc pp p : Part 𝔸 W Fml} {o : Obs S E}
  (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
  (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

local notation "U" => sys M sem E

include hW hI hP hE hsem in
theorem scopedJoin (hc : Scoped c) (e : Thread)
    (hl : SafeRet M sem D₀ (spawn P Q (Tree.bind c fun _ => Tree.stopT) fun a => awaitChild a e) p)
    (hr : SafeRet M sem D₀ (Tree.bind c fun _ => e) p) :
    Equiv M sem D₀ (spawn P Q (Tree.bind c fun _ => Tree.stopT) fun a => awaitChild a e)
      (Tree.bind c fun _ => e) p := by
  refine equiv_of_seen hl hr ?_
  intro E _ D t σ q o _ hw hw'
  let C : Thread := Tree.bind c fun _ => Tree.stopT
  let L := spawn P Q C fun a => awaitChild a e
  let R := Tree.bind c fun _ => e
  have matchAt (a : 𝔸) (pc pp v : Resource) (ha : a ∉ D) (hp : Precise sem P)
      (hc' : pc ∈ sem P) (hj : Join pc pp p) (hh : Join pp (hdl W a Q) v) :
      let ξ := park σ t a Q C (awaitChild a e) pc v
      (sys M sem E).step (D, σ.setThr t L p, q) (insert a D, ξ, q) ∧
        Together M sem E 2 (insert a D, σ.setThr t R p, q) (insert a D, ξ, q) := by
    have hs := (Ahead.mk (M := M) hw.known ha hw.val hp hc' hj hh).step hw.good.fits
    rw [park_set] at hs
    have hv := wait_after hW hw (Sys.Reach.step hs) (s := t) (FMap.val_insert_self _ _ _)
    exact ⟨hs, .work (.child e) hc (pair_park ha hj hh hw' hv)⟩
  constructor
  · intro ho
    obtain ⟨a, pc, pp, v, ha, hp, hc', hj, hh, ho'⟩ := front_fork hW hI hP hE hsem hw ho
    simp only [park_set] at ho'
    have h := (matchAt a pc pp v ha hp hc' hj hh).2
    exact unreserve ((h.observations hW hI).mpr ho')
  · intro ho
    obtain ⟨hp, pc, pp, hc', hj, _⟩ := (hw.good.safe _ _ _ hw.val).unfold.fork P Q _ rfl
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
    obtain ⟨v, hh⟩ := handle_join (Cfg.supports_thr hw.known.pool hw.val).2.2 ha hj Q
    obtain ⟨hs, h⟩ := matchAt a pc pp v ha hp hc' hj hh
    exact reserve hW hE hsem hw'.known hw.known subset_rfl
      (fun _ h' => Obs.pre (Sys.Reach.step hs) ((h.observations hW hI).mp h')) ho

end SSA.Pool.ThreadLaws
