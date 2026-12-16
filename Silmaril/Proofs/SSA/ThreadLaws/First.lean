module

public import Silmaril.Proofs.SSA.ThreadLaws.Reserve

/-! Finish the local child first, retaining a scoped, possibly nonlocal parent. -/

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

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem set_child (hne : t ≠ a) (b b' e : Thread) (x y v : Resource) :
    (park σ t a Q b e x v).setThr a b' y = park σ t a Q b' e y v := by
  simp only [park, Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.insert_insert_mid]
  rw [FMap.insert_comm _ hne]

noncomputable abbrev parent (d : Tree (thrSigF 𝔸 Fml S).R Y) (r : Y → Thread) (a : 𝔸) :=
  Tree.bind d fun x => awaitChild a (r x)
noncomputable abbrev stopAfter (c : Tree (thrSigF 𝔸 Fml S).R Z) : Thread :=
  Tree.bind c fun _ => Tree.stopT

local notation "L" => spawn P Q (stopAfter c) (parent d r)
local notation "R" => Tree.bind c (fun _ => Tree.bind d r)

include hW hI hP hE hsem in
theorem first (hd : Scoped d)
    (ht : ∀ pc pp, pc ∈ sem P → Join pc pp p → Total M D₀ c pc)
    (hl : SafeRet M sem D₀ L p) (hr : SafeRet M sem D₀ R p) : Equiv M sem D₀ L R p := by
  refine equiv_of_seen hl hr ?_
  intro E _ D t σ q o hD hw hw'
  have htD : t ∈ D := (Cfg.supports_thr hw.known.pool hw.val).1
  have matchAt (a : 𝔸) (pc pp v : Resource) (B : Finset 𝔸) (x : Z) (pc' : Resource)
      (ha : a ∉ D ∪ B) (hp : Precise sem P) (hc : pc ∈ sem P) (hj : Join pc pp p)
      (hh : Join pp (hdl W a Q) v) (hx : Path M c pc B x pc') (hB : Disjoint B D) :
      let ξ := park σ t a Q Tree.stopT (parent d r a) pc' v
      ∃ p', Join pc' pp p' ∧
        (sys M sem E).Reach (D, σ.setThr t L p, q) (insert a (D ∪ B), ξ, q) ∧
        (sys M sem E).Reach (D, σ.setThr t R p, q) (D ∪ B, σ.setThr t (Tree.bind d r) p', q) ∧
        Together M sem E 2 (insert a (D ∪ B), σ.setThr t (Tree.bind d r) p', q)
          (insert a (D ∪ B), ξ, q) := by
    have haD := fun h => ha (Finset.mem_union_left B h)
    have hta : t ≠ a := fun e => haD (e ▸ htD)
    have hb := Finset.disjoint_insert_right.mpr ⟨fun h => ha (Finset.mem_union_right D h), hB⟩
    have hs := (Ahead.mk (M := M) hw.known haD hw.val hp hc hj hh).step hw.good.fits
    rw [park_set] at hs
    have hchild := wait_after hW hw (Sys.Reach.step hs) (s := a)
      ((FMap.val_insert_of_ne _ hta.symm _).trans (FMap.val_insert_self _ _ _))
    have hl := hx.reaches hW hI (join_emp pc) (join_emp pc') hb hchild
    rw [set_child hta, Finset.insert_union] at hl
    have hpar := (Sys.Reach.step hs).trans hl
    obtain ⟨p', hj', hr⟩ := hx.run hW hI hj hB hw'
    rw [Cfg.setThr_setThr] at hr
    have hv := wait_after hW hw hpar (s := t) (FMap.val_insert_self _ _ _)
    have hu := wait_after hW hw' hr.reach (s := t) (FMap.val_insert_self _ _ _)
    exact ⟨p', hj', hpar, hr.reach, .work (.before r) hd (pair_park ha hj' hh hu hv)⟩
  constructor
  · intro ho
    obtain ⟨a, pc, pp, v, ha, hp, hc, hj, hh, ho'⟩ := front_fork hW hI hP hE hsem hw ho
    have hs := (Ahead.mk (M := M) hw.known ha hw.val hp hc hj hh).step hw.good.fits
    rw [park_set] at hs ho'
    have hta : t ≠ a := fun e => ha (e ▸ htD)
    have hchild := wait_after hW hw (Sys.Reach.step hs) (s := a)
      ((FMap.val_insert_of_ne _ hta.symm _).trans (FMap.val_insert_self _ _ _))
    obtain ⟨B, x, pc', _, hx, hj', hb, ho''⟩ := (ht pc pp hc hj).front hW hI hP hE hsem
      (hD.trans (Finset.subset_insert _ _)) (join_emp pc) hchild ho'
    obtain rfl := join_func hj' (join_emp pc')
    rw [set_child hta, Finset.insert_union] at ho''
    obtain ⟨ha', hB⟩ := Finset.disjoint_insert_right.mp hb
    obtain ⟨_, _, _, hr, hm⟩ := matchAt a pc pp v B x _ (by simp [ha, ha']) hp hc hj hh hx hB
    exact Obs.pre hr (unreserve ((hm.observations hW hI).mpr ho''))
  · intro ho
    obtain ⟨hp, pc, pp, hc, hj, _⟩ := (hw.good.safe _ _ _ hw.val).unfold.fork P Q _ rfl
    obtain ⟨B, x, pc', p', hx, hj', hB, ho'⟩ := (ht pc pp hc hj).front hW hI hP hE hsem hD hj hw' ho
    rw [Cfg.setThr_setThr] at ho'
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (D ∪ B)
    obtain ⟨v, hh⟩ := handle_join (Cfg.supports_thr hw.known.pool hw.val).2.2
      (fun h => ha (Finset.mem_union_left B h)) hj Q
    obtain ⟨_, hj'', hs, hr, hm⟩ := matchAt a pc pp v B x pc' ha hp hc hj hh hx hB
    obtain rfl := join_func hj'' hj'
    exact reserve hW hE hsem (Known.reach hW hr hw'.known) hw.known Finset.subset_union_left
      (fun _ h' => Obs.pre hs ((hm.observations hW hI).mp h')) ho'

end SSA.Pool.ThreadLaws
