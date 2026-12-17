module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Fits
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Retable
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms

/-! Construct a merged move for each of the two kinds of inherited permission.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

public section

universe u

namespace SSA.GuardedLiberalJoin.Proofs

open Pool Nom SepAlg
open V6807f849.SC.Pool
open SC.Pool (stripTok LibSt)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {ρ ρ' σ σ' m : Cfg 𝔸 S W Fml X} {q q' : E.Q} {Y Y' z : Part 𝔸 W Fml}
  {B N P : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem other_token {a : 𝔸} (sep : Disjoint (slotIds ρ) (slotIds σ))
    (ha : a ∈ ρ.out.dom) : σ.tok.val a = none :=
  FMap.not_mem_dom_iff.mp fun bad => Finset.disjoint_left.mp sep
    (Finset.mem_union_left _ (Finset.mem_union_right _ ha)) (Finset.mem_union_right _ bad)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem collect {a : 𝔸} {x : X} {p r g g' : Part 𝔸 W Fml}
    (ho : ρ.out.val a = some (x, p)) (hr : Join p (ρ.tokPart a) r) (hj : Join g r g')
    (out : Mix m.out ρ.out σ.out) (tok : Mix m.tok ρ.tok σ.tok)
    (sep : Disjoint (slotIds ρ) (slotIds σ)) (hf : FitsAt sem m g z) :
    Move sem m g (.cont a x p (ρ.tok.val a)) ((m.dropOut a).dropTok a) g' ∧
      Fits sem ((m.dropOut a).dropTok a) g' := by
  have eq : m.tok.val a = ρ.tok.val a := by
    rcases tok a with e | ⟨e, h⟩
    · exact e.1
    · rw [e, other_token sep (FMap.mem_dom_of_eq_some ho), h]
  rw [← eq]
  have j : Join p (m.tokPart a) r := by simpa only [Cfg.tokPart, eq] using hr
  exact ⟨.cont (out.left ho) j hj, z, fit_cont hf (out.left ho) j hj⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem carry (bs : BsEnv sem E (σ, Y, q) B N l acc (σ', Y', q'))
    (mv : Move sem ρ (stripTok P Y) l ρ' (stripTok P Y')) (shown : Fits sem ρ' (stripTok P Y'))
    (mg : MgRel P σ ρ m) (split : Spl m ρ σ) (sep : Disjoint (slotIds ρ) (slotIds σ))
    (prod : BigJoin (σ.part (E.part q)) σ.slots Y) (fit : FitsAt sem m (E.part q) z)
    (old : Disjoint P (ρ.lk.dom ∪ ρ.th.dom)) (fresh : Disjoint l.made (P ∪ z.2.2.2.dom))
    (safe : ∀ a Q, a ∉ P → Orphan ρ.toTbl z a Q → ReflectsEmpty sem P Q) :
    ∃ m' lab, E.move q B N lab acc q' ∧ Move sem m (E.part q) lab m' (E.part q') ∧
      Fits sem m' (E.part q') ∧ MgRel P σ' ρ' m' := by
  cases bs with
  | take per ho hr hj _ =>
    cases mv
    obtain ⟨mv', f'⟩ := collect ho hr hj mg.out.symm mg.tok.symm sep.symm fit
    refine ⟨_, _, per, mv', f', mg.pool, ?_, ?_, mg.rest, mg.tbl⟩
    · exact mg.tok.erase_right (other_token sep.symm (FMap.mem_dom_of_eq_some ho))
    · exact mg.out.erase_right (mg.out.left_none ho)
  | env per new ok post =>
    cases mv with
    | quiet =>
      exact ⟨m, .quiet, per, .quiet ok, fit_quiet split fit prod post ok shown, mg⟩
    | cont ho _ _ =>
      obtain ⟨r, hr, hj⟩ := ok
      obtain ⟨mv', f'⟩ := collect ho hr hj mg.out mg.tok sep fit
      exact ⟨_, _, per, mv', f', (mg.dropOut (mg.out.right_none ho)).dropTok
        (other_token sep (FMap.mem_dom_of_eq_some ho))⟩
    | @node _ l T' act outer =>
      obtain ⟨_, _, aux⟩ := ok
      obtain ⟨_, frame, hj⟩ := Cfg.take_env prod
      obtain ⟨_, frame', hj'⟩ := Cfg.take_env post
      obtain rfl := frame.func (Cfg.env_others frame')
      have sub : Sub Y z := sub_of_slot ((split.prod_iff prod).mp fit.prod) Cfg.env_mem_slots
      obtain ⟨U, a, hu⟩ := retable_node aux hj hj' act mg.tbl
        (Finset.disjoint_left.mp (fresh.mono_right Finset.subset_union_left)) old sub fit.agree safe
      have inner := new _ rfl
      have dis : Disjoint l.new (m.pool.dom ∪ m.out.dom) := by
        refine Finset.disjoint_left.mpr fun k hk hm => ?_
        rw [Finset.mem_union, mg.pool.mem_dom, mg.out.mem_dom] at hm
        have x := Finset.disjoint_left.mp outer hk
        have y := Finset.disjoint_left.mp inner hk
        simp only [Finset.mem_union] at x y
        tauto
      exact ⟨_, _, per, .node a dis, fit_node a fit (fresh.mono_right Finset.subset_union_right),
        mg.withTbl hu⟩

end SSA.GuardedLiberalJoin.Proofs
