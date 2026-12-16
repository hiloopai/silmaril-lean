module

public import Silmaril.SSA.Refinement.Reorder.Principal.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.FrameStart

/-! Frame comparison, adapting Neel Krishnaswami’s SC frame proof. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {D s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p f pf : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

variable {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
  {I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
    Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem live_ids (r : FrRelOf E t f I u v) : u.2.1.pool.dom = v.2.1.pool.dom := by
  cases r with
  | thr ht _ _ _ => exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)
  | out _ _ _ => rfl
  | done => rfl

include hw hs in
theorem frame (h : NoFault.LeS M sem (fun _ => ∅) D c c' p) (join : Join p f pf) :
    NoFault.LeS M sem (fun _ => ∅) D c c' pf := by
  refine ⟨domain_frame hw hs h.left join, domain_frame hw hs h.right join, ?_⟩
  intro E _ B q t T o sub start tok fit
  obtain ⟨gf, gfJoin, named, fits⟩ := frame_start hw hs join E B q t T o start fit
  let I := fun K σ x (_ : Tree (thrSigF 𝔸 Fml S).R X) (_ : Part 𝔸 W Fml) => FrSound M sem E t f K σ x
  have down := frame_sim_of (I := I) (frInv_sound (M := M) (sem := sem) (E := E) (t := t) (f := f))
  have up := unframe_sim_of (I := I) (frInv_sound (M := M) (sem := sem) (E := E) (t := t) (f := f))
  have left := FrRelOf.one (I := I) (frame_sound hw hs h.left sub named tok fits) join gfJoin
  have right := FrRelOf.one (I := I)
    (frame_sound hw hs h.right sub named tok (fits_one_iff.mp fits)) join gfJoin
  have cmp := h.pool (E.framed sem t f) B (q, some gf) t T o sub named tok fits
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro σ r ⟨empty, K, run⟩
    obtain ⟨⟨L, τ, y⟩, path, rel⟩ := down.reach left run
    have gone : τ.pool.dom = ∅ := (live_ids rel).symm.trans empty
    obtain ⟨K', path'⟩ := (cmp.base.ends τ y ⟨gone, L, path⟩).2
    obtain ⟨_, run', rel'⟩ := up.reach right path'
    refine ⟨empty, ?_⟩
    cases rel with
    | thr ht _ _ _ => exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [gone]; simp)
    | out ht hj _ =>
      cases rel' with
      | thr ht' _ _ _ => exact absurd (FMap.mem_dom_of_eq_some ht') (by rw [gone]; simp)
      | out ht' hj' _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
        obtain rfl := join_func hj hj'
        exact ⟨_, run'⟩
    | done =>
      cases rel' with
      | done => exact ⟨_, run'⟩
  · rintro r ⟨K, σ, run⟩
    obtain ⟨⟨L, τ, y⟩, path, rel⟩ := down.reach left run
    obtain ⟨L', τ', path'⟩ := cmp.base.covers y ⟨L, τ, path⟩
    obtain ⟨⟨K', σ', r'⟩, run', rel'⟩ := up.reach right path'
    have eq : y.1 = r := by cases rel <;> rfl
    have eq' : y.1 = r' := by cases rel' <;> rfl
    exact ⟨K', σ', by rw [← eq, eq']; exact run'⟩
  · rintro r ⟨K, σ, run, div⟩
    obtain ⟨⟨L, τ, y⟩, path, rel⟩ := down.reach left run
    obtain ⟨L', τ', path', div'⟩ := cmp.base.divAt y ⟨L, τ, path, down.div rel div⟩
    obtain ⟨⟨K', σ', r'⟩, run', rel'⟩ := up.reach right path'
    have eq : y.1 = r := by cases rel <;> rfl
    have eq' : y.1 = r' := by cases rel' <;> rfl
    rw [← eq, eq']
    exact ⟨K', σ', run', up.div rel' div'⟩
  · exact fun run => up.inf right (cmp.base.infs (down.inf left run))
  · rintro _ rfl r ⟨K, σ, run, live, dead⟩
    obtain ⟨⟨L, τ, y⟩, path, rel⟩ := down.reach left run
    obtain ⟨L', τ', path', live', dead'⟩ :=
      cmp.extra _ rfl y ⟨L, τ, path, live_ids rel ▸ live, up.dead rel dead⟩
    obtain ⟨⟨K', σ', r'⟩, run', rel'⟩ := up.reach right path'
    have eq : y.1 = r := by cases rel <;> rfl
    have eq' : y.1 = r' := by cases rel' <;> rfl
    rw [← eq, eq']
    exact ⟨K', σ', run', (live_ids rel').symm ▸ live', down.dead rel' dead'⟩

end SSA.Refinement.Reorder.Proofs
