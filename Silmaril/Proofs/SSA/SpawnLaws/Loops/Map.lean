module

public import Silmaril.SSA.SpawnLaws.Loops.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Finite

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {c : X → Tree S.R (Z ⊕ X)} {d : Y → Tree S.R (Z ⊕ Y)} {f : X → Tree S.R Y}
  {I : Set (X × W)} {J : Set (Y × W)} {Q : Set (Z × W)} {D : Finset 𝔸}
  (E : M.Equivariant) (N : M.NoInvent)

omit [Infinite 𝔸] in
theorem back_sup (sf : FunSupports (↑D : Set 𝔸) f) :
    FunSupports (↑D : Set 𝔸) (backMap (Z := Z) f) := by
  intro π hp q
  cases q with
  | inl z => exact Tree.smul_ret π (Sum.inl z)
  | inr x =>
    change π • ((f x).bind fun y => Tree.ret (Sum.inr y)) = _
    rw [Tree.smul_bind, sf π hp x]
    congr 1
    funext y
    rw [Tree.smul_ret]
    exact congrArg (fun y => Tree.ret (Sum.inr y)) (smul_inv_smul π y)

variable (m : LoopMap M D c d f I J Q)

include m E N

theorem map_resume {k : Y → Tree S.R Z} (sk : FunSupports (↑D : Set 𝔸) k) (x : X) :
    M.Agree ((c x).bind (Sum.elim Tree.ret fun a => (f a).bind k))
      ((f x).bind fun y => (d y).bind (Sum.elim Tree.ret k)) {h | (x, h) ∈ I} := by
  have h := Agree.prefix E N ((bind_sup m.sc (back_sup m.sf)).apply x)
    ((bind_sup m.sf m.sd).apply x) (resume_sup sk) (m.step x)
  have e : (fun q => (backMap f q).bind (Sum.elim Tree.ret k)) =
      Sum.elim Tree.ret (fun x => (f x).bind k) := by
    funext q
    cases q <;> simp [backMap, Tree.bind_assoc, Tree.ret_bind]
  rw [Tree.bind_assoc, Tree.bind_assoc, e] at h
  exact h

theorem map_fix (x : X) :
    M.Agree ((c x).bind (Sum.elim Tree.ret fun a => (f a).bind (Tree.dagger d)))
      ((f x).bind (Tree.dagger d)) {h | (x, h) ∈ I} := by
  simpa only [← Tree.dagger_fix] using map_resume E N m m.sd.dagger x

omit N in
theorem target_triple (x : X) : M.Triple ((f x).bind (Tree.dagger d)) {h | (x, h) ∈ I} Q :=
  Triple.bind E (m.sf.apply x) m.sj m.sq (m.tf x)
    (Triple.dagger E m.sd m.sq (supports_sumPost m.sq m.sj) m.td)

omit N in
theorem unroll_triple (n : ℕ) (x : X) : M.Triple (unroll c n x) {h | (x, h) ∈ I} Q := by
  induction n generalizing x with
  | zero =>
    exact fun _ _ _ _ _ => ⟨M.not_faults_bot, fun _ _ _ h => (M.not_exits_bot h).elim⟩
  | succ _ ih =>
    refine Triple.bind E (m.sc.apply x) (supports_sumPost m.sq m.si) m.sq (m.tc x) ?_
    rintro (z | a)
    · exact Triple.ret m.sq (fun _ h => h)
    · exact ih a

theorem map_unroll (n : ℕ) (x : X) :
    M.Agree (unroll c n x) ((f x).bind (unroll d n)) {h | (x, h) ∈ I} := by
  induction n generalizing x with
  | zero =>
    intro h hh g w j
    have sf := m.sf.apply x
    have sk := unroll_sup m.sd 0
    have tf := (m.tf x h hh g w j).1
    by_cases hd : M.Diverges (f x) w
    · have t := Triple.bind E sf m.sj m.sq (m.tf x) (d := unroll d 0)
        (fun _ _ _ _ _ _ => ⟨M.not_faults_bot, fun _ _ _ e => (M.not_exits_bot e).elim⟩)
      refine out_eq_iff.mpr ⟨iff_of_false M.not_faults_bot (t h hh g w j).1, fun _ => ⟨?_,
        iff_of_true M.diverges_bot (hd.bind_left E sk)⟩⟩
      intro o
      refine iff_of_false ?_ ?_
      · rintro ⟨_, _, _, ex, _⟩
        exact M.not_exits_bot ex
      · intro ex
        obtain ⟨_, _, _, _, _, _, ⟨_, _, _, e, _⟩, _⟩ := (split_exit E N sf sk).mp ex
        exact M.not_exits_bot e
    · obtain ⟨y, v, hex, hu⟩ := m.unique x h hh g w j hd
      rw [out_bind_uniq E N sf sk tf hd hex hu]
      simp only [unroll, Machine.out_bot]
  | succ n ih =>
    refine Agree.trans ?_ (map_resume E N m (unroll_sup m.sd n) x)
    refine Agree.bind E N (m.sc.apply x) (m.sc.apply x) (resume_sup (unroll_sup m.sc n))
      (resume_sup (bind_sup m.sf (unroll_sup m.sd n))) (supports_sumPost m.sq m.si)
      (m.tc x) (Agree.refl _ _) ?_
    rintro (z | a)
    · exact Agree.refl _ _
    · exact ih a

theorem map_exits (x : X) {h g w : W} (hh : (x, h) ∈ I) (j : Join h g w) (o : Res 𝔸 (Z × W)) :
    M.ExitsTo (Tree.dagger c x) w o ↔ M.ExitsTo ((f x).bind (Tree.dagger d)) w o := by
  have eq (n : ℕ) := (out_eq_iff.mp (map_unroll E N m n x h hh g w j)).2
    (unroll_triple E m n x h hh g w j).1
  rw [exits_unroll E N m.sc, split_exit E N (m.sf.apply x) m.sd.dagger]
  constructor
  · rintro ⟨n, e⟩
    obtain ⟨B, y, v, r, ex, dis, h, ho⟩ :=
      (split_exit E N (m.sf.apply x) (unroll_sup m.sd n)).mp (((eq n).1 _).mp e)
    exact ⟨B, y, v, r, ex, dis, (exits_unroll E N m.sd _ _ _).mpr ⟨n, h⟩, ho⟩
  · rintro ⟨B, y, v, r, ex, dis, h, ho⟩
    obtain ⟨n, e⟩ := (exits_unroll E N m.sd _ _ _).mp h
    exact ⟨n, ((eq n).1 _).mpr ((split_exit E N (m.sf.apply x) (unroll_sup m.sd n)).mpr
      ⟨B, y, v, r, ex, dis, e, ho⟩)⟩

end Silmaril.SSA.SpawnLaws.Proofs
