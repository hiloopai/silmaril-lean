module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms

/-! Reconstruct an observer action at the merged table using auxiliary and displayed actions.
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

variable {T₀ T₀' T T' T₂ Tm : Tbl 𝔸 W Fml} {a : 𝔸} {Q Q' : Fml}
  {p g g' f Y Y' z : Part 𝔸 W Fml} {P : Finset 𝔸} {l : Pool.Lbl 𝔸 W Fml}

private theorem hdl_eq (sub : Sub g z) (A : T.Agree z)
    {r : Part 𝔸 W Fml} {e : ThrE (Part 𝔸 W Fml)}
    (hj : Join r (hdl W a Q) g) (he : T.th.val a = some (Q', e)) : Q = Q' := by
  have h := hdl_sub ((Sub.of_join_right hj).trans sub)
  rw [A.hdls, he] at h
  exact congrArg Excl.val (Option.some.inj h.symm)

private theorem cell_eq (sub : Sub g z) (A : T.Agree z)
    {r : Part 𝔸 W Fml} {cl : LCell Fml} {e : LockE (Part 𝔸 W Fml)}
    (hj : Join r (cell W a cl) g) (he : T.lk.val a = some (Q, e)) : cl.fml = Q := by
  have h := A.cells a
  rw [he] at h
  exact (cell_sub_full ((Sub.of_join_right hj).trans sub) h).1

private theorem retable (aux : TAct sem T₀ g l T₀' g') (real : TAct sem T Y l T' Y')
    (plain : l.plain) (sub : Sub g z) (A : T.Agree z) : TAct sem T g l T' g' := by
  cases aux with
  | fork | stop => exact plain.elim
  | join a Q p hj _ hj' =>
    cases real with
    | join _ Q' _ _ he _ =>
      obtain rfl := hdl_eq sub A hj he
      exact .join a Q p hj he hj'
  | detach a Q _ hj empty _ _ =>
    cases real with
    | detach _ Q' e _ _ he he' =>
      obtain rfl := hdl_eq sub A hj he
      exact .detach a Q e hj empty he he'
  | newlock a R r pr _ hp hj hj' =>
    cases real with
    | newlock _ _ _ _ he _ _ _ => exact .newlock a R r pr he hp hj hj'
  | acquire a cl p held hj _ hj' hp =>
    cases real with
    | acquire _ _ _ _ _ he _ _ =>
      have eq := cell_eq sub A hj he
      rw [← eq] at he ⊢
      exact .acquire a cl p held hj he hj' hp
  | release a cl p held hj _ hQ hp hj' =>
    cases real with
    | release _ _ _ _ _ he _ _ _ =>
      have eq := cell_eq sub A hj he
      rw [← eq] at he ⊢
      exact .release a cl p held hj he hQ hp hj'
  | destroy a R p hj _ hp =>
    cases real with
    | destroy _ R' _ _ he _ =>
      have eq : R = R' := cell_eq sub A hj he
      subst R'
      exact .destroy a R p hj he hp

private theorem shown_run (hr : Join g (runTok W a Q) (stripTok P Y)) :
    a ∉ P ∧ Y.2.2.2.val a = some ⟨Q⟩ := by
  have h := runTok_sub (Sub.of_join_right hr)
  by_cases hp : a ∈ P
  · simp [stripTok, FMap.without, hp] at h
  · exact ⟨hp, by rwa [stripTok_run_of hp] at h⟩

private theorem run_eq (hr : Join g (runTok W a Q) Y)
    (he : Y.2.2.2.val a = some ⟨Q'⟩) : Q = Q' :=
  congrArg Excl.val (Option.some.inj ((runTok_sub (Sub.of_join_right hr)).symm.trans he))

private theorem stop_entered (aux : EAct sem T₀ Y (.stop a p) T₀' Y')
    (hr : Join g (runTok W a Q) (stripTok P Y)) (hp : Join p (stripTok P Y') g)
    (he : T.th.val a = some (Q, .running)) (hQ : p ∈ sem Q) :
    EAct sem T Y (.stop a p) (T.thIns a (Q, .stopped p)) Y' := by
  obtain ⟨pub, token⟩ := shown_run hr
  cases aux with
  | node no _ => exact no.elim
  | stop _ R _ take _ act =>
    obtain rfl := (run_eq take token).symm
    cases act with
    | stop _ _ _ _ _ hj => exact .stop a Q p take he (.stop a Q p he hQ hj)
  | gone _ R _ take _ _ =>
    obtain rfl := (run_eq take token).symm
    have e : p = emp := part_emp_of_stop (H := ∅) take pub
      (by rw [SC.Pool.markHeld_empty]; exact join_comm hp)
      (by rw [SC.Pool.markHeld_empty]; exact hr)
    subst p
    exact .stop a Q _ take he (.stop a Q _ he hQ (join_comm (join_emp _)))

theorem gone_iff (take : Join g (runTok W a Q) Y) (put : Join p Y' g)
    (he : T.th.val a = none) (hQ : p ∈ sem Q) :
    EAct sem T Y (.stop a p) T Y' ↔ p = emp := by
  constructor
  · intro real
    cases real with
    | node no _ => exact no.elim
    | stop _ _ _ _ entry _ => rw [he] at entry; cases entry
    | gone _ R _ k _ _ =>
      have eq := run_eq k (runTok_sub (Sub.of_join_right take))
      subst R
      have e := join_cancel take k
      rw [e] at put
      exact join_cancel put (join_comm (join_emp _))
  · intro e
    rw [e] at put
    have eq := join_func put (join_comm (join_emp _))
    exact .gone a Q p (eq ▸ take) he hQ

private theorem stop_gone (aux : EAct sem T₀ Y (.stop a p) T₀' Y')
    (hr : Join (stripTok P Y') (runTok W a Q) (stripTok P Y))
    (he : T.th.val a = none) (hQ : p ∈ sem Q) (reflect : stripTok P p = emp → p = emp) :
    EAct sem T Y (.stop a p) T Y' := by
  obtain ⟨pub, token⟩ := shown_run hr
  cases aux with
  | node no _ => exact no.elim
  | gone _ R _ take _ hp => exact .gone a R p take he hp
  | stop _ R _ take _ act =>
    obtain rfl := (run_eq take token).symm
    cases act with
    | stop _ _ _ _ _ hj =>
      refine (gone_iff take hj he hQ).mpr (reflect ?_)
      have h₁ := stripTok_join (P := P) take
      rw [stripTok_runTok pub] at h₁
      have h₂ := stripTok_join (P := P) hj
      rw [join_cancel h₁ hr] at h₂
      exact join_cancel h₂ (join_comm (join_emp _))

theorem retable_node (aux : EAct sem T₀ g l T₀' g') (hj : Join g f Y) (hj' : Join g' f Y')
    (shown : EAct sem T (stripTok P Y) l T' (stripTok P Y')) (mix : TblMg P T₂ T Tm)
    (made : ∀ n ∈ l.made, n ∉ P) (apart : Disjoint P (T.lk.dom ∪ T.th.dom))
    (sub : Sub Y z) (agree : Tm.Agree z)
    (safe : ∀ a Q, a ∉ P → Orphan T z a Q → ReflectsEmpty sem P Q) :
    ∃ U, EAct sem Tm g l U g' ∧ TblMg P T₂ T' U := by
  cases shown with
  | node pl ha =>
    obtain ⟨U, act, hm⟩ := TAct.mg ha mix made apart
    exact ⟨U, .node pl (retable (aux.tact_of_plain pl) act pl ((Sub.of_join_left hj).trans sub) agree), hm⟩
  | fork b Q ha _ =>
    obtain ⟨U, act, hm⟩ := TAct.mg ha mix made apart
    cases act with
    | fork _ _ he _ =>
      cases aux with
      | node no _ => exact no.elim
      | fork _ _ act hk =>
        cases act with
        | fork _ _ _ hh => exact ⟨_, .fork b Q (.fork b Q he hh) hk, hm⟩
  | stop b Q p take he act =>
    cases act with
    | stop _ R _ he' hp put =>
      have e : Q = R := (Prod.mk.inj (Option.some.inj (he.symm.trans he'))).1
      subst R
      have pub := (shown_run take).1
      have localStop := stop_entered (aux.frame hj hj') take put ((TblMg.th_of mix pub).trans he) hp
      exact ⟨_, aux.restrict localStop hj hj', TblMg.thIns mix pub _⟩
  | gone b Q p take he hp =>
    obtain ⟨pub, run⟩ := shown_run take
    have ok := safe b Q pub ⟨he, run_mono sub run⟩ p hp
    have localStop := stop_gone (aux.frame hj hj') take ((TblMg.th_of mix pub).trans he) hp ok
    exact ⟨_, aux.restrict localStop hj hj', mix⟩

end SSA.GuardedLiberalJoin.Proofs
