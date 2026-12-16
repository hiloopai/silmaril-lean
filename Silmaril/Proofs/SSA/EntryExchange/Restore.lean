module

public import Silmaril.Proofs.SSA.EntryExchange.Write
public import Silmaril.SSA.BasePreservation.ProducerTest.Thms

/-! Normalize a round trip only at the bare stoup and only on one exact cell. -/

@[expose] public noncomputable section

namespace SSA.EntryExchange.Proofs
open Ref SSA.Std Nom SepAlg BasePreservation BaseStructure.Standard
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B C : sig.Ty}
local notation "I" => model N
local notation "E" => HeapTypicality.effects N
local notation "D" => Der (specs N) (HeapTypicality.effects N)

def round (e : Exchange N Γ A B) : RTm I Γ (.arr A) (.lab (.arr A)) :=
  .slet (.slet .stoup (run e.inverse)) (run e)

private theorem round_wk (e : Exchange N Γ A B) : (round e).wk (A := C) = round (e.lift C) := by
  change RTm.slet (.slet .stoup (run e.inverse).wk) (run e).wk = _
  rw [run_wk, run_wk]; rfl

variable (e : Exchange N Γ A B) {P : Assn (model N) (A :: Γ)}

theorem send (h : e.Enabled P) :
    D (.lab .tot (.arr B (e.image P) .detNb) (run e) (.arr A P .detNb)) := by
  apply typed
  intro γ x w hp
  obtain ⟨y, u, hm⟩ := h γ x w hp
  exact ⟨y, u, hm, x, w, hp, hm⟩

theorem receive (P : Assn I (A :: Γ)) :
    D (.lab .tot (.arr A P .detNb) (run e.inverse) (.arr B (e.image P) .detNb)) :=
  typed _ fun _ _ _ ⟨x, w, hp, hm⟩ => ⟨x, w, reverse e hm, hp⟩

theorem forget {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)} {t : RTm I Γ (.arr B) (.lab (.arr A))}
    (d : D (.lab .tot (.arr B Q .detNb) t (.arr A P .detNb))) :
    D (.lab .part (.arr B Q .none) t (.arr A P .none)) :=
  .subLab (.narrowLab (.thenLab (.forgetLab d) .none) (.arr (fun _ _ h => h) ⟨And.right, And.right, And.right⟩))
    (.arr (fun _ _ h => h) (Fx.le_none _))

private theorem trip (h : e.Enabled P) :
    D (.lab .tot (.arr A P .detNb) (round e) (.arr A P .detNb)) :=
  .sletLab (.sletLab .stoup (receive e P)) (send e h)

/-- The result is exactly the input variable and the same owned heap. -/
private theorem bare (R : Assn I Γ) (x : Var Γ A) (hr : HeapTypicality.Exact R)
    (h : e.Enabled (R.wk.and (Assn.eqTop (.var x)))) :
    D (.eqReg (.arr A .top .one) (.app (round e) (.var x)) (.app .stoup (.var x)) R) := by
  let U := R.wk.and (Assn.eqTop (.var x))
  let Q := shift U Loc
  have un : NoChoice Q :=
    ⟨fun δ _ _ _ _ a b => hr δ.1 a.1 b.1, fun _ _ _ _ _ _ _ _ _ _ a b => a.2.trans b.2.symm⟩
  have sub : SubD (.arr A (freshExit Q) .one) (.arr A U .detNb) := by
    refine .arr ?_ ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
    rintro ⟨γ, a⟩ w hw
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    exact (freshExit_iff γ a w).2 ⟨y, hy, hw⟩
  have normalize {t : RTm I Γ (.arr A) (.lab (.arr A))}
      (dt : D (.lab .tot (.arr A U .detNb) t (.arr A U .detNb))) :
      D (.eqReg (.arr A .top .one) (.app t (.var x)) (RTm.specTm R Q) R) := by
    apply ProducerTest.normalize (ε := Fx.detNb) hr un trivial
    exact .conseq (.app (.narrowLab dt sub) (.var x) (Fx.le_refl _)) (fun _ _ a => ⟨a, rfl⟩)
  exact (normalize (trip e h)).transReg (normalize .stoup).symmReg

/-- Name the old word as a logical variable. -/
def anchor : Assn I (Word :: A :: Γ) where
  sat δ := {w | w = Heap.single (e.address δ.1.1) δ.2 ∧ ∃ y, e.graph δ.1.1 (δ.1.2, δ.2) y}
  smul_mem := by
    rintro π ⟨⟨γ, x⟩, a⟩ _ ⟨rfl, y, g⟩
    refine ⟨?_, π • y, e.equivariant π _ _ _ g⟩
    change π • Heap.single (e.address γ) a = Heap.single (e.address (π • γ)) (π • a)
    rw [Heap.smul_single, Exchange.address, Exchange.address, Model.val_smul]; rfl

theorem lift_moves {γ : (model N).env Γ} {z : (model N).ty C} {x w y u} :
    (e.lift C).Moves (γ, z) x w y u ↔ e.Moves γ x w y u := by
  simp only [Exchange.Moves, Exchange.address, Exchange.lift, Std.val_var_s]

private theorem anchored :
    let v : Var (Word :: A :: Γ) A := .s .z
    D (.eqReg (.arr A .top .one) (.app (round e).wk.wk (.var v)) (.app .stoup (.var v)) (anchor e)) := by
  intro v
  rw [round_wk, round_wk]
  refine bare _ _ v (fun _ _ a _ b => a.1.trans b.1.symm) ?_
  rintro ⟨⟨γ, x⟩, a⟩ x' w ⟨⟨rfl, ⟨y, b⟩, g⟩, hx⟩
  change x' = (model N).val (.var v) ((γ, x), a) at hx
  dsimp only [v] at hx
  rw [Std.val_var_s, Std.val_var_z] at hx
  change x' = x at hx
  subst x'
  refine ⟨y, Heap.single (e.address γ) b, ?_⟩
  rw [lift_moves, lift_moves]
  exact ⟨a, b, emp, g, join_emp _, join_emp _⟩

theorem restore (h : e.Enabled P) :
    D (.eqLab (.arr A P .none) (round e) .stoup (.arr A P .none)) := by
  let L := LTyR.arr A P .none
  have t := forget (trip e h)
  have g : (e.lift A).Enabled (shift P A) := by
    rintro ⟨γ, z⟩ x w hw
    obtain ⟨y, u, hj⟩ := h γ x w hw
    exact ⟨y, u, (lift_moves e).2 hj⟩
  have tw : D (.lab .part (L.wk (A := A)) (round e).wk L.wk) := by
    rw [round_wk]
    exact forget (trip _ g)
  have jump {s : RTm I (A :: Γ) (.arr A) (.lab (.arr A))}
      (d : D (.lab .part L.wk s L.wk)) : D (.reg .part L.wk (.app s (.var .z)) P Fx.none) := by
    refine .conseq (.app d (.var .z) (Fx.le_refl _)) ?_
    intro δ w hp
    change w ∈ P.sat (δ.1, (model N).val (.var .z) δ)
    rwa [Std.val_var_z]
  apply BaseRuleRepair.arrow_ext t .stoup (jump tw) (jump .stoup)
  apply ChangeExits.region (jump tw) (jump .stoup) (K := .arr A .top .one)
  have frame := (anchored e).frameEq .top
  have a : D (.eqReg (.arr A .top .one) (.app (round e).wk (.var .z)) (.app .stoup (.var .z))
      ((anchor e).star .top).ex) :=
    .exEq (.narrowEq frame (.arr (fun _ _ _ => trivial) (Fx.le_refl _)))
  refine a.conseqEq ?_
  rintro ⟨γ, x⟩ w hp
  obtain ⟨y, _, v, b, f, gr, j, _⟩ := h γ x w hp
  exact ⟨v, _, f, ⟨rfl, (y, b), gr⟩, trivial, j⟩

end SSA.EntryExchange.Proofs
