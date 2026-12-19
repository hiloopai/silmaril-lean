module

public import Silmaril.SSA.WitnessPackets.Fresh.Defs
public import Silmaril.Proofs.SSA.WitnessPackets.Reader

/-! A reversible, freshly addressed cell. Independent extension of
Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public noncomputable section
namespace SSA.WitnessPackets.Fresh.Proofs
open Ref SSA.Std Nom SepAlg HeapTypicality SSA.WitnessPackets.Proofs

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} (c : Code N A)

abbrev Loc : sig.Ty := .base .loc
local notation "D" => Der (specs N) (effects N)

def store : Assn (model N) (A :: Loc :: Γ) where
  sat δ := {w | w = Heap.single δ.1.2 (c.word δ.2)}
  smul_mem π δ w h := by
    change w = _ at h
    change π • w = Heap.single (π δ.1.2) (c.word (π • δ.2))
    rw [h, c.perm, Heap.smul_single]

theorem determinate (δ : (model N).env (Loc :: Γ)) : ((store c).fam δ).Determinate := by
  rintro _ _ _ _ _ x y j k rfl rfl
  have h := Heap.join_val (join_comm j) (single_val_self δ.2 (c.word x))
  have g := Heap.join_val (join_comm k) (single_val_self δ.2 (c.word y))
  have e := c.inj (Option.some.inj (h.symm.trans g))
  subst y
  exact ⟨rfl, join_cancel j k⟩

abbrev slot : Assn (model N) (.unit :: Loc :: A :: Γ) := (swap (store c)).wk

theorem room : (slot (Γ := Γ) c).AvailNu := by
  rintro ⟨γ, x⟩ w k _ hw
  let p := Heap.single k (c.word x)
  refine ⟨(), p, rfl, Heap.union w p, ?_, rfl⟩
  rw [show p.dom = {k} from Heap.single_dom .., Finset.disjoint_singleton_right]
  exact fun h => hw (Heap.dom_subset_supp w h)

def send : RTm (model N) Γ (.arr Loc) (.lab (.arr A)) :=
  .lam (.new (.inhale .unit (slot c) (.app .stoup (.var (.s .z)))))

-- Instantiate the reader at the next-to-newest variable.
private theorem unpack (Q : Assn (model N) (A :: Loc :: Γ)) :
    (reader (insert (insert Q Loc) .unit)).subst₁ (.var (.s .z)) =
      reader (shift Q .unit) := by
  have e : (insert (insert Q Loc) .unit).substS
      ((Subst.id (.unit :: Loc :: Γ)).cons (.var (.s .z))).lift = shift Q .unit := by
    apply Assn.ext
    rintro ⟨⟨⟨γ, k⟩, u⟩, x⟩
    change (insert (insert Q Loc) .unit).sat
      ((model N).substEnv ((Subst.id (.unit :: Loc :: Γ)).cons (.var (.s .z))).lift (((γ, k), u), x)) = _
    rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id, Model.val_var]
    rfl
  simp [reader, release, RTm.subst₁, RTm.subst, Assn.substS_wk, e, Tm.subst, Subst.lift, Tm.ren, Ren.wk]

private theorem decode (P : Assn (model N) (A :: Γ)) :
    let U := LTyR.arr A P .none
    let r := RTm.app (receive (store c)).wk.wk.wk (.var (.s .z))
    let s := release (slot c) (.s (.s .z))
    let F := (slot c).star (P.wk.and Assn.fresh).wk
    D (.reg .part U.wk.wk.wk r F Fx.none) ∧ D (.reg .part U.wk.wk.wk s F Fx.none) ∧
      D (.eqReg U.wk.wk.wk r s F) := by
  let U := LTyR.arr A P .none
  let F := (slot c).star (P.wk.and Assn.fresh).wk
  let T := shift (shift (shift P A) Loc) .unit
  let Q := insert (store (Γ := Γ) c) A
  let R := WitnessPackets.Proofs.insert (insert Q Loc) .unit
  let v : Var (.unit :: Loc :: A :: Γ) A := .s (.s .z)
  have typ := receive_type (Q := R) (fun δ => determinate c (δ.1.1.1.1, δ.2)) T
  have call : D (.reg .part U.wk.wk.wk (.app (receive R) (.var (.s .z))) F Fx.none) := by
    refine (typ.app (.var (.s .z)) (Fx.le_refl _)).conseq ?_
    rintro ⟨⟨⟨γ, x⟩, k⟩, u⟩ w ⟨p, q, h, ⟨g, _⟩, j⟩
    change w ∈ (entry R T).sat ((((γ, x), k), u),
      (model N).val (Γ := .unit :: Loc :: A :: Γ) (.var (.s .z)) (((γ, x), k), u))
    rw [Model.val_var]
    exact ⟨x, p, q, h, g, j⟩
  have slot_eq : (shift Q .unit).subst (.var v) = slot c := by
    apply Assn.ext
    intro δ
    change (shift Q .unit).sat (δ, (model N).val (.var v) δ) = _
    rw [Model.val_var]
    rfl
  have sub : F.Entails ((slot c).star (T.subst (.var v))) := by
    rintro δ w ⟨p, q, h, ⟨g, _⟩, j⟩
    refine ⟨p, q, h, ?_, j⟩
    change q ∈ T.sat (δ, (model N).val (.var v) δ)
    rw [Model.val_var]
    exact g
  obtain ⟨a, b, e⟩ := read_at (Q := shift Q .unit) (fun δ => determinate c (δ.1.1.1, δ.1.2)) T v
  rw [slot_eq] at a b e
  have beta := Der.arrBeta call ((unpack Q).symm ▸ a.conseq sub)
  rw [unpack Q] at beta
  rw [receive_wk, receive_wk, receive_wk]
  exact ⟨call, b.conseq sub, beta.transReg (e.conseqEq sub)⟩

theorem place {l : sig.LTy} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
    {R : Assn (model N) (.unit :: Loc :: Γ)} {r : RTm (model N) (.unit :: Loc :: Γ) l .reg}
    (d : D (.reg .part L.wk.wk r (R.star (P.wk.and Assn.fresh).wk) Fx.none)) :
    D (.reg .part L (.new (.inhale .unit R r)) P Fx.none) := by
  have h : D (.reg .part L.wk (.inhale .unit R r) (P.wk.and Assn.fresh) Fx.none) :=
    .subEffectReg (.inhale (𝓔 := effects N) (ε := Fx.none) d) (Fx.le_none _)
  exact .subEffectReg (.new (𝓔 := effects N) (ε := Fx.none) h) (Fx.le_none _)

-- The client programs never enter the address or payload binders.
theorem cancel (P : Assn (model N) (A :: Γ)) (K : LTyR (model N) Γ (.arr Loc))
    (r : D (.lab .part (.arr A P .none) (receive (store c)) K))
    (s : D (.lab .part K (send c) (.arr A P .none))) :
    D (.eqLab (.arr A P .none) (.slet (.slet .stoup (receive (store c))) (send c)) .stoup
      (.arr A P .none)) := by
  let U := LTyR.arr A P .none
  have st : D (.lab .part U .stoup U) := .stoup
  have un := Der.stoupBetaLab (.sletLab st r) r
  obtain ⟨a, b, e⟩ := decode c P
  have both : D (.lab .part U ((send c).ssubst (receive (store c))) U) :=
    Der.lam (𝓔 := effects N) (L := U) (place (L := U.wk) a)
  have beta := Der.stoupBetaLab (.sletLab r s) both
  let jump : RTm (model N) (A :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have j : D (.reg .part U.wk jump P Fx.none) := by
    have h := var_call (shift P A) .z
    rwa [shift_var] at h
  have det : ∀ δ, (((slot (Γ := Γ) c).wk (A := .unit)).fam δ).Determinate :=
    fun δ => precise (determinate c) ((δ.1.1.1, δ.1.2), δ.1.1.2)
  have undo := Der.newInhaleExhale jump (room c) det (place (L := U.wk) b) j
  have eq := Der.congNew (L := U.wk) (Der.congInhale (L := U.wk.wk) e)
  have round := (Der.congLam (L := U) (φ := Fx.none) (eq.transReg undo)).transLab
    (BaseRuleRepair.eta st j).2
  exact (Der.congSletLab un s.reflLab).transLab (beta.transLab round)

end SSA.WitnessPackets.Fresh.Proofs
