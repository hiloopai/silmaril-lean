module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackEnvE.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
private def FMap.glue {β : Type*} (m m' : FMap 𝔸 β) (P : Finset 𝔸) : FMap 𝔸 β :=
  ⟨(m.dom.filter (· ∈ P)) ∪ (m'.dom.filter (· ∉ P)), fun a => if a ∈ P then m.val a else m'.val a,
    fun a => by by_cases h : a ∈ P <;> simp [h, m.hdom, m'.hdom]⟩

private theorem FMap.join_unstrip {β : Type*} [NomCell 𝔸 β] {a o c' : FMap 𝔸 β} {P : Finset 𝔸}
    (h : Join (a.without P) o c') (ho : Disjoint o.dom P) : Join a o (FMap.glue a c' P) :=
  FMap.join_iff.2 fun b => by
    by_cases hb : b ∈ P
    · have : o.val b = none := FMap.val_eq_none fun hm => Finset.disjoint_left.1 ho hm hb
      simp only [FMap.glue, hb, ite_true, this]
      exact OJoin.none_right _
    · have := FMap.join_iff.1 h b
      simp only [FMap.without, hb, ite_false] at this
      simp only [FMap.glue, hb, ite_false]
      exact this

private theorem join_unstrip {a o c' : Part 𝔸 W Fml} {P : Finset 𝔸} (h : Join (stripTok P a) o c')
    (ho : Disjoint (tkn o) P) : ∃ c, Join a o c ∧ stripTok P c = c' := by
  obtain ⟨h0, h1, h2, h3⟩ := part_join_iff.1 h
  simp only [tkn, Finset.disjoint_union_left] at ho
  have j1 := FMap.join_unstrip h1 ho.1.1
  have j2 := FMap.join_unstrip h2 ho.1.2
  have j3 := FMap.join_unstrip h3 ho.2
  have hc : Join a o (c'.1, FMap.glue a.2.1 c'.2.1 P, FMap.glue a.2.2.1 c'.2.2.1 P,
      FMap.glue a.2.2.2 c'.2.2.2 P) := part_join_iff.2 ⟨h0, j1, j2, j3⟩
  refine ⟨_, hc, ?_⟩
  have e := stripTok_join (P := P) hc
  rw [stripTok_of_disjoint (q := o) (by simp only [tkn, Finset.disjoint_union_left]; exact ho)] at e
  exact join_func e h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem Cfg.setRest_core (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) :
    (((σ.setRest r).slots.erase .env).erase .rest) = ((σ.slots.erase .env).erase .rest) ∧
      ∀ i ∈ ((σ.slots.erase .env).erase .rest), (σ.setRest r).part emp i = σ.part emp i := by
  refine ⟨by rw [Cfg.slots_setRest], fun i hi => ?_⟩
  have h1 := Finset.ne_of_mem_erase hi
  rw [Cfg.part_setRest, Function.update_of_ne h1]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem FitsAt.shift_in {σ : Cfg 𝔸 S W Fml X} {g F gF z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ gF z) (hj : Join g F gF) :
    ∃ r₂, Join σ.rest F r₂ ∧ FitsAt sem (σ.setRest r₂) g z := by
  obtain ⟨R₁, t, h1, h2, h3⟩ := Cfg.bj_decomp hF.prod
  obtain ⟨r₂, u, hr, hu, hz⟩ := join_4 (join_comm hj) h2 h3
  obtain ⟨v, hv, hv'⟩ := join_assoc hu (join_comm hz)
  obtain ⟨core, hcore⟩ := Cfg.setRest_core σ r₂
  refine ⟨r₂, join_comm hr, ⟨Cfg.bj_comp (σ := σ.setRest r₂) (by
    rw [core]; exact h1.congr fun i hi => (hcore i hi).symm) (join_comm hv) hv',
    hF.agree, hF.good, hF.out⟩⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem Cfg.bj_cont {σ : Cfg 𝔸 S W Fml X} {g g' r r' Xp : Part 𝔸 W Fml} {s : 𝔸} {xv : X}
    (h : BigJoin (σ.part g) σ.slots Xp) (hout : σ.out.val s = some (xv, r))
    (hr : Join r (σ.tokPart s) r') (hj : Join g r' g') :
    BigJoin (((σ.dropOut s).dropTok s).part g') ((σ.dropOut s).dropTok s).slots Xp := by
  classical
  have hos : Slot.out s ∈ σ.slots := Cfg.out_mem_slots.2 (FMap.mem_dom_of_eq_some hout)
  obtain ⟨X1, h1, hj1⟩ := h.take hos
  have hpo : σ.part g (.out s) = r := by simp [Cfg.part, hout]
  rw [hpo] at hj1
  -- the run token
  obtain ⟨X2, h2, hj2⟩ : ∃ X2, BigJoin (σ.part g) ((σ.slots.erase (.out s)).erase (.tok s)) X2 ∧
      Join (σ.tokPart s) X2 X1 := by
    by_cases ht : Slot.tok s ∈ σ.slots.erase (.out s)
    · obtain ⟨X2, h2, hj2⟩ := h1.take ht
      exact ⟨X2, h2, hj2⟩
    · have hn : s ∉ σ.tok.dom := fun hm =>
        ht (Finset.mem_erase.2 ⟨by simp, Cfg.tok_mem_slots.2 hm⟩)
      have e : σ.tokPart s = emp := by
        simp [Cfg.tokPart, FMap.not_mem_dom_iff.1 hn, optTok]
      rw [Finset.erase_eq_of_notMem ht, e]
      exact ⟨X1, h1, join_comm (join_emp X1)⟩
  have hes : Slot.env ∈ (σ.slots.erase (.out s)).erase (.tok s) :=
    Finset.mem_erase.2 ⟨by simp, Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩⟩
  obtain ⟨X3, h3, hj3⟩ := h2.take hes
  have hpe : σ.part g .env = g := rfl
  rw [hpe] at hj3
  -- reassociate: `Xp = g' · X3`
  -- `Xp = r · (t · (g · X3))`
  obtain ⟨u, hu, hu'⟩ := join_assoc' hj1 hj2
  obtain rfl : u = r' := join_func hu hr
  obtain ⟨v, hv, hv'⟩ := join_assoc' hu' hj3
  have ev : v = g' := join_func hv (join_comm hj)
  rw [ev] at hv'
  have e1 : ((σ.dropOut s).dropTok s).slots.erase .env =
      ((σ.slots.erase (.out s)).erase (.tok s)).erase .env := by
    rw [Cfg.slots_dropTok, Cfg.slots_dropOut]
  refine BigJoin.of_take (i := Slot.env) ?_ ?_ (?_ : Join g' X3 Xp)
  · rw [Cfg.slots_dropTok, Cfg.slots_dropOut]; exact hes
  · rw [e1]
    refine h3.congr fun i hi => ?_
    have hne := Finset.ne_of_mem_erase hi
    have hnt := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hno := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    rw [Cfg.part_dropTok, Function.update_of_ne hnt, Cfg.part_dropOut, Function.update_of_ne hno,
      Cfg.part_env σ g g', Function.update_of_ne hne]
  · exact hv'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem FitsAt.shift_out {σ : Cfg 𝔸 S W Fml X} {g F r₂ z : Part 𝔸 W Fml}
    (hF : FitsAt sem (σ.setRest r₂) g z) (hj : Join σ.rest F r₂) :
    ∃ gF, Join g F gF ∧ FitsAt sem σ gF z := by
  obtain ⟨R₁, t, h1, h2, h3⟩ := Cfg.bj_decomp hF.prod
  obtain ⟨core, hcore⟩ := Cfg.setRest_core σ r₂
  rw [core] at h1
  have h1' := h1.congr fun i hi => hcore i hi
  have h2' : Join r₂ R₁ t := h2
  obtain ⟨ac, hac, hacF⟩ := join_xchg hj h2'
  obtain ⟨gF, hgF, hz⟩ := join_assoc' h3 (join_comm hacF)
  exact ⟨gF, hgF, Cfg.bj_comp h1' hac hz, hF.agree, hF.good, hF.out⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private noncomputable def Tbl.graft (l : SSA.Pool.Lbl 𝔸 W Fml) (T₂ T' : Tbl 𝔸 W Fml) : Tbl 𝔸 W Fml := by
  classical
  exact ⟨⟨(T₂.lk.dom.filter fun m => ¬ ((Lbl.TouchesLk l) ∧ m = (Lbl.ent l))) ∪
      (T'.lk.dom.filter fun m => (Lbl.TouchesLk l) ∧ m = (Lbl.ent l)),
      fun m => if (Lbl.TouchesLk l) ∧ m = (Lbl.ent l) then T'.lk.val m else T₂.lk.val m,
      fun m => by by_cases h : (Lbl.TouchesLk l) ∧ m = (Lbl.ent l) <;> (simp [h, T₂.lk.hdom, T'.lk.hdom]); tauto⟩,
    ⟨(T₂.th.dom.filter fun m => ¬ (¬ (Lbl.TouchesLk l) ∧ m = (Lbl.ent l))) ∪
      (T'.th.dom.filter fun m => ¬ (Lbl.TouchesLk l) ∧ m = (Lbl.ent l)),
      fun m => if ¬ (Lbl.TouchesLk l) ∧ m = (Lbl.ent l) then T'.th.val m else T₂.th.val m,
      fun m => by by_cases h : ¬ (Lbl.TouchesLk l) ∧ m = (Lbl.ent l) <;> (simp [h, T₂.th.hdom, T'.th.hdom]); tauto⟩⟩

omit [DecidableEq 𝔸] in
omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem Tbl.ext' {T T' : Tbl 𝔸 W Fml} (h1 : T.lk.val = T'.lk.val) (h2 : T.th.val = T'.th.val) :
    T = T' := by
  obtain ⟨a, b⟩ := T
  obtain ⟨c, d⟩ := T'
  simp only at h1 h2
  rw [FMap.ext_val h1, FMap.ext_val h2]

private theorem _root_.SSA.Pool.TAct.transfer {T T' T₂ : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : (Lbl.TouchesLk l) → T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : ¬ (Lbl.TouchesLk l) → T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l)) :
    TAct sem T₂ p l (Tbl.graft l T₂ T') p' := by
  cases h with
  | fork a Q h1 h2 =>
    have e : Tbl.graft (.fork a Q) T₂ (T.thIns a (Q, .running)) = T₂.thIns a (Q, .running) :=
      Tbl.ext' (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.thIns])
        (funext fun m => by
          by_cases hm : m = a <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.thIns, hm,
            FMap.val_insert])
    rw [e]; exact .fork a Q ((hth id).trans h1) h2
  | stop a Q pq h1 h2 h3 =>
    have e : Tbl.graft (.stop a pq) T₂ (T.thIns a (Q, .stopped pq)) = T₂.thIns a (Q, .stopped pq) :=
      Tbl.ext' (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.thIns])
        (funext fun m => by
          by_cases hm : m = a <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.thIns, hm,
            FMap.val_insert])
    rw [e]; exact .stop a Q pq ((hth id).trans h1) h2 h3
  | join a Q pq h1 h2 h3 =>
    have e : Tbl.graft (.join a pq) T₂ (T.thDel a) = T₂.thDel a :=
      Tbl.ext' (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.thDel])
        (funext fun m => by
          by_cases hm : m = a <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.thDel, hm,
            FMap.val_erase])
    rw [e]; exact .join a Q pq h1 ((hth id).trans h2) h3
  | detach a Q e₀ h1 h2 h3 h4 =>
    have e : Tbl.graft (.detach a) T₂ (T.thDel a) = T₂.thDel a :=
      Tbl.ext' (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.thDel])
        (funext fun m => by
          by_cases hm : m = a <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.thDel, hm,
            FMap.val_erase])
    rw [e]; exact .detach a Q e₀ h1 h2 ((hth id).trans h3) h4
  | newlock ℓ R pR h1 h2 h3 h4 h5 =>
    have e : Tbl.graft (.newlock ℓ R pR) T₂ (T.lkIns ℓ (R, .free pR)) = T₂.lkIns ℓ (R, .free pR) :=
      Tbl.ext' (funext fun m => by
          by_cases hm : m = ℓ <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.lkIns, hm,
            FMap.val_insert])
        (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.lkIns])
    rw [e]; exact .newlock ℓ R pR h1 ((hlk trivial).trans h2) h3 h4 h5
  | acquire ℓ cl r h1 h2 h3 h4 h5 =>
    have e : Tbl.graft (.acquire ℓ r) T₂ (T.lkIns ℓ (cl.fml, .held)) = T₂.lkIns ℓ (cl.fml, .held) :=
      Tbl.ext' (funext fun m => by
          by_cases hm : m = ℓ <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.lkIns, hm,
            FMap.val_insert])
        (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.lkIns])
    rw [e]; exact .acquire ℓ cl r h1 h2 ((hlk trivial).trans h3) h4 h5
  | release ℓ cl pR h1 h2 h3 h4 h5 h6 =>
    have e : Tbl.graft (.release ℓ pR) T₂ (T.lkIns ℓ (cl.fml, .free pR)) =
        T₂.lkIns ℓ (cl.fml, .free pR) :=
      Tbl.ext' (funext fun m => by
          by_cases hm : m = ℓ <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.lkIns, hm,
            FMap.val_insert])
        (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.lkIns])
    rw [e]; exact .release ℓ cl pR h1 h2 ((hlk trivial).trans h3) h4 h5 h6
  | destroy ℓ R r h1 h2 h3 =>
    have e : Tbl.graft (.destroy ℓ r) T₂ (T.lkDel ℓ) = T₂.lkDel ℓ :=
      Tbl.ext' (funext fun m => by
          by_cases hm : m = ℓ <;> simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, Tbl.lkDel, hm,
            FMap.val_erase])
        (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk, Tbl.lkDel])
    rw [e]; exact .destroy ℓ R r h1 ((hlk trivial).trans h2) h3

private theorem _root_.SSA.Pool.EAct.transfer {T T' T₂ : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (hlk : (Lbl.TouchesLk l) → T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : ¬ (Lbl.TouchesLk l) → T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l)) :
    EAct sem T₂ g l (Tbl.graft l T₂ T') g' := by
  cases h with
  | fork a Q h1 h2 => exact .fork a Q (h1.transfer hlk hth) h2
  | stop a Q pq h1 h2 h3 =>
    exact .stop a Q pq h1 ((hth id).trans h2) (h3.transfer hlk hth)
  | gone a Q pq h1 h2 h3 =>
    have e : Tbl.graft (.stop a pq) T₂ T = T₂ :=
      Tbl.ext' (funext fun m => by simp [Tbl.graft, Lbl.TouchesLk])
        (funext fun m => by
          by_cases hm : m = a
          · subst hm; simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, h2]; exact ((hth id).trans h2).symm
          · simp [Tbl.graft, Lbl.TouchesLk, Lbl.ent, hm])
    rw [e]; exact .gone a Q pq h1 ((hth id).trans h2) h3
  | node hp h1 => exact .node hp (h1.transfer hlk hth)

private theorem back_env_E_take (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool} {s : 𝔸} {xv : Y} {r r' : Part 𝔸 W Fml}
    (hl : l = .quiet)
    (hmv : E.move y.env.env B N (.cont s xv r (y.env.pool.tok.val s)) acc x₁.env.env)
    (hos : y.env.pool.out.val s = some (xv, r)) (hr : Join r (y.env.pool.tokPart s) r')
    (hj : Join (E.part y.env.env) r' (E.part x₁.env.env))
    (hpool : x₁.env.pool = (y.env.pool.dropOut s).dropTok s) (_hpr : x₁.env.prod = y.env.prod)
    (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (_hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N l acc σ₁ g₁ x₁ := by
  subst hl
  intro D' σ' x' hT hInv hσD hyD hfit hdw hdw₁ hmove hfits₁ hB hout hout₁ hpr hg2 hg12 hNs hheap hInv₁
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, -, hD', zT, hFT⟩ := hT
  obtain ⟨hkp, hkw, hkpr, hkb, hks, hkpk⟩ := hkeep
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
  have hbs₂ := hbs₁
  rw [hkb] at hbs₂
  obtain rfl : pre = pre₁ := (List.append_cancel_right (hbs₂.symm.trans hbs)).symm
  have eσ : σ₁ = σ := by cases hmove; rfl
  subst σ₁
  -- the pool of the source has no run token at `s`
  have hσs : σ.tok.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hInv.libTok hm (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hos))
  have htk : x'.pool.tok.val s = y.env.pool.tok.val s := by
    rw [hLib.tok s, hσs]
    cases y.env.pool.tok.val s <;> rfl
  have htp : x'.pool.tokPart s = y.env.pool.tokPart s := by
    simp only [Cfg.tokPart, htk]
  have hout' : x'.pool.out.val s = some (xv, r) := by rw [hLib.out]; exact hos
  have hbjT : BigJoin (((x'.pool.dropOut s).dropTok s).part (E.part x₁.env.env))
      ((x'.pool.dropOut s).dropTok s).slots x'.prod := by
    exact Cfg.bj_cont hLib.prod hout' (htp ▸ hr) hj
  set x'' : LibSt 𝔸 S W Fml Y E.Q :=
    ⟨(x'.pool.dropOut s).dropTok s, x'.prod, x₁.env.env, x'.free, x'.priv⟩ with hx''
  have hpart : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'' = (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' :=
    rfl
  -- the names
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hyD
  set U := (pre.map Prod.snd).toFinset with hU
  have hsU : ∀ m ∈ x₁.seen, m ∉ U := by
    intro m hm h
    simp only [hU, List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact hP₁.seen c hc hm
  have hz'U : supp zT.1 ⊆ D ∪ U := by
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hFT.prod
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro m hm
      have hc := supp_fst_subset_part hInv.seenProd (mem_supp_smul.1 hm)
      have hcD : (bdPerm pre)⁻¹ m ∈ D := hInv.seenD hyD hc
      have e1 : m = bdPerm pre ((bdPerm pre)⁻¹ m) := by simp
      rcases bdPerm_mem pre ((bdPerm pre)⁻¹ m) with h | h | h
      · rw [e1, h]
        exact Finset.mem_union_left _ hcD
      · rw [e1]
        refine Finset.mem_union_left _ (hDwait ?_)
        simp only [List.mem_toFinset, List.mem_map] at h
        obtain ⟨c, hc, hc'⟩ := h
        rw [← hc']
        exact hP.wait c hc
      · rw [e1]
        exact Finset.mem_union_right _ h
  have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ U := by
    intro m hm
    rw [hbs] at hm
    simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact Finset.mem_union_right _ hm
    · simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      exact Finset.mem_union_left _ (hDbound c hc).2
  have hBs : B ⊆ x₁.seen := by
    rw [hks]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hdisj : Disjoint B (D' ∪ supp zT.1) := by
    refine Finset.disjoint_left.2 fun m hmB hm' => ?_
    have hmD : m ∉ D := fun h => Finset.disjoint_left.1 hB hmB (Finset.mem_union_left _ h)
    have hmU : m ∈ D ∪ U := by
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 (hD' h) with h | h
        · exact Finset.mem_union_left _ h
        · exact hbsU h
      · exact hz'U h
    exact hsU m (hBs hmB) ((Finset.mem_union.1 hmU).resolve_left hmD)
  -- the move of the target
  have hmvT : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).move x' B N .quiet acc x'' := by
    refine Or.inr ⟨?_, rfl, rfl⟩
    have hmv' := hmv
    rw [← htk, ← hLib.env] at hmv'
    have hj' := hj
    rw [← htp] at hr
    rw [← hLib.env] at hj'
    exact BsEnv.take hmv' hout' hr hj' hbjT
  have hF2 : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'') zT := by
    rw [hpart]; exact hFT
  have hmvS : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') acc
      (D' ∪ N ∪ supp zT.1, σ', x'') :=
    EMove.mk hFT hmvT (Move.quiet (by rw [hpart])) ⟨_, hF2⟩ hdisj
  have hUbs : U ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs₁, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  have hDD₁ : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨D' ∪ N ∪ supp zT.1, σ', x'', ⟨pre, hbs₁, hP₁, ?_, ?_, ?_, ?_, ?_, _, hF2⟩, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hPool
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hkp]; exact h1
    · rw [hkp]; exact h2
    · rw [hkp]; exact h3
    · rw [hkp, hkpk, hkpr]; exact h4
  · refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · rw [hkp, hkpr, hkpk]; exact hTbl.lk ℓ
    · rw [hkp, hkpr, hkpk]; exact hTbl.th a
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hpool]; exact hLib.pool
    · intro a
      rw [hpool]
      show (x'.pool.tok.erase s).val a = ((y.env.pool.tok.erase s).val a).orElse fun _ => σ.tok.val a
      by_cases has : a = s
      · subst has
        simp [hσs]
      · rw [FMap.val_erase_of_ne _ has, FMap.val_erase_of_ne _ has]
        exact hLib.tok a
    · rw [hpool]
      show x'.pool.out.erase s = y.env.pool.out.erase s
      rw [hLib.out]
    · rw [hpool]; exact hLib.rest
    · rw [hpool]; exact hLib.lk
    · rw [hpool]; exact hLib.th
    · exact hbjT
    · rw [hfp.1]; exact hLib.free.1
    · intro m hm
      rw [hfp.1]
      rcases Finset.mem_union.1 (hLib.free.2.1 hm) with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨hmU, hmD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hmU, fun h₁ => ?_⟩)
        simp only [Finset.mem_union] at h₁
        rcases h₁ with (h₁ | h₁) | h₁
        · exact hmD h₁
        · exact hsU m (hNs h₁) hmU
        · exact hmD (hzD h₁)
    · intro m hm
      obtain ⟨hmU, hmD₁⟩ := Finset.mem_sdiff.1 hm
      exact hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hmU, fun h => hmD₁ (hDD₁ h)⟩)
    · show x'.priv = x₁.env.priv ∪ gh.Pc
      rw [hLib.priv, hfp.2]
  · exact fun h zz hj => LzBack.heap_inl H.valSwap H.ownSupp hInv₁ hP₁ h zz hj
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro m hm
      rcases Finset.mem_union.1 (hD' hm) with h | h
      · exact Finset.mem_union_left _ (hDD₁ h)
      · exact Finset.mem_union_right _ h
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left
    · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)
  · intro _
    exact Sys.Reach.move hmvS
  · intro hacc
    subst hacc
    exact ⟨_, _, Sys.Reach.refl _, hmvS, Sys.Reach.refl _⟩

private theorem back_env_E_quiet_fit (_H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D D₁ : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)} {C : Part 𝔸 W Fml}
    (hbs : bs = pre ++ y.bound) (hP : Proph pre y) (hP₁ : Proph pre x₁)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hfit' : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'))
    (hC : Join y.env.prod C x'.prod)
    (_hCs : ∀ g₀ X Y, BigJoin (y.env.pool.part g₀) y.env.pool.slots X → Join X C Y →
      BigJoin (x'.pool.part g₀) x'.pool.slots Y)
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh D₁ σ x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env))
    (hfit : FitsAt sem σ g z) (hfits₁ : Fits sem σ g₁) (hout : σ.out = FMap.empty)
    (_hg : g = y.shown ∧ g₁ = x₁.shown) (hheap : HeapOk bs g₁ x₁)
    (hmok : (E.part x₁.env.env).2 = (E.part y.env.env).2)
    (_hok : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env).2 =
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2)
    (hbj : BigJoin (y.env.pool.part (E.part x₁.env.env)) y.env.pool.slots x₁.env.prod)
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.park = y.park ∧ x₁.env.pool = y.env.pool ∧ x₁.env.free = y.env.free ∧
      x₁.env.priv = y.env.priv) :
    ∃ X'', Join x₁.env.prod C X'' ∧ Fits sem σ' (stripTok (y.env.priv ∪ gh.Pc) X'') := by
  obtain ⟨hkp, -, -, hkb, -, hkep, -, hkepr⟩ := hkeep
  set ρ := bdPerm pre with hρ
  set o := y.env.prod with ho
  set o₁ := x₁.env.prod with ho₁
  -- the tokens of the product of the old threads are the same after
  obtain ⟨R₀, hR₀, hjo⟩ := Cfg.take_env hInv.libProd
  obtain ⟨R₀', hR₀', hjo₁⟩ := Cfg.take_env hbj
  obtain rfl : R₀' = R₀ := hR₀'.func (Cfg.env_others hR₀)
  have hoo : o₁.2 = o.2 := snd_join_eq hjo₁ hjo hmok
  -- the heap of the target before
  obtain ⟨zT, hFT⟩ := hfit'
  obtain ⟨R₁, t, h1, h2, h3⟩ := Cfg.bj_decomp hFT.prod
  obtain ⟨cc, hcc, -⟩ := Cfg.take_env hfit.prod
  have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hFT.prod
  obtain ⟨Ry, hRy, hjy⟩ := Cfg.take_env hInv.prodOk
  have hjy1 : Join o.1 Ry.1 y.prod.1 := (part_join_iff.1 hjy).1
  have hfixP : ∀ (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (D₀ : Finset 𝔸) gL,
      BackInv sem own G gh D₀ σ x gL (E.part x.env.env) → Proph pre x →
      ρ • x.env.prod.1 = x.env.prod.1 := by
    intro x D₀ gL hI hPx
    obtain ⟨s₀, -, hs₀, hss, hsw⟩ := hI.libFix
    have hs1 : Supports (↑s₀ : Set 𝔸) x.env.prod.1 := fun π hπ =>
      congrArg Prod.fst ((LibSt.supports_iff.1 hs₀).2.1 π hπ)
    exact Proph.fix_smul hPx hs1 hss hsw
  have hfo : ρ • o.1 = o.1 := hfixP y _ _ hInv hP
  have hfo₁ : ρ • o₁.1 = o₁.1 := hfixP x₁ _ _ hInv₁ hP₁
  have hjyρ := NomSepAlg.join_smul ρ hjy1
  rw [hfo] at hjyρ
  -- `zT.1 = o.1 · (cc.1 · ρ Ry.1)` and `zT.1 = o.1 · (C.1 · t.1)`
  obtain ⟨K1, hK1, hzK1⟩ := join_assoc' hhe (join_comm hjyρ)
  have h3' : Join x'.prod.1 t.1 zT.1 := (part_join_iff.1 h3).1
  have hC1 : Join o.1 C.1 x'.prod.1 := (part_join_iff.1 hC).1
  obtain ⟨K2, hK2, hzK2⟩ := join_assoc hC1 h3'
  have hKK : K1 = K2 := join_cancel hzK1 (join_comm hzK2)
  -- the heap after
  obtain ⟨z₁, hF₁⟩ := hfits₁
  obtain ⟨cc₁, hcc₁, hg₁⟩ := Cfg.take_env hF₁.prod
  have ecc : cc₁ = cc := hcc₁.func (Cfg.env_others hcc)
  rw [ecc] at hg₁
  have hg₁1 : Join g₁.1 cc.1 z₁.1 := (part_join_iff.1 hg₁).1
  have hbs₁ : bs = pre ++ x₁.bound := by rw [hkb]; exact hbs
  obtain ⟨w, hw⟩ := hheap pre hbs₁ cc.1 z₁.1 (join_comm hg₁1)
  obtain ⟨Ry', hRy', hjy'⟩ := Cfg.take_env hprod
  have eRy : Ry' = Ry := hRy'.func (Cfg.env_others hRy)
  rw [eRy] at hjy'
  have hjx1 : Join o₁.1 Ry.1 x₁.prod.1 := (part_join_iff.1 hjy').1
  have hjxρ := NomSepAlg.join_smul ρ hjx1
  rw [hfo₁] at hjxρ
  obtain ⟨K1', hK1', hwK⟩ := join_assoc' hw (join_comm hjxρ)
  obtain rfl : K1' = K1 := join_func hK1' hK1
  rw [hKK] at hwK
  obtain ⟨X1, hX1, hX1t⟩ := join_assoc' (join_comm hwK) hK2
  -- the product after and the fit
  obtain ⟨-, hC2, hC3, hC4⟩ := part_join_iff.1 hC
  have hX : Join o₁ C (X1, x'.prod.2) := by
    refine part_join_iff.2 ⟨hX1, ?_, ?_, ?_⟩
    · rw [hoo]; exact hC2
    · rw [hoo]; exact hC3
    · rw [hoo]; exact hC4
  have hpv : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' = stripTok (y.env.priv ∪ gh.Pc) x'.prod := by
    show stripTok x'.priv x'.prod = _
    rw [hLib.priv]
  rw [hpv] at h3
  obtain ⟨-, h32, h33, h34⟩ := part_join_iff.1 h3
  have hz : Join (stripTok (y.env.priv ∪ gh.Pc) (X1, x'.prod.2)) t (w, zT.2) :=
    part_join_iff.2 ⟨hX1t, h32, h33, h34⟩
  refine ⟨_, hX, (w, zT.2), ⟨Cfg.bj_comp h1 h2 hz, ?_, hFT.good, hFT.out⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hFT.agree
  exact ⟨a1, a2, a3, a4⟩

private theorem back_env_E_quiet (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool}
    (hl : l = .quiet)
    (hmv : E.move y.env.env B N .quiet acc x₁.env.env)
    (hmok : MvOk sem (E.part y.env.env) (.quiet : MvLbl 𝔸 W Fml Y) (E.part x₁.env.env))
    (hbj : BigJoin (y.env.pool.part (E.part x₁.env.env)) y.env.pool.slots x₁.env.prod)
    (hpool : x₁.env.pool = y.env.pool)
    (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (.quiet : MvLbl 𝔸 W Fml Y)
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N l acc σ₁ g₁ x₁ := by
  subst hl
  intro D' σ' x' hT hInv hσD hyD hfit hdw hdw₁ hmove hfits₁ hB hout hout₁ hpr hg2 hg12 hNs hheap hInv₁
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, -, hD', zT, hFT⟩ := hT
  obtain ⟨hkp, hkw, hkpr, hkb, hks, hkpk⟩ := hkeep
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
  have hbs₂ := hbs₁
  rw [hkb] at hbs₂
  obtain rfl : pre = pre₁ := (List.append_cancel_right (hbs₂.symm.trans hbs)).symm
  obtain rfl : σ₁ = σ := by cases hmove; rfl
  have hg' := hg rfl
  have hmok' : (E.part x₁.env.env).2 = (E.part y.env.env).2 := hmok
  have hok' : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env).2 =
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2 := hok
  have hPc : Disjoint gh.Pc (y.env.pool.lk.dom ∪ y.env.pool.th.dom) := by
    have h := hInv.pcApart
    refine Finset.disjoint_of_subset_right ?_ h
    intro m hm
    simp only [Finset.mem_union] at hm ⊢
    tauto
  obtain ⟨C, hC, hCs⟩ := BackLib.split hLib hPc hInv.libProd
  obtain ⟨X'', hX'', zT'', hF''⟩ := back_env_E_quiet_fit H hbs hP hP₁ hPool hTbl hLib ⟨zT, hFT⟩ hC hCs
    hInv hInv₁ hfit hfits₁ hout hg' hheap hmok' hok' hbj hprod
    ⟨hkp, hkw, hkpr, hkb, hkpk, hpool, hfp⟩
  set x'' : LibSt 𝔸 S W Fml Y E.Q := ⟨x'.pool, X'', x₁.env.env, x'.free, x'.priv⟩ with hx''
  have hpart : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'' = stripTok (y.env.priv ∪ gh.Pc) X'' := by
    show stripTok x'.priv X'' = _
    rw [hLib.priv]
  have hsnd : ∀ (P : Finset 𝔸) (a b : Part 𝔸 W Fml), a.2 = b.2 → (stripTok P a).2 = (stripTok P b).2 := by
    intro P a b h
    obtain ⟨a0, a'⟩ := a
    obtain ⟨b0, b'⟩ := b
    simp only at h
    subst h
    rfl
  have htok : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'').2 =
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x').2 := by
    rw [hpart]
    show _ = (stripTok x'.priv x'.prod).2
    rw [hLib.priv, stripTok_union, stripTok_union]
    refine hsnd _ _ _ (snd_join_eq (stripTok_join (P := y.env.priv) hX'') (stripTok_join (P := y.env.priv) hC) ?_)
    have e := hok'
    simp only [SSA.SC.Pool.Env.liberal] at e
    rw [hfp.2] at e
    exact e
  -- the names
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hyD
  set U := (pre.map Prod.snd).toFinset with hU
  have hsU : ∀ m ∈ x₁.seen, m ∉ U := by
    intro m hm h
    simp only [hU, List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact hP₁.seen c hc hm
  have hz'U : supp zT.1 ⊆ D ∪ U := by
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hFT.prod
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro m hm
      have hc := supp_fst_subset_part hInv.seenProd (mem_supp_smul.1 hm)
      have hcD : (bdPerm pre)⁻¹ m ∈ D := hInv.seenD hyD hc
      have e1 : m = bdPerm pre ((bdPerm pre)⁻¹ m) := by simp
      rcases bdPerm_mem pre ((bdPerm pre)⁻¹ m) with h | h | h
      · rw [e1, h]
        exact Finset.mem_union_left _ hcD
      · rw [e1]
        refine Finset.mem_union_left _ (hDwait ?_)
        simp only [List.mem_toFinset, List.mem_map] at h
        obtain ⟨c, hc, hc'⟩ := h
        rw [← hc']
        exact hP.wait c hc
      · rw [e1]
        exact Finset.mem_union_right _ h
  have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ U := by
    intro m hm
    rw [hbs] at hm
    simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact Finset.mem_union_right _ hm
    · simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      exact Finset.mem_union_left _ (hDbound c hc).2
  have hBs : B ⊆ x₁.seen := by
    rw [hks]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hdisj : Disjoint B (D' ∪ supp zT.1) := by
    refine Finset.disjoint_left.2 fun m hmB hm' => ?_
    have hmD : m ∉ D := fun h => Finset.disjoint_left.1 hB hmB (Finset.mem_union_left _ h)
    have hmU : m ∈ D ∪ U := by
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 (hD' h) with h | h
        · exact Finset.mem_union_left _ h
        · exact hbsU h
      · exact hz'U h
    exact hsU m (hBs hmB) ((Finset.mem_union.1 hmU).resolve_left hmD)
  -- the move of the target
  have hbj' : BigJoin (x'.pool.part (E.part x₁.env.env)) x'.pool.slots X'' :=
    hCs _ _ _ hbj hX''
  have hmvT : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).move x' B N .quiet acc x'' := by
    refine Or.inr ⟨?_, rfl, rfl⟩
    have hmv' := hmv
    have hmok'' := hmok
    rw [← hLib.env] at hmv' hmok''
    exact BsEnv.env hmv' (fun l' h => by cases h) hmok'' hbj'
  have hF2 : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'') zT'' := by
    rw [hpart]; exact hF''
  have hmvS : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') acc
      (D' ∪ N ∪ supp zT.1, σ', x'') :=
    EMove.mk hFT hmvT (Move.quiet htok) ⟨_, hF2⟩ hdisj
  have hUbs : U ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs₁, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  have hDD₁ : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨D' ∪ N ∪ supp zT.1, σ', x'', ⟨pre, hbs₁, hP₁, ?_, ?_, ?_, ?_, ?_, _, hF2⟩, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hPool
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hkp]; exact h1
    · rw [hkp]; exact h2
    · rw [hkp]; exact h3
    · rw [hkp, hkpk, hkpr]; exact h4
  · refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · rw [hkp, hkpr, hkpk]; exact hTbl.lk ℓ
    · rw [hkp, hkpr, hkpk]; exact hTbl.th a
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hpool]; exact hLib.pool
    · rw [hpool]; exact hLib.tok
    · rw [hpool]; exact hLib.out
    · rw [hpool]; exact hLib.rest
    · rw [hpool]; exact hLib.lk
    · rw [hpool]; exact hLib.th
    · exact hbj'
    · rw [hfp.1]; exact hLib.free.1
    · intro m hm
      rw [hfp.1]
      rcases Finset.mem_union.1 (hLib.free.2.1 hm) with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨hmU, hmD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hmU, fun h₁ => ?_⟩)
        simp only [Finset.mem_union] at h₁
        rcases h₁ with (h₁ | h₁) | h₁
        · exact hmD h₁
        · exact hsU m (hNs h₁) hmU
        · exact hmD (hzD h₁)
    · intro m hm
      obtain ⟨hmU, hmD₁⟩ := Finset.mem_sdiff.1 hm
      exact hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hmU, fun h => hmD₁ (hDD₁ h)⟩)
    · show x'.priv = x₁.env.priv ∪ gh.Pc
      rw [hLib.priv, hfp.2]
  · exact fun h zz hj => LzBack.heap_inl H.valSwap H.ownSupp hInv₁ hP₁ h zz hj
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro m hm
      rcases Finset.mem_union.1 (hD' hm) with h | h
      · exact Finset.mem_union_left _ (hDD₁ h)
      · exact Finset.mem_union_right _ h
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left
    · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)
  · intro _
    exact Sys.Reach.move hmvS
  · intro hacc
    subst hacc
    exact ⟨_, _, Sys.Reach.refl _, hmvS, Sys.Reach.refl _⟩

private def EntOk : SSA.Pool.Lbl 𝔸 W Fml → Tbl 𝔸 W Fml → Prop
  | .fork a _, T => T.th.val a = none
  | .stop _ _, _ => True
  | .join a pq, T => ∃ Q, T.th.val a = some (Q, .stopped pq)
  | .detach a, T => T.th.val a ≠ none
  | .newlock ℓ _ _, T => T.lk.val ℓ = none
  | .acquire ℓ r, T => ∃ R, T.lk.val ℓ = some (R, .free r)
  | .release ℓ _, T => ∃ R, T.lk.val ℓ = some (R, .held)
  | .destroy ℓ r, T => ∃ R, T.lk.val ℓ = some (R, .free r)

private theorem _root_.SSA.Pool.TAct.entOk {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : EntOk l T := by
  cases h with
  | fork a Q h1 _ => exact h1
  | stop => trivial
  | join a Q pq _ h2 _ => exact ⟨Q, h2⟩
  | detach a Q e _ _ h3 _ => simp [EntOk, h3]
  | newlock ℓ R pR _ h2 _ _ _ => exact h2
  | acquire ℓ cl r _ _ h3 _ _ => exact ⟨_, h3⟩
  | release ℓ cl pR _ _ h3 _ _ _ => exact ⟨_, h3⟩
  | destroy ℓ R r _ h2 _ => exact ⟨_, h2⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem EntOk.congr {l : SSA.Pool.Lbl 𝔸 W Fml} {T T₂ : Tbl 𝔸 W Fml} (h : EntOk l T)
    (hlk : (Lbl.TouchesLk l) → T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : ¬ (Lbl.TouchesLk l) → T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l)) : EntOk l T₂ := by
  cases l with
  | stop a p => trivial
  | _ =>
    simp only [EntOk, Lbl.ent, Lbl.TouchesLk, not_false_eq_true, forall_const] at h hlk hth ⊢
    first | (rw [hth]; exact h) | (rw [hlk]; exact h)

private theorem _root_.SSA.Pool.TAct.retable_ent {T₀ T₀' T : Tbl 𝔸 W Fml} {p p' z : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T₀ p l T₀' p') (hns : ∀ a pq, l ≠ .stop a pq) (he : EntOk l T)
    (ha : T.Agree z) (hg : T.Good sem) (hs : Sub p z) : ∃ T', TAct sem T p l T' p' := by
  cases h with
  | fork a Q h1 h2 => exact ⟨_, TAct.fork a Q he h2⟩
  | stop a Q pq => exact absurd rfl (hns a pq)
  | newlock ℓ R pR h1 h2 h3 h4 h5 => exact ⟨_, TAct.newlock ℓ R pR h1 he h3 h4 h5⟩
  | join a Q pq h1 h2 h3 =>
    obtain ⟨Q', hQ'⟩ := he
    have e1 := hdl_sub (Sub.trans (Sub.of_join_right h1) hs)
    rw [ha.hdls a, hQ'] at e1
    obtain rfl : Q' = Q := congrArg Excl.val (Option.some.inj e1)
    exact ⟨_, TAct.join a Q' pq h1 hQ' h3⟩
  | detach a Q e h1 h2 h3 h4 =>
    obtain ⟨⟨Q', e'⟩, hQ'⟩ := Option.ne_none_iff_exists'.1 he
    have e1 := hdl_sub (Sub.trans (Sub.of_join_right h1) hs)
    rw [ha.hdls a, hQ'] at e1
    obtain rfl : Q' = Q := congrArg Excl.val (Option.some.inj e1)
    refine ⟨_, TAct.detach a Q' e' h1 h2 hQ' ?_⟩
    cases e' with
    | running => rfl
    | stopped q => exact h2 q (hg.stopped a Q' q hQ')
  | acquire ℓ cl r h1 h2 h3 h4 h5 =>
    obtain ⟨R, hR⟩ := he
    have e1 := (cell_sub_full (Sub.trans (Sub.of_join_right h2) hs)
      (by rw [ha.cells ℓ, hR]; rfl)).1
    exact ⟨_, TAct.acquire ℓ cl r h1 h2 (by rw [hR, e1]) h4 h5⟩
  | release ℓ cl pR h1 h2 h3 h4 h5 h6 =>
    obtain ⟨R, hR⟩ := he
    have e1 := (cell_sub_full (Sub.trans (Sub.of_join_right h2) hs)
      (by rw [ha.cells ℓ, hR]; rfl)).1
    exact ⟨_, TAct.release ℓ cl pR h1 h2 (by rw [hR, e1]) h4 h5 h6⟩
  | destroy ℓ R₀ r h1 h2 h3 =>
    obtain ⟨R, hR⟩ := he
    have e1 := (cell_sub_full (Sub.trans (Sub.of_join_right h1) hs)
      (by rw [ha.cells ℓ, hR]; rfl)).1
    simp only [LCell.full_fml] at e1
    subst e1
    exact ⟨_, TAct.destroy ℓ R₀ r h1 hR h3⟩

private theorem _root_.SSA.Pool.EAct.retable {T₀ T₀' T : Tbl 𝔸 W Fml} {p p' z : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T₀ p l T₀' p') (hns : ∀ a pq, l ≠ .stop a pq) (he : EntOk l T)
    (ha : T.Agree z) (hg : T.Good sem) (hs : Sub p z) : ∃ T', EAct sem T p l T' p' := by
  cases h with
  | fork a Q h1 h2 =>
    obtain ⟨T', h'⟩ := h1.retable_ent hns he ha hg hs
    exact ⟨T', .fork a Q h' h2⟩
  | stop a Q pq => exact absurd rfl (hns a pq)
  | gone a Q pq => exact absurd rfl (hns a pq)
  | node hl h1 =>
    obtain ⟨T', h'⟩ := h1.retable_ent hns he ha hg hs
    exact ⟨T', .node hl h'⟩

private theorem _root_.SSA.Pool.TAct.frame_ent' {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') :
    (∀ b, (b ≠ (Lbl.ent l) ∨ ¬ (Lbl.TouchesLk l)) → T'.lk.val b = T.lk.val b) ∧
      (∀ b, (b ≠ (Lbl.ent l) ∨ (Lbl.TouchesLk l)) → T'.th.val b = T.th.val b) := by
  cases h <;> refine ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [Lbl.ent, Lbl.TouchesLk, not_true, not_false_eq_true, or_true, or_false] at hb <;>
    first
    | rfl
    | exact FMap.val_insert_of_ne _ hb _
    | exact FMap.val_erase_of_ne _ hb

private theorem _root_.SSA.Pool.EAct.frame_ent' {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') :
    (∀ b, (b ≠ (Lbl.ent l) ∨ ¬ (Lbl.TouchesLk l)) → T'.lk.val b = T.lk.val b) ∧
      (∀ b, (b ≠ (Lbl.ent l) ∨ (Lbl.TouchesLk l)) → T'.th.val b = T.th.val b) := by
  cases h with
  | fork _ _ h1 _ => exact h1.frame_ent'
  | stop _ _ _ _ _ h1 => exact h1.frame_ent'
  | gone => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | node _ h1 => exact h1.frame_ent'

private theorem _root_.SSA.Pool.TAct.ent_det {T₁ T₁' T₂ T₂' : Tbl 𝔸 W Fml} {p₁ p₁' p₂ p₂' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h₁ : TAct sem T₁ p₁ l T₁' p₁') (h₂ : TAct sem T₂ p₂ l T₂' p₂')
    (hlk : (Lbl.TouchesLk l) → T₁.lk.val (Lbl.ent l) = T₂.lk.val (Lbl.ent l))
    (hth : ¬ (Lbl.TouchesLk l) → T₁.th.val (Lbl.ent l) = T₂.th.val (Lbl.ent l)) :
    ((Lbl.TouchesLk l) → T₁'.lk.val (Lbl.ent l) = T₂'.lk.val (Lbl.ent l)) ∧
      (¬ (Lbl.TouchesLk l) → T₁'.th.val (Lbl.ent l) = T₂'.th.val (Lbl.ent l)) := by
  cases h₁ with
  | fork a Q _ _ =>
    cases h₂
    exact ⟨fun h => h.elim, fun _ => by simp [Lbl.ent, Tbl.thIns]⟩
  | stop a Q pq h1 _ _ =>
    cases h₂ with
    | stop _ Q' _ h1' _ _ =>
      have e := hth id
      simp only [Lbl.ent] at e
      rw [h1, h1'] at e
      obtain rfl : Q = Q' := (Prod.mk.inj (Option.some.inj e)).1
      exact ⟨fun h => h.elim, fun _ => by simp [Lbl.ent, Tbl.thIns]⟩
  | join a Q pq _ _ _ =>
    cases h₂
    exact ⟨fun h => h.elim, fun _ => by simp [Lbl.ent, Tbl.thDel]⟩
  | detach a Q e _ _ _ _ =>
    cases h₂
    exact ⟨fun h => h.elim, fun _ => by simp [Lbl.ent, Tbl.thDel]⟩
  | newlock ℓ R pR _ _ _ _ _ =>
    cases h₂
    exact ⟨fun _ => by simp [Lbl.ent, Tbl.lkIns], fun h => absurd trivial h⟩
  | acquire ℓ cl r _ _ h3 _ _ =>
    cases h₂ with
    | acquire _ cl' _ _ _ h3' _ _ =>
      have e := hlk trivial
      simp only [Lbl.ent] at e
      rw [h3, h3'] at e
      have e' : cl.fml = cl'.fml := (Prod.mk.inj (Option.some.inj e)).1
      exact ⟨fun _ => by simp [Lbl.ent, Tbl.lkIns, e'], fun h => absurd trivial h⟩
  | release ℓ cl pR _ _ h3 _ _ _ =>
    cases h₂ with
    | release _ cl' _ _ _ h3' _ _ _ =>
      have e := hlk trivial
      simp only [Lbl.ent] at e
      rw [h3, h3'] at e
      have e' : cl.fml = cl'.fml := (Prod.mk.inj (Option.some.inj e)).1
      exact ⟨fun _ => by simp [Lbl.ent, Tbl.lkIns, e'], fun h => absurd trivial h⟩
  | destroy ℓ R r _ _ _ =>
    cases h₂
    exact ⟨fun _ => by simp [Lbl.ent, Tbl.lkDel], fun h => absurd trivial h⟩

private theorem _root_.SSA.Pool.EAct.ent_det {T₁ T₁' T₂ T₂' : Tbl 𝔸 W Fml} {p₁ p₁' p₂ p₂' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h₁ : EAct sem T₁ p₁ l T₁' p₁') (h₂ : EAct sem T₂ p₂ l T₂' p₂')
    (hlk : (Lbl.TouchesLk l) → T₁.lk.val (Lbl.ent l) = T₂.lk.val (Lbl.ent l))
    (hth : ¬ (Lbl.TouchesLk l) → T₁.th.val (Lbl.ent l) = T₂.th.val (Lbl.ent l)) :
    ((Lbl.TouchesLk l) → T₁'.lk.val (Lbl.ent l) = T₂'.lk.val (Lbl.ent l)) ∧
      (¬ (Lbl.TouchesLk l) → T₁'.th.val (Lbl.ent l) = T₂'.th.val (Lbl.ent l)) := by
  cases h₁ with
  | fork a Q a1 _ =>
    cases h₂ with
    | fork _ _ a2 _ => exact TAct.ent_det a1 a2 hlk hth
    | node hl _ => exact hl.elim
  | stop a Q pq _ e1 a1 =>
    cases h₂ with
    | stop _ _ _ _ _ a2 => exact TAct.ent_det a1 a2 hlk hth
    | gone _ _ _ _ e2 _ =>
      have e := hth id
      simp only [Lbl.ent] at e
      rw [e1, e2] at e
      cases e
    | node hl _ => exact hl.elim
  | gone a Q pq _ e1 _ =>
    cases h₂ with
    | stop _ _ _ _ e2 _ =>
      have e := hth id
      simp only [Lbl.ent] at e
      rw [e1, e2] at e
      cases e
    | gone => exact ⟨hlk, hth⟩
    | node hl _ => exact hl.elim
  | node hl a1 =>
    cases h₂ with
    | fork => exact hl.elim
    | stop => exact hl.elim
    | gone => exact hl.elim
    | node _ a2 => exact TAct.ent_det a1 a2 hlk hth

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem _root_.SSA.Pool.EAct.fitsAt_env' {σ : Cfg 𝔸 S W Fml X} {g z g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} (h : EAct sem σ.toTbl g l T' g') (hF : FitsAt sem σ g z)
    (hfk : ∀ a Q, l = .fork a Q → a ∉ z.2.2.2.dom) :
    ∃ z', FitsAt sem (σ.withTbl T') g' z' := by
  cases h with
  | node hl h1 => exact h1.fitsAt_env hl hF
  | gone a Q pq hj hth hq =>
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hF.prod
    obtain ⟨u, hu, hgu⟩ := join_assoc (join_comm hj) hgR
    have eu : u = (z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) := join_runTok_eq hgu
    refine ⟨u, BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hu, ?_, hF.good, hF.out⟩
    rw [eu]
    exact hF.agree.runDel fun Q' h' => by
      have h'' : σ.th.val a = some (Q', .running) := h'
      rw [hth] at h''
      cases h''
  | stop a Q pq hj hth h1 =>
    obtain ⟨r₂, hr₂, hF₂⟩ := FitsAt.shift_in hF hj
    obtain ⟨z', hz', hA, -, -⟩ := TAct.fitsAt (σ := σ.setRest r₂) h1 hF₂ (i := .env) Cfg.env_mem_slots
      (fun _ => by simp) (fun _ => by simp) rfl
    rw [← Cfg.part_env] at hz'
    obtain ⟨R₁, t, h1', h2', h3'⟩ := Cfg.bj_decomp hz'
    have h2'' : Join r₂ R₁ t := h2'
    obtain ⟨t₀, ht₀, ht₀'⟩ := join_xchg hr₂ h2''
    obtain ⟨z₀, hz₀, hz₀'⟩ := join_assoc' h3' ht₀'
    have ez : z₀ = (z'.1, z'.2.1, z'.2.2.1, z'.2.2.2.erase a) := join_runTok_eq (join_comm hz₀')
    obtain ⟨core, hcore⟩ := Cfg.setRest_core (σ.withTbl T') r₂
    refine ⟨z₀, Cfg.bj_comp (σ := σ.withTbl T') (by
      have := h1'
      rw [show ((σ.setRest r₂).withTbl T') = (σ.withTbl T').setRest r₂ from rfl, core] at this
      exact this.congr fun i hi => (hcore i hi)) ht₀ hz₀, ?_, h1.good hF.good, hF.out⟩
    rw [ez]
    exact hA
  | fork a Q h1 hj =>
    obtain ⟨z', hz', hA, hzt, -⟩ := TAct.fitsAt h1 hF (i := .env) Cfg.env_mem_slots
      (fun _ => by simp) (fun _ => by simp) rfl
    rw [← Cfg.part_env] at hz'
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hz'
    have ha : a ∉ z'.2.2.2.dom := by rw [hzt]; exact hfk a Q rfl
    have hj' := join_runTok_of_not_mem Q ha
    obtain ⟨u, hu, hu'⟩ := join_assoc hgR hj'
    obtain ⟨v, hv, hv'⟩ := join_assoc' hu' (join_comm hu)
    obtain rfl : v = g' := join_func hv hj
    refine ⟨_, BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hv', hA, h1.good hF.good, hF.out⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem tkn_runTok' (n : 𝔸) (Q : Fml) : tkn (runTok W n Q) = {n} := by
  simp [tkn, runTok, FMap.dom_single]

private theorem _root_.SSA.Pool.EAct.ent_tkn {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : (Lbl.ent l) ∈ tkn p ∪ tkn p' := by
  have hs : ∀ {q r : Part 𝔸 W Fml} {n : 𝔸}, Sub q r → tkn q = {n} → n ∈ tkn r :=
    fun hq e => tkn_mono hq (e ▸ Finset.mem_singleton_self _)
  cases h with
  | fork a Q _ hj => exact Finset.mem_union_right _ (hs (Sub.of_join_right hj) (tkn_runTok' a Q))
  | stop a Q pq hj _ _ => exact Finset.mem_union_left _ (hs (Sub.of_join_right hj) (tkn_runTok' a Q))
  | gone a Q pq hj _ _ => exact Finset.mem_union_left _ (hs (Sub.of_join_right hj) (tkn_runTok' a Q))
  | node hl h1 =>
    cases h1 with
    | fork => exact hl.elim
    | stop => exact hl.elim
    | join a Q pq hj _ _ => exact Finset.mem_union_left _ (hs (Sub.of_join_right hj) (tkn_hdl a Q))
    | detach a Q e hj _ _ _ => exact Finset.mem_union_left _ (hs (Sub.of_join_right hj) (tkn_hdl a Q))
    | newlock ℓ R pR _ _ _ _ hj =>
      exact Finset.mem_union_right _ (hs (Sub.of_join_right hj) (tkn_cell ℓ _))
    | acquire ℓ cl r _ hj _ _ _ =>
      exact Finset.mem_union_left _ (hs (Sub.of_join_right hj) (tkn_cell ℓ cl))
    | release ℓ cl pR _ hj _ _ _ _ =>
      exact Finset.mem_union_left _ (hs (Sub.of_join_right hj) (tkn_cell ℓ cl))
    | destroy ℓ R r hj _ _ =>
      exact Finset.mem_union_left _ (hs (Sub.of_join_right hj) (tkn_cell ℓ _))

private theorem TokEq.join {m : 𝔸} {a a' R c c' : Part 𝔸 W Fml} (h : Join a R c) (h' : Join a' R c')
    (e : TokEq m a a') : TokEq m c c' := by
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨-, j2, j3, j4⟩ := part_join_iff.1 h
  obtain ⟨-, j2', j3', j4'⟩ := part_join_iff.1 h'
  have x2 := FMap.join_iff.1 j2 m
  have x3 := FMap.join_iff.1 j3 m
  have x4 := FMap.join_iff.1 j4 m
  rw [e1] at x2
  rw [e2] at x3
  rw [e3] at x4
  exact ⟨OJoin.func x2 (FMap.join_iff.1 j2' m), OJoin.func x3 (FMap.join_iff.1 j3' m),
    OJoin.func x4 (FMap.join_iff.1 j4' m)⟩

private theorem _root_.SSA.Pool.EAct.tokEq {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {m : 𝔸}
    (h : EAct sem T p l T' p') (hns : ∀ a pq, l ≠ .stop a pq) (hn : m ≠ (Lbl.ent l))
    (hg : m ∉ tkn (Lbl.gv l)) : TokEq m p' p := by
  cases h with
  | fork a Q h1 hj =>
    exact (join_tokEq hj (by rw [tkn_runTok']; exact Finset.notMem_singleton.2 hn)).symm.trans
      ((TAct.tokEq h1) hn hg)
  | stop a Q pq => exact absurd rfl (hns a pq)
  | gone a Q pq => exact absurd rfl (hns a pq)
  | node _ h1 => exact (TAct.tokEq h1) hn hg

private theorem gv_disj {T₀ T₀' T T' : Tbl 𝔸 W Fml} {p p' q q' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {P : Finset 𝔸} (h₀ : TAct sem T₀ p l T₀' p') (h : TAct sem T q l T' q') (hp : Disjoint (tkn p) P)
    (hlk : ∀ R e, T.lk.val (Lbl.ent l) = some (R, e) → Disjoint (tkn e.part) P)
    (hth : ∀ R e, T.th.val (Lbl.ent l) = some (R, e) → Disjoint (tkn e.part) P) :
    Disjoint (tkn (Lbl.gv l)) P := by
  have hsub : ∀ {r : Part 𝔸 W Fml}, Sub r p → Disjoint (tkn r) P := fun hr =>
    Finset.disjoint_of_subset_left (tkn_mono hr) hp
  have hemp : Disjoint (tkn (emp : Part 𝔸 W Fml)) P := hsub ⟨p, join_emp p⟩
  cases h with
  | fork => exact hemp
  | detach => exact hemp
  | stop a Q pq _ _ _ =>
    cases h₀ with
    | stop _ _ _ _ _ hj => exact hsub (Sub.of_join_left hj)
  | join a Q pq _ ha _ => exact hth Q (.stopped pq) ha
  | newlock ℓ R pR _ _ _ _ _ =>
    cases h₀ with
    | newlock _ _ _ _ _ _ hj _ => exact hsub (Sub.of_join_left hj)
  | acquire ℓ cl r _ _ hl _ _ => exact hlk _ (.free r) hl
  | release ℓ cl pR _ _ _ _ _ _ =>
    cases h₀ with
    | release _ _ _ _ hj _ _ hj₀ _ => exact hsub (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
  | destroy ℓ R r _ hl _ => exact hlk _ (.free r) hl

private theorem run_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} (h : Join a b c) (ha : n ∈ a.2.2.2.dom)
    (hb : n ∈ b.2.2.2.dom) : False := by
  have h1 := FMap.join_iff.1 (part_join_iff.1 h).2.2.2 n
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 hb
  rw [hx, hy] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact Excl.not_cjoin hc

private theorem env_park {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : ∃ K, Join gL K x.prod ∧ Sub x.park K := by
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  obtain ⟨e, E₀, -, hrE, -, hpE⟩ := BigJoin.take2 Cfg.env_mem_slots Cfg.rest_mem_slots
    (by intro h; cases h) hI.prodOk
  exact ⟨E₀, hpE, Sub.trans ⟨r₀, hr₀⟩ (Sub.of_join_left hrE)⟩

private def EntCond {Q : Type u} [MulAction (FinPerm 𝔸) Q] (ρ : FinPerm 𝔸) (Pc : Finset 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) (l : SSA.Pool.Lbl 𝔸 W Fml) : Prop :=
  ((Lbl.TouchesLk l) → (∀ e, (ρ • x.pool).lk.val (Lbl.ent l) = some e → (Lbl.ent l) ∉ x.priv ∧ e.2.isHeld = true) ∧
      ((ρ • x.pool).lk.val (Lbl.ent l) = none → (Lbl.ent l) ∉ Pc ∧ (Lbl.ent l) ∉ x.park.2.2.1.dom)) ∧
  (¬ (Lbl.TouchesLk l) → ((Lbl.ent l) ∉ (ρ • x.pool).th.dom ∧ (Lbl.ent l) ∉ Pc ∧ (Lbl.ent l) ∉ x.park.2.1.dom) ∨
      ((∃ a, l = .detach a) ∧ (Lbl.ent l) ∈ (ρ • x.pool).th.dom ∧ (Lbl.ent l) ∉ x.priv ∧
        ((x.pool.th.val (Lbl.ent l)).map fun e => e.2.part).getD emp = emp))

private theorem _root_.SSA.Pool.EAct.detach_none {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {a : 𝔸}
    (h : EAct sem T p (.detach a) T' p') : T'.th.val a = none := by
  cases h with
  | node _ h1 =>
    cases h1
    simp [Tbl.thDel]

private theorem _root_.SSA.Pool.EAct.entOk {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : EntOk l T := by
  cases h with
  | fork _ _ h1 _ => exact h1.entOk
  | stop => trivial
  | gone => trivial
  | node _ h1 => exact h1.entOk

omit [Nominal 𝔸 Z] in
private theorem tbl_eq {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y Q} {σ' : Cfg 𝔸 S W Fml Y} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (hTbl : BackTbl ρ Pc σ y σ') (hC : EntCond ρ Pc y l) :
    ((Lbl.TouchesLk l) → σ'.lk.val (Lbl.ent l) = σ.lk.val (Lbl.ent l)) ∧
      (¬ (Lbl.TouchesLk l) → (Lbl.ent l) ∉ (ρ • y.pool).th.dom → σ'.th.val (Lbl.ent l) = σ.th.val (Lbl.ent l)) := by
  refine ⟨fun hk => ?_, fun hk hn => ?_⟩
  · obtain ⟨c1, c2⟩ := hC.1 hk
    rw [hTbl.lk]
    exact rhs_lk_eq _ c1 c2
  · rcases hC.2 hk with ⟨c1, c2, c3⟩ | ⟨-, c1, -⟩
    · rw [hTbl.th]
      exact rhs_th_eq _ _ _ c1 c2 c3
    · exact absurd c1 hn

private theorem tbl_after {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y x₁ : LzSt 𝔸 S W Fml Y Q} {σ' : Cfg 𝔸 S W Fml Y}
    {T' T'' : Tbl 𝔸 W Fml} {g g₁ p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (hTbl : BackTbl ρ Pc σ y σ') (hC : EntCond ρ Pc y l)
    (hsrc : EAct sem σ.toTbl g l T' g₁) (htgt : EAct sem σ'.toTbl p l T'' p')
    (hT : x₁.pool.toTbl = y.pool.toTbl) (hpriv : x₁.priv = y.priv) (hpark : x₁.park = y.park) :
    BackTbl ρ Pc (σ.withTbl T') x₁ (σ'.withTbl T'') := by
  obtain ⟨hs1, hs2⟩ := hsrc.frame_ent'
  obtain ⟨ht1, ht2⟩ := htgt.frame_ent'
  obtain ⟨q1, q2⟩ := tbl_eq hTbl hC
  refine BackTbl.update hTbl (Lbl.ent l) hT hpriv hpark
    (fun b hb => ⟨hs1 b (Or.inl hb), ht1 b (Or.inl hb)⟩)
    (fun b hb => ⟨hs2 b (Or.inl hb), ht2 b (Or.inl hb)⟩) ?_ ?_
  · by_cases hk : (Lbl.TouchesLk l)
    · obtain ⟨c1, c2⟩ := hC.1 hk
      refine Eq.trans ?_ (rhs_lk_eq _ c1 c2).symm
      exact (htgt.ent_det hsrc (fun _ => q1 hk) (fun h => absurd hk h)).1 hk
    · have e1 : (σ'.withTbl T'').lk.val (Lbl.ent l) = σ'.lk.val (Lbl.ent l) := ht1 _ (Or.inr hk)
      have e2 : (σ.withTbl T').lk.val (Lbl.ent l) = σ.lk.val (Lbl.ent l) := hs1 _ (Or.inr hk)
      rw [e1, e2]
      exact hTbl.lk _
  · by_cases hk : (Lbl.TouchesLk l)
    · have e1 : (σ'.withTbl T'').th.val (Lbl.ent l) = σ'.th.val (Lbl.ent l) := ht2 _ (Or.inr hk)
      have e2 : (σ.withTbl T').th.val (Lbl.ent l) = σ.th.val (Lbl.ent l) := hs2 _ (Or.inr hk)
      have hd : (Lbl.ent l) ∈ (σ.withTbl T').th.dom ↔ (Lbl.ent l) ∈ σ.th.dom := by
        rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e2]
      rw [e1, e2, hTbl.th]
      simp only [hd]
    · rcases hC.2 hk with ⟨c1, c2, c3⟩ | ⟨⟨a, rfl⟩, c1, c2, -⟩
      · refine Eq.trans ?_ (rhs_th_eq _ _ _ c1 c2 c3).symm
        exact (htgt.ent_det hsrc (fun h => absurd h hk) (fun _ => q2 hk c1)).2 hk
      · have e1 : (σ'.withTbl T'').th.val a = none := htgt.detach_none
        have e2 : (σ.withTbl T').th.val a = none := hsrc.detach_none
        have hd : a ∉ (σ.withTbl T').th.dom := FMap.not_mem_dom_iff.2 e2
        simp only [Lbl.ent] at c1 c2 ⊢
        have hn : ¬ (a ∈ y.priv ∨ a ∈ (σ.withTbl T').th.dom) := by tauto
        rw [e1]
        simp only [c1, hn, ite_true, ite_false]

private theorem pool_after {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y x₁ : LzSt 𝔸 S W Fml Y Q} {σ' : Cfg 𝔸 S W Fml Y}
    {T' T'' : Tbl 𝔸 W Fml} {g g₁ : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (hPool : BackPool ρ σ y σ') (hC : EntCond ρ Pc y l) (hfix : ρ (Lbl.ent l) = (Lbl.ent l))
    (hsrc : EAct sem σ.toTbl g l T' g₁)
    (hp : x₁.pool = y.pool) (hpriv : x₁.priv = y.priv) (hpark : x₁.park = y.park) :
    BackPool ρ (σ.withTbl T') x₁ (σ'.withTbl T'') := by
  obtain ⟨h1, h2, h3, h4⟩ := hPool
  obtain ⟨r₀, ph, hr1, hr2, hr3⟩ := h4
  obtain ⟨-, hs2⟩ := hsrc.frame_ent'
  refine ⟨by rw [hp]; exact h1, by rw [hp]; exact h2, by rw [hp]; exact h3, ?_⟩
  rw [hp, hpriv, hpark]
  refine ⟨r₀, ph, hr1, phantom_congr hr2 fun a ha hpa => ?_, hr3⟩
  by_cases hk : a ≠ (Lbl.ent l) ∨ (Lbl.TouchesLk l)
  · left
    have e : (σ.withTbl T').th.val a = σ.th.val a := hs2 a hk
    rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e]
  · have hk' : a = (Lbl.ent l) ∧ ¬ (Lbl.TouchesLk l) := by tauto
    obtain ⟨rfl, hk'⟩ := hk'
    rcases hC.2 hk' with ⟨c1, -, -⟩ | ⟨-, -, -, c3⟩
    · exfalso
      obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ha
      have h' : (ρ • y.pool.th).val (Lbl.ent l) = some (ρ • e) := by
        rw [FMap.smul_val_fixed hfix, he]; rfl
      exact c1 (FMap.mem_dom_of_eq_some h')
    · exact Or.inr c3

private theorem dom_mono {a c : Part 𝔸 W Fml} (h : Sub a c) :
    a.2.1.dom ⊆ c.2.1.dom ∧ a.2.2.1.dom ⊆ c.2.2.1.dom ∧ a.2.2.2.dom ⊆ c.2.2.2.dom := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨-, j2, j3, j4⟩ := part_join_iff.1 hr
  rw [FMap.join_dom j2, FMap.join_dom j3, FMap.join_dom j4]
  exact ⟨Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right⟩

private theorem ent_cond {Q₀ : Type u} [MulAction (FinPerm 𝔸) Q₀] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {ρ : FinPerm 𝔸} {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q₀)}
    {σ' : Cfg 𝔸 S W Fml Y} {gL gE g g₁ p p' K zT gT : Part 𝔸 W Fml} {lb : SSA.Pool.Lbl 𝔸 W Fml}
    {T' T₀ T₀' : Tbl 𝔸 W Fml}
    (hInv : BackInv sem own G gh D σ y gL gE) (hfn : ρ (Lbl.ent lb) = (Lbl.ent lb))
    (hTbl : BackTbl ρ gh.Pc σ y σ') (hFT : FitsAt sem σ' gT zT) (hpz : Sub p zT)
    (hK : Join p K y.prod) (hpk : Sub y.park K)
    (hsrc : EAct sem σ.toTbl g lb T' g₁) (hg2 : g.2 = y.shown.2)
    (h₀ : EAct sem T₀ p lb T₀' p') (hnP : (Lbl.ent lb) ∉ gh.Pc)
    (hfresh : lb.made = {(Lbl.ent lb)} → (Lbl.ent lb) ∉ y.pool.lk.dom ∪ y.pool.th.dom) :
    EntCond ρ gh.Pc y lb := by
  have hOL := FMap.smul_val_fixed hfn y.pool.lk
  have hOT := FMap.smul_val_fixed hfn y.pool.th
  have hpy : Sub p y.prod := Sub.of_join_left hK
  -- an entry of no thread in the own table
  have thc : (Lbl.ent lb) ∉ y.pool.th.dom → (Lbl.ent lb) ∉ (ρ • y.pool).th.dom := fun h hm => by
    obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hm
    have he' : (ρ • y.pool.th).val (Lbl.ent lb) = some e := he
    rw [hOT, FMap.not_mem_dom_iff.1 h] at he'
    cases he'
  -- a lock: no free copy and not of the rest
  have lkc : (∀ R r, y.pool.lk.val (Lbl.ent lb) = some (R, .free r) → (Lbl.ent lb) ∉ y.priv → False) →
      (Lbl.ent lb) ∉ y.priv → (Lbl.ent lb) ∉ y.park.2.2.1.dom →
      (∀ e, (ρ • y.pool).lk.val (Lbl.ent lb) = some e → (Lbl.ent lb) ∉ y.priv ∧ e.2.isHeld = true) ∧
      ((ρ • y.pool).lk.val (Lbl.ent lb) = none → (Lbl.ent lb) ∉ gh.Pc ∧ (Lbl.ent lb) ∉ y.park.2.2.1.dom) := by
    intro hcp hpriv hpk'
    refine ⟨fun e he => ⟨hpriv, ?_⟩, fun _ => ⟨hnP, hpk'⟩⟩
    have he' : (ρ • y.pool.lk).val (Lbl.ent lb) = some e := he
    rw [hOL] at he'
    obtain ⟨⟨R₀, e₀⟩, he₀, rfl⟩ := Option.map_eq_some_iff.1 he'
    cases e₀ with
    | free r₀ => exact (hcp R₀ r₀ he₀ hpriv).elim
    | held => rfl
  -- a `stop`: the run token of the thread
  have stc : ∀ a, (Lbl.ent lb) = a → a ∈ g.2.2.2.dom → a ∈ p.2.2.2.dom →
      a ∉ (ρ • y.pool).th.dom ∧ a ∉ gh.Pc ∧ a ∉ y.park.2.1.dom := by
    intro a ea hga hpa
    subst ea
    have hpriv : (Lbl.ent lb) ∉ y.priv := fun h => by
      have e1 : g.2.2.2 = y.shown.2.2.2 := congrArg (fun q => q.2.2) hg2
      obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hga
      rw [e1] at hv
      have hv' : (if (Lbl.ent lb) ∈ y.priv then none else y.prod.2.2.2.val (Lbl.ent lb)) = some v := hv
      rw [ite_eq_left h] at hv'
      cases hv'
    have hpr : (Lbl.ent lb) ∉ y.park.2.2.2.dom := fun hm => run_excl hK hpa ((dom_mono hpk).2.2 hm)
    exact ⟨thc fun hm => hpr (hInv.cpRun _ hm hpriv), hnP, fun hm => hpr (hInv.deadRun _ hm)⟩
  cases hsrc with
  | fork a Q h1 _ =>
    cases h1 with
    | fork _ _ ha _ =>
    refine ⟨fun h => h.elim, fun _ => Or.inl ⟨thc fun hm => hfresh rfl (Finset.mem_union_right _ hm),
      hnP, fun hm => ?_⟩⟩
    obtain ⟨-, Q', hQ'⟩ := hInv.deadTh a hm
    rw [ha] at hQ'
    cases hQ'
  | stop a Q pq hj _ _ =>
    refine ⟨fun h => h.elim, fun _ => Or.inl (stc a rfl
      (FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj⟩)) ?_)⟩
    cases h₀ with
    | stop _ _ _ hj' _ _ => exact FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj'⟩)
    | gone _ _ _ hj' _ _ => exact FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj'⟩)
    | node hl _ => exact hl.elim
  | gone a Q pq hj _ _ =>
    refine ⟨fun h => h.elim, fun _ => Or.inl (stc a rfl
      (FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj⟩)) ?_)⟩
    cases h₀ with
    | stop _ _ _ hj' _ _ => exact FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj'⟩)
    | gone _ _ _ hj' _ _ => exact FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj'⟩)
    | node hl _ => exact hl.elim
  | node hl h1 =>
    cases h1 with
    | fork => exact hl.elim
    | stop => exact hl.elim
    | join a Q pq _ h2 _ =>
      have hpriv : a ∉ y.priv := fun h => Finset.disjoint_left.1 hInv.privApart h
        (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h2))
      refine ⟨fun h => h.elim, fun _ => Or.inl ⟨thc fun hm => ?_, hnP, fun hm => ?_⟩⟩
      · obtain ⟨-, -, Q', p₀, -, hσ⟩ := hInv.cpTh a hm hpriv
        rw [h2] at hσ
        rcases hσ with h | h <;> cases h
      · obtain ⟨-, Q', hQ'⟩ := hInv.deadTh a hm
        rw [h2] at hQ'
        cases hQ'
    | detach a Q e h1 h2 h3 h4 =>
      have hpriv : a ∉ y.priv := fun h => Finset.disjoint_left.1 hInv.privApart h
        (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h3))
      -- the handle of `p`
      obtain ⟨Q₀, hQ₀p⟩ : ∃ Q₀, Sub (hdl W a Q₀) p := by
        cases h₀ with
        | node _ h0 =>
          cases h0 with
          | detach _ Q₀ _ hj _ _ _ => exact ⟨Q₀, Sub.of_join_right hj⟩
      refine ⟨fun h => h.elim, fun _ => ?_⟩
      by_cases hown : a ∈ y.pool.th.dom
      · obtain ⟨-, -, Q', p₀, hx, hσ⟩ := hInv.cpTh a hown hpriv
        rw [h3] at hσ
        rcases hσ with h | h
        · cases h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hρ : (ρ • y.pool.th).val a = some (ρ • Q, .stopped (ρ • p₀)) := by
          simp only [Lbl.ent] at hOT
          rw [hOT, hx]; rfl
        have hmem : a ∈ (ρ • y.pool).th.dom := FMap.mem_dom_of_eq_some hρ
        have hσ' : σ'.th.val a = some (ρ • Q, .stopped (ρ • p₀)) := by
          rw [hTbl.th a, ite_eq_left hmem, ite_eq_left (Or.inr (FMap.mem_dom_of_eq_some h3))]
          exact hρ
        -- the formula of the handle
        have hz := hdl_sub (Sub.trans hQ₀p hpz)
        rw [hFT.agree.hdls a, hσ'] at hz
        have hQρ : ρ • Q = Q₀ := congrArg Excl.val (Option.some.inj hz)
        have hgQ : g.2.1.val a = some ⟨Q⟩ := hdl_sub (Sub.of_join_right h1)
        have e1 : g.2.1 = y.shown.2.1 := congrArg (fun q => q.1) hg2
        rw [e1] at hgQ
        have hgQ' : (if a ∈ y.priv then none else y.prod.2.1.val a) = some ⟨Q⟩ := hgQ
        rw [ite_eq_right hpriv, hdl_sub (Sub.trans hQ₀p hpy)] at hgQ'
        have hQQ : Q₀ = Q := congrArg Excl.val (Option.some.inj hgQ')
        rw [hQQ] at hQρ
        rw [hQρ] at hσ'
        have hp₀ : ρ • p₀ = emp := h2 _ (hFT.good.stopped a _ _ hσ')
        refine Or.inr ⟨⟨a, rfl⟩, hmem, hpriv, ?_⟩
        show ((y.pool.th.val a).map fun e => e.2.part).getD emp = emp
        rw [hx]
        show p₀ = emp
        rw [← inv_smul_smul ρ p₀, hp₀, NomSepAlg.smul_emp]
      · refine Or.inl ⟨thc hown, hnP, fun hm => ?_⟩
        exact hdl_excl hK (by rw [FMap.mem_dom_iff]; exact ⟨_, hdl_sub hQ₀p⟩) ((dom_mono hpk).1 hm)
    | newlock ℓ R pR _ h2 _ _ _ =>
      have hfr : ℓ ∉ y.pool.lk.dom ∪ y.pool.th.dom := hfresh rfl
      refine ⟨fun _ => ⟨fun e he => ?_, fun _ => ⟨hnP, fun hm => ?_⟩⟩, fun h => absurd trivial h⟩
      · have he' : (ρ • y.pool.lk).val ℓ = some e := he
        simp only [Lbl.ent] at hOL
        rw [hOL, FMap.not_mem_dom_iff.1 fun h => hfr (Finset.mem_union_left _ h)] at he'
        cases he'
      · obtain ⟨-, R', hR'⟩ := hInv.deadLk ℓ hm
        rw [h2] at hR'
        cases hR'
    | acquire ℓ cl r _ _ h3 _ _ =>
      have hpriv : ℓ ∉ y.priv := fun h => Finset.disjoint_left.1 hInv.privApart h
        (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h3))
      refine ⟨fun _ => lkc (fun R r' hx hp => ?_) hpriv fun hm => ?_, fun h => absurd trivial h⟩
      · have := hInv.cpLk ℓ R r' hx hp
        rw [h3] at this
        cases this
      · obtain ⟨-, R', hR'⟩ := hInv.deadLk ℓ hm
        rw [h3] at hR'
        cases hR'
    | destroy ℓ R r _ h2 _ =>
      have hpriv : ℓ ∉ y.priv := fun h => Finset.disjoint_left.1 hInv.privApart h
        (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h2))
      refine ⟨fun _ => lkc (fun R' r' hx hp => ?_) hpriv fun hm => ?_, fun h => absurd trivial h⟩
      · have := hInv.cpLk ℓ R' r' hx hp
        rw [h2] at this
        cases this
      · obtain ⟨-, R', hR'⟩ := hInv.deadLk ℓ hm
        rw [h2] at hR'
        cases hR'
    | release ℓ cl pR _ _ h3 _ _ _ =>
      have hpriv : ℓ ∉ y.priv := fun h => Finset.disjoint_left.1 hInv.privApart h
        (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h3))
      -- the held cell of `p`
      obtain ⟨c₀, hc₀p, hc₀⟩ : ∃ c₀ : LCell Fml, Sub (cell W ℓ c₀) p ∧ c₀.held = true := by
        cases h₀ with
        | node _ h0 =>
          cases h0 with
          | release _ c₀ _ hh hj _ _ _ _ => exact ⟨c₀, Sub.of_join_right hj, hh⟩
      have hcell : ∀ c : LCell Fml, (cell W ℓ c : Part 𝔸 W Fml).2.2.1.val ℓ = some c := fun c =>
        FMap.val_single_self ℓ _
      refine ⟨fun _ => lkc (fun R r' hx hp => ?_) hpriv fun hm => ?_, fun h => absurd trivial h⟩
      · obtain ⟨cl', hcl', hcl'h⟩ := hInv.cpFree ℓ R r' hx hp
        obtain ⟨c', hc', hc'h⟩ := held_sub (Sub.trans hc₀p hpy) (hcell c₀) hc₀
        rw [hcl'] at hc'
        cases hc'
        rw [hcl'h] at hc'h
        cases hc'h
      · obtain ⟨R', hR'⟩ := hInv.parkLk ℓ hm
        have hKc := cell_full_sub (Sub.trans ⟨_, join_cell_erase hR'⟩ hpk)
        refine cell_full_excl hK ?_ hKc
        obtain ⟨cz, hcz, -⟩ := cell_sub hc₀p
        exact FMap.mem_dom_of_eq_some hcz

private theorem gv_disj' {T₀ T₀' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {P : Finset 𝔸}
    (h : EAct sem T₀ p l T₀' p') (hns : ∀ a pq, l ≠ .stop a pq) (hp : Disjoint (tkn p) P)
    (hp' : Disjoint (tkn p') P) : Disjoint (tkn (Lbl.gv l)) P := by
  have hsub : ∀ {r : Part 𝔸 W Fml}, Sub r p → Disjoint (tkn r) P := fun hr =>
    Finset.disjoint_of_subset_left (tkn_mono hr) hp
  have hsub' : ∀ {r : Part 𝔸 W Fml}, Sub r p' → Disjoint (tkn r) P := fun hr =>
    Finset.disjoint_of_subset_left (tkn_mono hr) hp'
  have hemp : Disjoint (tkn (emp : Part 𝔸 W Fml)) P := hsub ⟨p, join_emp p⟩
  cases h with
  | fork => exact hemp
  | stop a Q pq => exact absurd rfl (hns a pq)
  | gone a Q pq => exact absurd rfl (hns a pq)
  | node _ h1 =>
    cases h1 with
    | fork => exact hemp
    | detach => exact hemp
    | stop a Q pq => exact absurd rfl (hns a pq)
    | join a Q pq _ _ hj' => exact hsub' (Sub.of_join_right hj')
    | newlock ℓ R pR _ _ _ hj _ => exact hsub (Sub.of_join_left hj)
    | acquire ℓ cl r _ _ _ _ hj' => exact hsub' (Sub.of_join_right hj')
    | release _ _ _ _ hj _ _ hj₀ _ => exact hsub (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
    | destroy ℓ R r _ _ hj' => exact hsub' (Sub.of_join_right hj')

private theorem Lbl.ent_names (l : SSA.Pool.Lbl 𝔸 W Fml) : (Lbl.ent l) ∈ l.names := by
  cases l <;> simp [Lbl.names, Lbl.ent]

private theorem join_of_sub {a b c C : Part 𝔸 W Fml} (h : Sub a b) (hj : Join b C c) :
    ∃ X, Join a C X := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨X, hX, -⟩ := join_assoc hr hj
  exact ⟨X, hX⟩

private theorem _root_.SSA.Pool.EAct.stop_sub {T T' : Tbl 𝔸 W Fml} {p p' pq : Part 𝔸 W Fml} {a : 𝔸}
    (h : EAct sem T p (.stop a pq) T' p') : Sub p' p := by
  cases h with
  | stop _ _ _ hj _ hact =>
    cases hact with
    | stop _ _ _ _ _ hj' => exact Sub.trans (Sub.of_join_right hj') (Sub.of_join_left hj)
  | gone _ _ _ hj _ _ => exact Sub.of_join_left hj
  | node hl _ => exact False.elim hl

private theorem _root_.SSA.Pool.EAct.stop_run {T T' : Tbl 𝔸 W Fml} {p p' pq : Part 𝔸 W Fml} {a : 𝔸}
    (h : EAct sem T p (.stop a pq) T' p') : a ∈ p.2.2.2.dom := by
  cases h with
  | stop _ _ _ hj _ _ => exact FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj⟩)
  | gone _ _ _ hj _ _ => exact FMap.mem_dom_of_eq_some (runTok_sub ⟨_, hj⟩)
  | node hl _ => exact False.elim hl

private theorem stop_tgt {T T₀ T₀' T' T₂ : Tbl 𝔸 W Fml} {g g₁ p p' zT yP xP R pq : Part 𝔸 W Fml}
    {a : 𝔸} {P H : Finset 𝔸}
    (hs : EAct sem T g (.stop a pq) T' g₁) (h₀ : EAct sem T₀ p (.stop a pq) T₀' p')
    (hth : T₂.th.val a = T.th.val a) (ha : T₂.Agree zT) (hpz : Sub p zT)
    (hy : Join p R yP) (hx : Join p' R xP) (haP : a ∉ P) (hsp : stripTok P pq = pq)
    (hg : g = markHeld H (stripTok P yP)) (hg₁ : g₁ = markHeld H (stripTok P xP)) :
    ∃ T'', EAct sem T₂ p (.stop a pq) T'' p' := by
  have hQ : ∀ Q Q₀, T.th.val a = some (Q, .running) → Join p' (runTok W a Q₀) p ∨
      (∃ p₁, Join p₁ (runTok W a Q₀) p) → Q = Q₀ := by
    intro Q Q₀ hT hj
    have h1 : zT.2.2.2.val a = some ⟨Q₀⟩ := by
      rcases hj with hj | ⟨p₁, hj⟩
      · exact runTok_sub (Sub.trans (Sub.of_join_right hj) hpz)
      · exact runTok_sub (Sub.trans (Sub.of_join_right hj) hpz)
    rw [ha.runs a Q (hth.trans hT)] at h1
    exact Excl.mk.inj (Option.some.inj h1)
  cases hs with
  | stop _ Qs _ hj hths hact =>
    cases hact with
    | stop _ Q₂ _ hth2 hpq hj2 =>
    have e := Option.some.inj ((hth2 : T.th.val a = _).symm.trans hths)
    obtain rfl : Qs = Q₂ := (congrArg Prod.fst e).symm
    cases h₀ with
    | stop _ Q₀ _ hj₀ _ hact₀ =>
      cases hact₀ with
      | stop _ _ _ _ _ hj3 =>
      obtain rfl := hQ Qs Q₀ hths (Or.inr ⟨_, hj₀⟩)
      exact ⟨_, .stop a Qs pq hj₀ (hth.trans hths) (.stop a Qs pq (hth.trans hths) hpq hj3)⟩
    | gone _ Q₀ _ hj₀ _ _ =>
      obtain rfl := hQ Qs Q₀ hths (Or.inl hj₀)
      obtain ⟨ac, hac, hac'⟩ := join_xchg hj₀ hy
      obtain rfl : xP = ac := join_func hx hac
      have hpe : pq = emp := part_emp_of_stop (g₁' := xP) hac' haP
        (by rw [← hg₁]; exact join_comm hj2) (by rw [← hg]; exact hj)
      subst hpe
      exact ⟨_, .stop a Qs emp hj₀ (hth.trans hths)
        (.stop a Qs emp (hth.trans hths) hpq (join_comm (join_emp p')))⟩
    | node hl _ => exact False.elim hl
  | gone _ Qs _ hj hths hpqs =>
    cases h₀ with
    | gone _ Q₀ _ hj₀ _ hpq₀ => exact ⟨T₂, .gone a Q₀ pq hj₀ (hth.trans hths) hpq₀⟩
    | stop _ Q₀ _ hj₀ hth₀ hact₀ =>
      cases hact₀ with
      | stop _ Q₃ _ hth3 hpq3 hj3 =>
      obtain ⟨u, hu, hu'⟩ := join_xchg hj₀ hy
      obtain ⟨v, hv, hv'⟩ := join_xchg (join_comm hj3) hu
      obtain rfl : xP = v := join_func hx hv
      obtain ⟨X, hX, hX'⟩ := join_xchg hv' hu'
      have hpe : pq = emp := part_emp_of_gone (g₁' := xP) hX hX' hsp haP
        (by rw [← hg, ← hg₁]; exact hj)
      subst hpe
      obtain rfl : _ = p' := join_func hj3 (join_comm (join_emp p'))
      have e := Option.some.inj ((hth3 : T₀.th.val a = _).symm.trans hth₀)
      obtain rfl : Q₀ = Q₃ := (congrArg Prod.fst e).symm
      exact ⟨T₂, .gone a Q₀ emp hj₀ (hth.trans hths) hpq3⟩
    | node hl _ => exact False.elim hl
  | node hl _ => exact False.elim hl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem _root_.SSA.V35c1ddb8.SC.Pool.BackLib.pool_dom {Q : Type u} {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml} {x' : LibSt 𝔸 S W Fml Y Q}
    (hL : BackLib fz U Pc D σ o gE x') {a : 𝔸} (ha : a ∈ x'.pool.pool.dom) :
    a ∈ o.pool.pool.dom ∨ a ∈ σ.pool.dom := by
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ha
  rw [hL.pool a] at he
  cases ho : o.pool.pool.val a with
  | some e' => exact Or.inl (FMap.mem_dom_of_eq_some ho)
  | none =>
    rw [ho] at he
    cases hs : σ.pool.val a with
    | some e' => exact Or.inr (FMap.mem_dom_of_eq_some hs)
    | none => rw [hs] at he; cases he

private theorem back_env_E_fin (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D D' : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {lb : SSA.Pool.Lbl 𝔸 W Fml}
    {acc : Bool} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    {zT C : Part 𝔸 W Fml} {T' T'' : Tbl 𝔸 W Fml}
    (hbs : bs = pre ++ y.bound) (hbs₁ : bs = pre ++ x₁.bound) (hP : Proph pre y)
    (hP₁ : Proph pre x₁) (hPool : BackPool (bdPerm pre) σ y σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hD' : D' ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hFT : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') zT)
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) (σ.withTbl T') x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env))
    (hyD : Supports (↑D : Set 𝔸) y) (hfit : FitsAt sem σ g z) (hB : Disjoint B (D ∪ supp z.1))
    (hout : σ.out = FMap.empty) (hzD : supp z.1 ⊆ D) (hNs : N ⊆ x₁.seen) (hBs : B ⊆ x₁.seen)
    (hmv : E.move y.env.env B N (.node lb) acc x₁.env.env)
    (hnw : Disjoint lb.new (y.env.pool.pool.dom ∪ y.env.pool.out.dom))
    (hmok : MvOk sem (E.part y.env.env) (.node lb : MvLbl 𝔸 W Fml Y) (E.part x₁.env.env))
    (hbj : BigJoin (y.env.pool.part (E.part x₁.env.env)) y.env.pool.slots x₁.env.prod)
    (hpool : x₁.env.pool = y.env.pool) (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (hC : Join y.env.prod C x'.prod)
    (hCs : ∀ g₀ X Y, BigJoin (y.env.pool.part g₀) y.env.pool.slots X → Join X C Y →
      BigJoin (x'.pool.part g₀) x'.pool.slots Y)
    (hX : (∃ X'', Join x₁.env.prod C X'') ∨ ∀ m ∈ y.env.priv ∪ gh.Pc, TokEq m x₁.env.prod y.env.prod)
    (hE2 : EAct sem σ'.toTbl ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) lb T''
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hfk : ∀ a Q, lb = .fork a Q → a ∉ zT.2.2.2.dom)
    (hnewT : Disjoint lb.new (σ'.pool.dom ∪ σ'.out.dom))
    (hnewS : Disjoint lb.new (σ.pool.dom ∪ σ.out.dom))
    (hPool₁ : BackPool (bdPerm pre) (σ.withTbl T') x₁ (σ'.withTbl T''))
    (hTbl₁ : BackTbl (bdPerm pre) gh.Pc (σ.withTbl T') x₁ (σ'.withTbl T''))
    (hPc₁ : ∀ b ∈ gh.Pc, T'.lk.val b = σ.lk.val b ∧ T'.th.val b = σ.th.val b) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh (D ∪ N ∪ supp z.1) (σ.withTbl T') x₁.shown x₁ D'' σ'' x'' ∧
      (acc = false →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'')) ∧
      (acc = true → ∃ s₁ s₂,
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') s₁ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ (D'', σ'', x'')) := by
  set P := y.env.priv ∪ gh.Pc with hPdef
  -- the parts of the liberal environment, without the tokens of `P`
  have hpv : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' = stripTok P x'.prod := by
    show stripTok x'.priv x'.prod = _
    rw [hLib.priv]
  have hpY : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env = stripTok y.env.priv y.env.prod := rfl
  have hp1 : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env = stripTok y.env.priv x₁.env.prod := by
    show stripTok x₁.env.priv x₁.env.prod = _
    rw [hfp.2]
  have hstrip : ∀ (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (D₀ : Finset 𝔸)
      (σ₀ : Cfg 𝔸 S W Fml Z), x.env.priv = y.env.priv →
      BackInv sem own G gh D₀ σ₀ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env) →
      stripTok P x.env.prod = stripTok y.env.priv x.env.prod := by
    intro x D₀ σ₀ hx hI
    obtain ⟨K, hK, -⟩ := env_park hI
    rw [hPdef, stripTok_union]
    refine stripTok_of_disjoint (Finset.disjoint_of_subset_left ?_
      (Finset.disjoint_of_subset_right Finset.subset_union_left hI.tsEnv))
    have := tkn_mono (Sub.of_join_left hK)
    show tkn (stripTok y.env.priv x.env.prod) ⊆ _
    rw [← hx]
    exact this
  have hsY := hstrip y D σ rfl hInv
  have hs1 := hstrip x₁ _ _ hfp.2 hInv₁
  -- the fit after
  set F := stripTok P C with hF
  have hjF : Join (stripTok y.env.priv y.env.prod) F (stripTok P x'.prod) := by
    have := stripTok_join (P := P) hC
    rwa [hsY] at this
  have hFT' := hFT
  rw [hpv] at hFT'
  obtain ⟨r₂, hr₂, hF₂⟩ := FitsAt.shift_in hFT' hjF
  obtain ⟨z₁, hz₁⟩ := EAct.fitsAt_env' (σ := σ'.setRest r₂) hE2 hF₂ hfk
  obtain ⟨w, hw, hFw⟩ := FitsAt.shift_out (σ := σ'.withTbl T'') hz₁ hr₂
  rw [hp1] at hw
  obtain ⟨X'', hX''⟩ : ∃ X'', Join x₁.env.prod C X'' := by
    rcases hX with h | h
    · exact h
    · have hw1 : Join (stripTok P x₁.env.prod) (stripTok P C) w := by rw [hs1]; exact hw
      refine (unstrip_join (X := x'.prod) hw1 fun m hm => ?_).imp fun _ h => h.1
      obtain ⟨e1, e2, e3⟩ := h m hm
      rw [e1, e2, e3]
      exact ⟨FMap.join_iff.1 hC.2.1 m, FMap.join_iff.1 hC.2.2.1 m, FMap.join_iff.1 hC.2.2.2 m⟩
  have hw' : Join (stripTok y.env.priv x₁.env.prod) F (stripTok P X'') := by
    have := stripTok_join (P := P) hX''
    rwa [hs1] at this
  obtain rfl : w = stripTok P X'' := join_func hw hw'
  set x'' : LibSt 𝔸 S W Fml Y E.Q := ⟨x'.pool, X'', x₁.env.env, x'.free, x'.priv⟩ with hx''
  have hpart : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'' = stripTok P X'' := by
    show stripTok x'.priv X'' = _
    rw [hLib.priv]
  -- the names
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hyD
  set U := (pre.map Prod.snd).toFinset with hU
  have hsU : ∀ m ∈ x₁.seen, m ∉ U := by
    intro m hm h
    simp only [hU, List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact hP₁.seen c hc hm
  have hz'U : supp zT.1 ⊆ D ∪ U := by
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hFT.prod
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro m hm
      have hc := supp_fst_subset_part hInv.seenProd (mem_supp_smul.1 hm)
      have hcD : (bdPerm pre)⁻¹ m ∈ D := hInv.seenD hyD hc
      have e1 : m = bdPerm pre ((bdPerm pre)⁻¹ m) := by simp
      rcases bdPerm_mem pre ((bdPerm pre)⁻¹ m) with h | h | h
      · rw [e1, h]
        exact Finset.mem_union_left _ hcD
      · rw [e1]
        refine Finset.mem_union_left _ (hDwait ?_)
        simp only [List.mem_toFinset, List.mem_map] at h
        obtain ⟨c, hc, hc'⟩ := h
        rw [← hc']
        exact hP.wait c hc
      · rw [e1]
        exact Finset.mem_union_right _ h
  have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ U := by
    intro m hm
    rw [hbs] at hm
    simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact Finset.mem_union_right _ hm
    · simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      exact Finset.mem_union_left _ (hDbound c hc).2
  have hdisj : Disjoint B (D' ∪ supp zT.1) := by
    refine Finset.disjoint_left.2 fun m hmB hm' => ?_
    have hmD : m ∉ D := fun h => Finset.disjoint_left.1 hB hmB (Finset.mem_union_left _ h)
    have hmU : m ∈ D ∪ U := by
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 (hD' h) with h | h
        · exact Finset.mem_union_left _ h
        · exact hbsU h
      · exact hz'U h
    exact hsU m (hBs hmB) ((Finset.mem_union.1 hmU).resolve_left hmD)
  -- the move of the target
  have hbj' : BigJoin (x'.pool.part (E.part x₁.env.env)) x'.pool.slots X'' :=
    hCs _ _ _ hbj hX''
  have hnw' : ∀ l₀ : SSA.Pool.Lbl 𝔸 W Fml, (MvLbl.node lb : MvLbl 𝔸 W Fml Y) = .node l₀ →
      Disjoint l₀.new (x'.pool.pool.dom ∪ x'.pool.out.dom) := by
    intro l₀ e
    cases e
    refine Finset.disjoint_left.2 fun a ha hm => ?_
    rcases Finset.mem_union.1 hm with h | h
    · rcases hLib.pool_dom h with h' | h'
      · exact Finset.disjoint_left.1 hnw ha (Finset.mem_union_left _ h')
      · exact Finset.disjoint_left.1 hnewS ha (Finset.mem_union_left _ h')
    · rw [hLib.out] at h
      exact Finset.disjoint_left.1 hnw ha (Finset.mem_union_right _ h)
  have hmvT : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).move x' B N (.node lb) acc x'' := by
    refine Or.inr ⟨?_, rfl, rfl⟩
    have hmv' := hmv
    have hmok'' := hmok
    rw [← hLib.env] at hmv' hmok''
    exact BsEnv.env hmv' hnw' hmok'' hbj'
  have hEf : EAct sem σ'.toTbl (stripTok P x'.prod) lb T'' (stripTok P X'') := by
    rw [hpY, hp1] at hE2
    exact EAct.frame hE2 hjF hw'
  have hF2 : FitsAt sem (σ'.withTbl T'') ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'') z₁ := by
    rw [hpart]; exact hFw
  have hmvS : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') acc
      (D' ∪ N ∪ supp zT.1, σ'.withTbl T'', x'') := by
    refine EMove.mk hFT hmvT ?_ ⟨_, hF2⟩ hdisj
    rw [hpv, hpart]
    exact Move.node hEf hnewT
  have hUbs : U ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs₁, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  have hDD₁ : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨D' ∪ N ∪ supp zT.1, σ'.withTbl T'', x'',
    ⟨pre, hbs₁, hP₁, hPool₁, hTbl₁, ?_, ?_, ?_, _, hF2⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hpool]; exact hLib.pool
    · rw [hpool]; exact hLib.tok
    · rw [hpool]; exact hLib.out
    · rw [hpool]; exact hLib.rest
    · intro ℓ
      rw [hpool]
      show x'.pool.lk.val ℓ = if ℓ ∈ gh.Pc then T'.lk.val ℓ else y.env.pool.lk.val ℓ
      rw [hLib.lk]
      by_cases hℓ : ℓ ∈ gh.Pc
      · rw [ite_eq_left hℓ, ite_eq_left hℓ, (hPc₁ ℓ hℓ).1]
      · rw [ite_eq_right hℓ, ite_eq_right hℓ]
    · intro a
      rw [hpool]
      show x'.pool.th.val a = if a ∈ gh.Pc then T'.th.val a else y.env.pool.th.val a
      rw [hLib.th]
      by_cases ha : a ∈ gh.Pc
      · rw [ite_eq_left ha, ite_eq_left ha, (hPc₁ a ha).2]
      · rw [ite_eq_right ha, ite_eq_right ha]
    · exact hbj'
    · rw [hfp.1]; exact hLib.free.1
    · intro m hm
      rw [hfp.1]
      rcases Finset.mem_union.1 (hLib.free.2.1 hm) with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨hmU, hmD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hmU, fun h₁ => ?_⟩)
        simp only [Finset.mem_union] at h₁
        rcases h₁ with (h₁ | h₁) | h₁
        · exact hmD h₁
        · exact hsU m (hNs h₁) hmU
        · exact hmD (hzD h₁)
    · intro m hm
      obtain ⟨hmU, hmD₁⟩ := Finset.mem_sdiff.1 hm
      exact hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hmU, fun h => hmD₁ (hDD₁ h)⟩)
    · show x'.priv = x₁.env.priv ∪ gh.Pc
      rw [hLib.priv, hfp.2]
  · exact fun h zz hj => LzBack.heap_inl H.valSwap H.ownSupp hInv₁ hP₁ h zz hj
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro m hm
      rcases Finset.mem_union.1 (hD' hm) with h | h
      · exact Finset.mem_union_left _ (hDD₁ h)
      · exact Finset.mem_union_right _ h
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left
    · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)
  · intro _
    exact Sys.Reach.move hmvS
  · intro hacc
    subst hacc
    exact ⟨_, _, Sys.Reach.refl _, hmvS, Sys.Reach.refl _⟩

private theorem back_env_E_node (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {lb : SSA.Pool.Lbl 𝔸 W Fml} (hl : l = .node lb) (hl₀ : l₀ = .node lb)
    (hmv : E.move y.env.env B N l₀ acc x₁.env.env)
    (hnw : ∀ l', l₀ = .node l' → Disjoint l'.new (y.env.pool.pool.dom ∪ y.env.pool.out.dom))
    (hmok : MvOk sem (E.part y.env.env) l₀ (E.part x₁.env.env))
    (hbj : BigJoin (y.env.pool.part (E.part x₁.env.env)) y.env.pool.slots x₁.env.prod)
    (hpool : x₁.env.pool = y.env.pool)
    (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N l acc σ₁ g₁ x₁ := by
  subst hl hl₀
  intro D' σ' x' hT hInv hσD hyD hfit hdw hdw₁ hmove hfits₁ hB hout hout₁ hpr hg2 hg12 hNs hheap hInv₁
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, -, hD', zT, hFT⟩ := hT
  obtain ⟨hkp, hkw, hkpr, hkb, hks, hkpk⟩ := hkeep
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
  have hbs₂ := hbs₁
  rw [hkb] at hbs₂
  obtain rfl : pre = pre₁ := (List.append_cancel_right (hbs₂.symm.trans hbs)).symm
  cases hmove with
  | @node _ _ T' hEs hnewσ =>
  have hPc : Disjoint gh.Pc (y.env.pool.lk.dom ∪ y.env.pool.th.dom) := by
    have h := hInv.pcApart
    refine Finset.disjoint_of_subset_right ?_ h
    intro m hm
    simp only [Finset.mem_union] at hm ⊢
    tauto
  obtain ⟨C, hC, hCs⟩ := BackLib.split hLib hPc hInv.libProd
  obtain ⟨T₀, T₀', h₀⟩ : ∃ T T', EAct sem T ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) lb T'
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) := hok
  obtain ⟨T₁, T₁', h₁⟩ : ∃ T T', EAct sem T (E.part y.env.env) lb T' (E.part x₁.env.env) := id hmok
  obtain ⟨K, hK, hpk⟩ := env_park hInv
  obtain ⟨K₁, hK₁, -⟩ := env_park hInv₁
  set P := y.env.priv ∪ gh.Pc with hPdef
  have hpP : Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)) P := by
    refine Finset.disjoint_of_subset_left (tkn_mono (Sub.of_join_left hK)) ?_
    rw [hPdef, Finset.union_comm]
    exact hInv.tsEnv
  have hpP' : Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) P := by
    refine Finset.disjoint_of_subset_left (tkn_mono (Sub.of_join_left hK₁)) ?_
    rw [hPdef, Finset.union_comm, ← hfp.2]
    exact hInv₁.tsEnv
  have hnP : (Lbl.ent lb) ∉ P := fun h => by
    rcases Finset.mem_union.1 h₀.ent_tkn with h' | h'
    · exact Finset.disjoint_left.1 hpP h' h
    · exact Finset.disjoint_left.1 hpP' h' h
  have hnPc : (Lbl.ent lb) ∉ gh.Pc := fun h => hnP (Finset.mem_union_right _ h)
  have hfn : bdPerm pre (Lbl.ent lb) = (Lbl.ent lb) := by
    have hn : (Lbl.ent lb) ∈ (MvLbl.node lb : MvLbl 𝔸 W Fml Z).names := Lbl.ent_names lb
    refine hP₁.fix ?_ (fun h => Finset.disjoint_left.1 hdw₁ hn h)
    rw [hks]
    exact Finset.mem_union_right _ hn
  have hfresh : lb.made = {(Lbl.ent lb)} → (Lbl.ent lb) ∉ y.pool.lk.dom ∪ y.pool.th.dom := by
    intro hm hmem
    have hB' : (Lbl.ent lb) ∈ B := H.named.fresh _ _ _ _ _ _ hmv
      (show (Lbl.ent lb) ∈ lb.made by rw [hm]; exact Finset.mem_singleton_self _)
    have hyS := Cfg.supports_iff.1 hInv.seenPool
    have hs : (Lbl.ent lb) ∈ y.seen := by
      rcases Finset.mem_union.1 hmem with h | h
      · exact FMap.dom_subset_of_supports (fun π hπ => congrArg Tbl.lk (hyS.1 π hπ)) h
      · exact FMap.dom_subset_of_supports (fun π hπ => congrArg Tbl.th (hyS.1 π hπ)) h
    exact Finset.disjoint_left.1 hB hB' (Finset.mem_union_left _ (hInv.seenD hyD hs))
  -- the part of the target before is in the whole of the target
  have hpv : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' = stripTok P x'.prod := by
    show stripTok x'.priv x'.prod = _
    rw [hLib.priv]
  have hsY : stripTok P y.env.prod = stripTok y.env.priv y.env.prod := by
    rw [hPdef, stripTok_union]
    refine stripTok_of_disjoint (Finset.disjoint_of_subset_left (tkn_mono (Sub.of_join_left hK))
      (Finset.disjoint_of_subset_right Finset.subset_union_left hInv.tsEnv))
  have hjF : Join (stripTok y.env.priv y.env.prod) (stripTok P C) (stripTok P x'.prod) := by
    have := stripTok_join (P := P) hC
    rwa [hsY] at this
  have hpz : Sub ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) zT := by
    obtain ⟨R, -, hR⟩ := Cfg.take_env hFT.prod
    rw [hpv] at hR
    exact Sub.trans (Sub.of_join_left hjF) (Sub.of_join_left hR)
  have hCnd : EntCond (bdPerm pre) gh.Pc y lb :=
    ent_cond hInv hfn hTbl hFT hpz hK hpk hEs hg2 h₀ hnPc hfresh
  -- the node in the table of the target, and the tokens at the names of `P`
  obtain ⟨T'', hE2, hX⟩ : ∃ T'', EAct sem σ'.toTbl ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) lb T''
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) ∧
      ((∃ X'', Join x₁.env.prod C X'') ∨ ∀ m ∈ P, TokEq m x₁.env.prod y.env.prod) := by
    by_cases hns : ∀ a pq, lb ≠ .stop a pq
    swap
    · push Not at hns
      obtain ⟨a, pq, rfl⟩ := hns
      have hth : σ'.th.val a = σ.th.val a := by
        rcases hCnd.2 (fun h => h) with ⟨hn, -, -⟩ | ⟨⟨a', e⟩, -, -, -⟩
        · exact (tbl_eq hTbl hCnd).2 (fun h => h) hn
        · cases e
      have hgs := hg rfl
      have haP : a ∉ y.priv := fun h => by
        have hga := hEs.stop_run
        rw [hgs.1] at hga
        obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hga
        have hv' : (if a ∈ y.priv then none else y.prod.2.2.2.val a) = some v := hv
        rw [ite_eq_left h] at hv'
        cases hv'
      obtain ⟨R, hR, hy⟩ := Cfg.take_env hInv.prodOk
      obtain ⟨R', hR', hx⟩ := Cfg.take_env hprod
      obtain rfl : R' = R := BigJoin.func (Cfg.env_others hR') hR
      obtain ⟨T'', hE2⟩ := stop_tgt (P := y.priv) (H := y.pool.lk.dom \ y.priv) hEs h₀ hth hFT.agree
        hpz hy hx haP (hstp a pq rfl) hgs.1 (by rw [hgs.2]; simp only [LzSt.shown, hkp, hkpr])
      have hX : ∃ X'', Join x₁.env.prod C X'' := by
        obtain ⟨Re, hRe, hje⟩ := Cfg.take_env hbj
        obtain ⟨Re', hRe', hje'⟩ := Cfg.take_env hInv.libProd
        obtain rfl : Re = Re' := BigJoin.func (Cfg.env_others hRe) hRe'
        obtain ⟨d, hd⟩ := h₁.stop_sub
        obtain ⟨u, hu, hu'⟩ := join_assoc hd hje'
        obtain rfl : u = x₁.env.prod := join_func hu hje
        exact join_of_sub ⟨d, hu'⟩ hC
      exact ⟨T'', hE2, Or.inl hX⟩
    have hEnt : EntOk lb σ'.toTbl := by
      by_cases hk : (Lbl.TouchesLk lb)
      · exact EntOk.congr hEs.entOk (fun _ => (tbl_eq hTbl hCnd).1 hk) (fun h => absurd hk h)
      · rcases hCnd.2 hk with ⟨hn, -, -⟩ | ⟨⟨a, e⟩, hmem, -, -⟩
        · exact EntOk.congr hEs.entOk (fun h => absurd h hk) (fun _ => (tbl_eq hTbl hCnd).2 hk hn)
        · have hs := hEs.entOk
          subst e
          show σ'.th.val a ≠ none
          have hmem' : a ∈ (bdPerm pre • y.pool).th.dom := hmem
          obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hmem'
          have hσa : a ∈ σ.th.dom := FMap.mem_dom_iff.2 (Option.ne_none_iff_exists'.1 hs)
          rw [hTbl.th a, ite_eq_left hmem', ite_eq_left (Or.inr hσa)]
          show (bdPerm pre • y.pool).th.val a ≠ none
          rw [hv]
          exact Option.some_ne_none v
    obtain ⟨T'', hE2⟩ := EAct.retable h₀ hns hEnt hFT.agree hFT.good hpz
    -- the tokens at the names of `P`
    have hX : ∀ m ∈ P, TokEq m x₁.env.prod y.env.prod := by
      intro m hm
      obtain ⟨R, hR, hj⟩ := Cfg.take_env hbj
      obtain ⟨R', hR', hj'⟩ := Cfg.take_env hInv.libProd
      obtain rfl : R = R' := BigJoin.func (Cfg.env_others hR) hR'
      have hgv : Disjoint (tkn (Lbl.gv lb)) P := gv_disj' h₀ hns hpP hpP'
      exact TokEq.join hj hj' (h₁.tokEq hns (fun e => hnP (by rw [← e]; exact hm))
        (fun h => Finset.disjoint_left.1 hgv h hm))
    exact ⟨T'', hE2, Or.inr hX⟩
  -- the new thread
  have hfa : ∀ a ∈ lb.new, bdPerm pre a = a := by
    intro a ha
    cases lb <;> first | exact (Finset.notMem_empty _ ha).elim | replace ha := Finset.mem_singleton.mp ha
    subst ha
    exact hfn
  have hnewT : Disjoint lb.new (σ'.pool.dom ∪ σ'.out.dom) := by
    refine Finset.disjoint_left.2 fun a ha hm => Finset.disjoint_left.1 (hnew lb rfl) ha ?_
    rw [hPool.pool, hPool.out] at hm
    simp only [Cfg.smul_pool, Cfg.smul_out, Finset.mem_union] at hm ⊢
    rcases hm with h | h
    · refine Or.inl ((FMap.mem_smul_dom (π := bdPerm pre)).1 ?_)
      rw [hfa a ha]; exact h
    · refine Or.inr ((FMap.mem_smul_dom (π := bdPerm pre)).1 ?_)
      rw [hfa a ha]; exact h
  have hfk : ∀ a Q, lb = .fork a Q → a ∉ zT.2.2.2.dom := by
    intro a Q e hm
    subst e
    obtain ⟨hσ's, hgx⟩ := target_supports H hP hPool hTbl hLib hInv hσD hyD
    have hz's := Cfg.supports_prod hσ's (hgx.mono (Finset.coe_subset.2 Finset.subset_union_left)) hFT.prod
    have haB : a ∈ B := H.named.fresh _ _ _ _ _ _ hmv (Finset.mem_singleton_self a)
    have haD : a ∉ D := fun h => Finset.disjoint_left.1 hB haB (Finset.mem_union_left _ h)
    have haU : a ∉ (pre.map Prod.snd).toFinset := by
      rw [List.mem_toFinset, List.mem_map]
      rintro ⟨c, hc, rfl⟩
      exact hP₁.seen c hc (by rw [hks]; exact Finset.mem_union_left _ (Finset.mem_union_right _ haB))
    exact (Finset.mem_union.1 (FMap.dom_subset_of_supports
      (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.2.2) (hz's π hπ)) hm)).elim haD haU
  have hPool₁ := pool_after (T'' := T'') hPool hCnd hfn hEs hkp hkpr hkpk
  have hTbl₁ := tbl_after hTbl hCnd hEs hE2 (by rw [hkp]) hkpr hkpk
  have hPc₁ : ∀ b ∈ gh.Pc, T'.lk.val b = σ.lk.val b ∧ T'.th.val b = σ.th.val b := by
    intro b hb
    have hne : b ≠ (Lbl.ent lb) := fun e => hnPc (e ▸ hb)
    exact ⟨hEs.frame_ent'.1 b (Or.inl hne), hEs.frame_ent'.2 b (Or.inl hne)⟩
  have hBs : B ⊆ x₁.seen := by
    rw [hks]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact back_env_E_fin H hbs hbs₁ hP hP₁ hPool hTbl hLib hD' hFT hInv hInv₁ hyD hfit hB hout hzD hNs hBs
    hmv (hnw lb rfl) hmok hbj hpool hfp hC hCs hX hE2 hfk hnewT hnewσ hPool₁ hTbl₁ hPc₁

private theorem back_env_E_env (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hl : LRel NoRes l l₀)
    (hmv : E.move y.env.env B N l₀ acc x₁.env.env)
    (hnw : ∀ l', l₀ = .node l' → Disjoint l'.new (y.env.pool.pool.dom ∪ y.env.pool.out.dom))
    (hmok : MvOk sem (E.part y.env.env) l₀ (E.part x₁.env.env))
    (hbj : BigJoin (y.env.pool.part (E.part x₁.env.env)) y.env.pool.slots x₁.env.prod)
    (hpool : x₁.env.pool = y.env.pool)
    (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N l acc σ₁ g₁ x₁ := by
  cases hl with
  | quiet =>
    obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩ := hkeep
    exact back_env_E_quiet H rfl hmv hmok hbj hpool hfp hok hprod ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩ hzD hg
  | node lb =>
    exact back_env_E_node H rfl rfl hmv hnw hmok hbj hpool hfp hnew hok hprod hkeep hzD hg hstp
  | cont t p o h => exact absurd h id

theorem proof_back_env_E (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hl : LRel NoRes l l₀)
    (hE : BsEnv sem E (y.env.pool, y.env.prod, y.env.env) B N l₀ acc
      (x₁.env.pool, x₁.env.prod, x₁.env.env))
    (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N l acc σ₁ g₁ x₁ := by
  generalize hs : (y.env.pool, y.env.prod, y.env.env) = s at hE
  generalize hs₁ : (x₁.env.pool, x₁.env.prod, x₁.env.env) = s₁ at hE
  cases hE with
  | env hmv hnw hmok hbj =>
    simp only [Prod.mk.injEq] at hs hs₁
    obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨e1, e2, e3⟩ := hs₁
    rw [← e3] at hmv hmok hbj
    rw [← e2] at hbj
    exact back_env_E_env H hl hmv hnw hmok hbj e1 hfp hnew hok hprod hkeep hzD hg hstp
  | take hmv hout hr hj hbj =>
    simp only [Prod.mk.injEq] at hs hs₁
    obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨e1, e2, e3⟩ := hs₁
    obtain rfl : l = .quiet := by cases hl; rfl
    rw [← e3] at hmv hj hbj
    rw [← e1] at hbj
    exact back_env_E_take H rfl hmv hout hr hj e1 e2 hfp hprod hkeep hzD hg

end

end SSA.V6807f849.SC.Pool
