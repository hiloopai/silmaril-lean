module

public import Silmaril.SSA.RepresentationHavoc.Cache.Defs
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

public section

namespace SSA.Ref.RepresentationHavoc.Cache.Proofs

open SSA.Std Nom SepAlg
open scoped Pointwise
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

theorem layout_precise (c : Loc Γ) : Precise (layout (𝔸 := 𝔸) c) := by
  intro γ x
  exact ptAnyF_determinate ((model 𝔸).val c γ)

private theorem load_den (l : Loc Γ) (γ : (model 𝔸).env Γ) :
    (load l).den γ = (model 𝔸).act SEOp.read ((model 𝔸).val l γ) := by
  change Tree.bind _ (fun a => Tree.ret ((model 𝔸).val (.var .z) (γ, a))) = _
  simp only [Model.val_var, Model.var, Tree.bind_ret]

private theorem refresh_den (c : Loc Γ) (γ : (model 𝔸).env Γ) (x : Val 𝔸) :
    (refresh c).den γ x =
      Tree.bind ((model 𝔸).act SEOp.write ((model 𝔸).val c γ, x)) (fun _ => Tree.ret x) := by
  change Tree.bind ((model 𝔸).act SEOp.write ((model 𝔸).val (.pair c.wk (.var .z)) (γ, x)))
    (fun a => Tree.ret ((model 𝔸).val (Γ := .unit :: .base .val :: Γ) (.var (.s .z)) ((γ, x), a))) = _
  simp only [Model.val, Model.var, Tm.wk, Model.val_ren]
  rw [(model 𝔸).renEnv_wk (A := .base .val) γ x]

private theorem read_returns (l : Loc Γ) (γ : (model 𝔸).env Γ) {w : Heap 𝔸} {x : Val 𝔸}
    (hx : w.val ((model 𝔸).val l γ) = some x) : Returns (model 𝔸) ((load l).den γ) w x w := by
  rw [load_den]
  apply Machine.outIs_op
  change (mach 𝔸).step ⟨SEOp.read, (model 𝔸).val l γ⟩ w = _
  rw [SSA.Std.step_read, hx]
  rfl

private theorem refresh_returns (c : Loc Γ) (γ : (model 𝔸).env Γ) (x : Val 𝔸) {w : Heap 𝔸}
    (hc : (model 𝔸).val c γ ∈ w.dom) :
    Returns (model 𝔸) ((refresh c).den γ x) w x (w.set ((model 𝔸).val c γ) x) := by
  rw [refresh_den]
  apply (Machine.outIs_ret x _).of_out_eq
  refine Machine.out_op_bind_uniq (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) (sd := supp x)
    (a := (⟨.inl SEOp.write, ((model 𝔸).val c γ, x)⟩ :
      (ghostSig 𝔸 (asig 𝔸) (TyDen (model 𝔸).base) (Heap 𝔸)).Act))
    (x := PUnit.unit) (d := fun _ => Tree.ret x)
    (fun π hπ _ => by rw [Tree.smul_ret, smul_eq_of_fixes_supp hπ]) ?_
  change (mach 𝔸).step ⟨SEOp.write, ((model 𝔸).val c γ, x)⟩ w = _
  rw [SSA.Std.step_write, ite_eq_left hc]
  rfl

theorem source (l : Loc Γ) (v : Value Γ) :
    EqReg (publicPost (𝔸 := 𝔸) l v) (load l) (.exit v) (pt l v) := by
  have ha : AgreeReg (load (𝔸 := 𝔸) l) (.exit v) (pt l v) := by
    rintro γ h rfl f w j
    exact Machine.OutIs.out_eq (read_returns l γ (Heap.join_val j (single_val_self _ _)))
      (Machine.outIs_ret _ _)
  have ht : TypReg (publicPost (𝔸 := 𝔸) l v) (.exit v) (pt l v) := fun γ =>
    Machine.Triple.ret ((publicPost l v).supports_post γ) (fun _ h => ⟨h, rfl⟩)
  exact ⟨validReg_none_iff.mpr (fun γ => (ht γ).of_agree (ha γ).symm),
    validReg_none_iff.mpr ht, ha⟩

theorem load_tracks (l c : Loc Γ) (v : Value Γ) (γ : (model 𝔸).env Γ) :
    Tracks (model 𝔸) ((pt l v).sat γ) ((ptAny c).sat γ) ((publicPost l v).at γ)
      ((layout c).at γ) ((load l).den γ) ((load l).den γ) := by
  rintro h rfl b hb f u w j k
  have e := Heap.join_val j (single_val_self _ _)
  exact ⟨(model 𝔸).val v γ, _, b, u, w, ⟨rfl, rfl⟩, hb, j, k,
    read_returns l γ e, read_returns l γ (Heap.join_val k e)⟩

theorem refresh_tracks (l c : Loc Γ) (v : Value Γ) (γ : (model 𝔸).env Γ) (x : Val 𝔸) :
    Tracks (model 𝔸) ((publicPost l v).at γ x) ((layout c).at γ x)
      ((publicPost l v).at γ) ((layout c).at γ) (Tree.ret x) ((refresh c).den γ x) := by
  rintro h hh b ⟨y, rfl⟩ f u w j k
  obtain ⟨e, free, ew, _⟩ := of_join_single k
  have j' := Heap.join_single free x
  have upd := refresh_returns c γ x (Heap.mem_dom_of_eq_some e)
  have eq : w.set ((model 𝔸).val c γ) x = u.set ((model 𝔸).val c γ) x := by
    rw [ew, set_set]
  rw [eq] at upd
  exact ⟨x, h, _, u, _, hh, ⟨x, rfl⟩, j, j', Machine.outIs_ret _ _, upd⟩

theorem cached_implements (l c : Loc Γ) (v : Value Γ) :
    Implements (pt (𝔸 := 𝔸) l v) (ptAny c) (layout c) (load l) (cached l c) := by
  intro γ
  have hl := (load l).supports_den γ
  have tr := tracks_bind (I := model 𝔸) equivariant noInvent Heap.w1 hl hl
    (c := Tree.ret) (fun π _ y => Tree.smul_ret π y) ((refresh c).funSupports_den γ)
    (load_tracks l c v γ) (refresh_tracks l c v γ)
  rw [Tree.bind_ret] at tr
  exact tracks_simulates Heap.w1 tr

theorem direct_implements (l c : Loc Γ) (v : Value Γ) :
    Implements (pt (𝔸 := 𝔸) l v) (ptAny c) (layout c) (.exit v) (.exit v) := by
  intro γ
  apply tracks_simulates Heap.w1 (R := (publicPost l v).at γ)
  intro h hh b hb f u w j k
  exact ⟨(model 𝔸).val v γ, h, b, u, w, ⟨hh, rfl⟩, hb, j, k, Machine.outIs_ret _ _, Machine.outIs_ret _ _⟩

theorem after_havoc (l c : Loc Γ) (v : Value Γ) :
    EqReg (represented (publicPost (𝔸 := 𝔸) l v) (layout c))
      ((cached l c).ssubst (eta (layout c))) ((RTm.exit v).ssubst (eta (layout c)))
      ((pt l v).star (ptAny c)) := by
  exact regionEq (I := model 𝔸) equivariant noInvent Heap.w1 (layout_precise c) (source l v)
    (cached_implements l c v) (direct_implements l c v)

theorem stale_distinguishes (l c : Loc Γ) (v : Value Γ) (γ : (model 𝔸).env Γ)
    (distinct : (model 𝔸).val c γ ≠ (model 𝔸).val l γ) (old : Val 𝔸)
    (stale : old ≠ (model 𝔸).val v γ) :
    ¬ AgreeReg (cached (𝔸 := 𝔸) l c) (.exit v) ((pt l v).star (ptAny c)) := by
  intro ha
  let x := (model 𝔸).val v γ
  let a := (model 𝔸).val c γ
  let h := Heap.single ((model 𝔸).val l γ) x
  let w := h.set a old
  have free : a ∉ h.dom := by
    rw [Heap.single_dom, Finset.mem_singleton]
    exact distinct
  have j : Join h (Heap.single a old) w := Heap.join_single free old
  have e := ha γ w ⟨h, _, rfl, ⟨old, rfl⟩, j⟩ emp w (join_emp w)
  have hr := read_returns l γ (Heap.join_val j (single_val_self _ _))
  have hc := (of_join_single j).1
  have hw := refresh_returns c γ x (Heap.mem_dom_of_eq_some hc)
  have ho : Returns (model 𝔸) ((cached l c).den γ) w x (w.set a x) :=
    Machine.OutIs.of_out_eq hw (returns_bind (I := model 𝔸) equivariant noInvent Heap.w1
      ((load l).supports_den γ) ((refresh c).funSupports_den γ) hr)
  have ho' : Returns (model 𝔸) ((cached l c).den γ) w x w :=
    (Machine.outIs_ret x w).of_out_eq e
  have eq : Res.mk (𝔸 := 𝔸) ∅ (x, w.set a x) = Res.mk ∅ (x, w) :=
    (ho'.2.2 _).mp ((ho.2.2 _).mpr (Set.mem_singleton _))
  have same := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty eq).1
  change w.set a x = w at same
  have hnew : (w.set a x).val a = some x := by rw [Heap.set_val, ite_eq_left rfl]
  rw [same, hc] at hnew
  exact stale (Option.some.inj hnew)

theorem counterexample :
    ¬ AgreeReg (cached (𝔸 := ℕ) data slot) (.exit zero) ((pt data zero).star (ptAny slot)) := by
  apply stale_distinguishes data slot zero ((PUnit.unit, (0 : ℕ)), (1 : ℕ)) _ (.num 1)
  · simp [zero, Model.val, SSA.Std.model, SSA.Std.pop]
  · simp [data, slot, Model.val_var, Model.var]

end SSA.Ref.RepresentationHavoc.Cache.Proofs
