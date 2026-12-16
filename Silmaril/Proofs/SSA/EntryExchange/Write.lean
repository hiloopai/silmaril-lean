module

public import Silmaril.SSA.EntryExchange.Defs
public import Silmaril.SSA.HeapTypicality.Blocks.Thms

/-! Observe the image of the argument and word, then overwrite only that word. -/

@[expose] public noncomputable section
namespace SSA.EntryExchange.Proofs

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B C : sig.Ty}

local notation "I" => model N
local notation "E" => HeapTypicality.effects N
local notation "D" => Der (specs N) (HeapTypicality.effects N)
abbrev Loc : sig.Ty := .base .loc
abbrev Word : sig.Ty := .base .val
abbrev Bundle (B : sig.Ty) : sig.Ty := .prod B Word

def put (s : Var Γ Loc) : RTm I (Bundle B :: Γ) (.arr B) .reg :=
  .letpair (.var .z) (.op .write (.pair (.var (.s (.s (.s s)))) (.var .z))
    (.app .stoup (.var (.s (.s .z)))))

def foot (e : Exchange N Γ A B) : Assn I (Bundle B :: A :: Γ) where
  sat δ := {p | ∃ v, e.graph δ.1.1 (δ.1.2, v) δ.2 ∧ p = Heap.single (e.address δ.1.1) v}
  smul_mem := by
    rintro π ⟨⟨γ, x⟩, y⟩ _ ⟨v, g, rfl⟩
    refine ⟨π • v, e.equivariant π _ _ _ g, ?_⟩
    change π • Heap.single (e.address γ) v = Heap.single (e.address (π • γ)) (π • v)
    rw [Heap.smul_single, Exchange.address, Exchange.address, Model.val_smul]; rfl

def run (e : Exchange N Γ A B) : RTm I Γ (.arr B) (.lab (.arr A)) :=
  .lam (.observe (Bundle B) (foot e) (put (.s e.slot)))

omit [Infinite N] in
private theorem value_eq {k : N} {a b : Val N} {f g w : Heap N}
    (j : Join (Heap.single k a) f w) (h : Join (Heap.single k b) g w) : a = b :=
  Option.some.inj ((Heap.join_val j (single_val_self _ _)).symm.trans (Heap.join_val h (single_val_self _ _)))

theorem reverse (e : Exchange N Γ A B) {γ x w y w'} (h : e.Moves γ x w y w') :
    e.inverse.Moves γ y w' x w := by
  obtain ⟨a, b, f, g, j, h⟩ := h
  exact ⟨b, a, f, g, h, j⟩

theorem deterministic (e : Exchange N Γ A B) {γ x w y w' z u}
    (h : e.Moves γ x w y w') (r : e.Moves γ x w z u) : y = z ∧ w' = u := by
  obtain ⟨a, b, f, g, j, h⟩ := h
  obtain ⟨a', b', f', g', j', h'⟩ := r
  obtain rfl := value_eq j j'
  obtain rfl := join_cancel (join_comm j) (join_comm j')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.forward g g')
  exact ⟨rfl, join_func h h'⟩

private theorem unique (e : Exchange N Γ A B) (δ : (model N).env (A :: Γ)) :
    ((foot e).fam δ).Functional := by
  rintro _ _ _ _ _ _ _ j h ⟨v, g, rfl⟩ ⟨v', g', rfl⟩
  obtain rfl := value_eq (join_comm j) (join_comm h)
  exact e.forward g g'

/-- Permitted remainders after replacing the observed word. -/
def rest (s : Var Γ Loc) (Q : Assn I (B :: Γ)) : Assn I (Bundle B :: Γ) where
  sat δ := {f | ∃ w, Join (Heap.single (𝔸 := N) ((model N).val (.var s) δ.1) δ.2.2) f w ∧
    w ∈ Q.sat (δ.1, δ.2.1)}
  smul_mem := by
    rintro π ⟨γ, y, b⟩ f ⟨w, j, hw⟩
    refine ⟨π • w, ?_, Q.smul_mem π (γ, y) w hw⟩
    change Join (Heap.single (𝔸 := N) ((model N).val (.var s) (π • γ)) (π • b)) (π • f) (π • w)
    rw [Model.val_smul]
    simpa only [Heap.smul_single] using! NomSepAlg.join_smul π j

def shift (Q : Assn I (B :: Γ)) (A : sig.Ty) : Assn I (B :: A :: Γ) :=
  Q.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)

private theorem write (s : Var Γ Loc) (Q : Assn I (B :: Γ)) :
    D (.reg .tot (LTyR.arr B Q .detNb).wk (put s)
      ((ptAny (.var (.s s))).star (rest s Q)) Fx.detNb) := by
  let L := LTyR.arr B Q .detNb
  let v : Tm sig .pure (Word :: B :: Bundle B :: Γ) (.prod Loc Word) :=
    .pair (.var (.s (.s (.s s)))) (.var .z)
  let F := ((rest s Q).wk.wk.and (Assn.pairTop (.var .z)))
  have a : D (.reg .tot L.wk.wk.wk (.op .write v (.app .stoup (.var (.s (.s .z)))))
      ((((specs N).sp .write).preAt v .unit).star F) (Fx.detNb.both .detNb)) := by
    refine .op (f := SEOp.write) (𝓔 := E) (ε := Fx.detNb) v .unit
      (.conseq (.app (𝓔 := E) (ε := Fx.detNb) .stoup (.var (.s (.s .z))) (Fx.le_refl _)) ?_)
    rw [write_postAt]
    rintro ⟨⟨⟨⟨γ, yy⟩, y⟩, b⟩, q⟩ w ⟨p, f, hp, ⟨⟨u, hu, mem⟩, h⟩, j⟩
    change (model N).val (.var .z) (γ, yy) = (y, b) at h
    rw [Std.val_var_z] at h
    change yy = (y, b) at h
    subst yy
    change p ∈ (pt (Γ := Word :: B :: Bundle B :: Γ) (.var (.s (.s (.s s)))) (.var .z)).sat (((γ, (y, b)), y), b) at hp
    rw [mem_pt, Std.val_var_s, Std.val_var_s, Std.val_var_s, Std.val_var_z] at hp
    subst p
    change w ∈ Q.sat (γ, (model N).val (Γ := .unit :: Word :: B :: Bundle B :: Γ) (.var (.s (.s .z))) ((((γ, (y, b)), y), b), q))
    rw [Std.val_var_s, Std.val_var_s, Std.val_var_z, join_func j hu]
    exact mem
  rw [write_preAt] at a
  refine Der.letpair (𝓔 := E) (ε := Fx.detNb) (.conseq
    (.subEffectReg a ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩) ?_)
  rintro ⟨⟨δ, y⟩, b⟩ w ⟨⟨p, f, hp, h, j⟩, g⟩
  refine ⟨p, f, ?_, ⟨h, g⟩, j⟩
  rw [mem_ptAny, Std.val_var_s, Std.val_var_s]
  exact hp

private theorem observe (s : Var Γ Loc) (Q : Assn I (B :: Γ)) (R : Assn I (Bundle B :: Γ))
    (funct : ∀ γ, (R.fam γ).Functional) (slot : R.Entails (ptAny (.var (.s s)))) :
    D (.reg .tot (.arr B Q .detNb) (.observe (Bundle B) R (put s))
      (R.star (rest s Q)).ex Fx.detNb) := by
  let U := shift R (Bundle B)
  let L := LTyR.arr B Q .detNb
  let F := rest s Q
  have a : D (.reg .tot L.wk (.observe (Bundle B) U (put (.s s)))
      ((U.subst (.var .z)).star F) (Fx.one.both .detNb)) := by
    refine .observe (𝓔 := E) (ε := Fx.detNb) (.var .z) (fun δ => funct δ.1)
      (.conseq (write (.s s) (shift Q (Bundle B))) ?_)
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨⟨p, f, hp, hf, j⟩, eq⟩
    change y = (model N).val (Γ := Bundle B :: Γ) (.var .z) (γ, x) at eq
    rw [Std.val_var_z] at eq
    change y = x at eq
    subst y
    change p ∈ R.sat (γ, (model N).val (Γ := Bundle B :: Γ) (.var .z) (γ, x)) at hp
    rw [Std.val_var_z] at hp
    refine ⟨p, f, ?_, ?_, j⟩
    · rw [mem_ptAny, Std.val_var_s]
      exact slot _ hp
    · change ∃ u, Join (Heap.single (𝔸 := N) ((model N).val (Γ := Bundle B :: Γ) (.var (.s s)) (γ, x))
        x.2) f u ∧ u ∈ Q.sat (γ, x.1)
      rw [Std.val_var_s]
      exact hf
  have hu : U.subst (.var .z) = R := by
    apply Assn.ext
    intro δ
    change R.sat (δ.1, (model N).val (.var .z) δ) = R.sat δ
    rw [Std.val_var_z]
  rw [hu] at a
  apply Der.exReg (A := Bundle B) (𝓔 := E) (ε := Fx.detNb)
  have hr : R.ren (Ren.wk (A := Bundle B)).lift = U := by
    apply Assn.ext
    rintro ⟨⟨γ, x⟩, y⟩
    change R.sat ((model N).renEnv Ren.wk.lift ((γ, x), y)) = _
    rw [Model.renEnv_lift, Model.renEnv_wk]; rfl
  simp only [RTm.wk, RTm.ren, hr]
  exact .subEffectReg a ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

/-- Any postcondition covering one legal change on every input suffices. -/
theorem typed (e : Exchange N Γ A B) {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)}
    (h : ∀ γ x w, w ∈ P.sat (γ, x) → ∃ y u, e.Moves γ x w y u ∧ u ∈ Q.sat (γ, y)) :
    D (.lab .tot (.arr B Q .detNb) (run e) (.arr A P .detNb)) := by
  have owns : (foot e).Entails (ptAny (.var (.s (.s e.slot)))) := by
    rintro ⟨⟨γ, x⟩, y⟩ _ ⟨v, _, rfl⟩
    rw [mem_ptAny, Std.val_var_s, Std.val_var_s]
    exact ⟨v, rfl⟩
  refine Der.lam (𝓔 := E) (ε := Fx.detNb)
    (Der.conseq (observe (.s e.slot) (shift Q A) (foot e) (unique e) owns) ?_)
  rintro ⟨γ, x⟩ w hp
  obtain ⟨y, u, ⟨a, b, f, g, j, i⟩, hy⟩ := h γ x w hp
  refine ⟨(y, b), _, f, ⟨a, g, rfl⟩, ?_, j⟩
  change ∃ v, Join (Heap.single (𝔸 := N) ((model N).val (Γ := A :: Γ) (.var (.s e.slot)) (γ, x))
    b) f v ∧ v ∈ Q.sat (γ, y)
  rw [Std.val_var_s]
  exact ⟨u, i, hy⟩

theorem run_wk (e : Exchange N Γ A B) : (run e).wk (A := C) = run (e.lift C) := by
  have hr : (foot e).ren (Ren.wk (A := C)).lift.lift = foot (e.lift C) := by
    apply Assn.ext
    rintro ⟨⟨⟨γ, z⟩, x⟩, y⟩
    change (foot e).sat ((model N).renEnv Ren.wk.lift.lift (((γ, z), x), y)) = _
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
    simp only [foot, Exchange.address, Exchange.lift, Std.val_var_s]
  simp only [run, RTm.wk, RTm.ren, hr]; rfl

end SSA.EntryExchange.Proofs
