module

public import Silmaril.SSA.BaseInsertion.Signature.Weakening.Defs
public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Reserve

/-! # Exact and imprecise contracts for two real producers

New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section
namespace SSA.BaseInsertion.Signature.Weakening.Proofs
open Ref Nom SepAlg Conservativity.Sequential
open Signature.Proofs (val_ptr withReserve)
open scoped Pointwise
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "Md" => model N
local notation "Ef" => effects N

variable (sp : Spec (Std.model N) .alloc)

private theorem combine : (Fx.detNb.both .detNb).le .detNb :=
  ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

private theorem release (x : Var Γ loc) {L : LTyR Md Γ (.arr value)}
    {r : RTm Md (.unit :: Γ) (.arr value) .reg} {P : Assn Md Γ} (F : Assn Md Γ)
    (d : Der (withReserve sp) Ef (.reg .tot L.wk r F.wk Fx.detNb))
    (h : ∀ γ w, w ∈ P.sat γ → ∃ v, w = Heap.single ((Md).var x γ) v ∧ emp ∈ F.sat γ) :
    Der (withReserve sp) Ef (.reg .tot L (.op (.builtin .free) (.var x) r) P Fx.detNb) := by
  refine .subEffectReg (.conseq (.op (𝓔 := Ef) (Sg := withReserve sp) (f := .builtin .free)
    (ε := Fx.detNb) (F := F) (.var x) .unit (.conseq d ?_)) ?_) combine
  · rintro δ w ⟨_, q, rfl, hq, j⟩
    rwa [join_func j (join_comm (join_emp q))]
  · intro γ w u
    obtain ⟨v, p, f⟩ := h γ w u
    refine ⟨w, emp, ⟨v, ?_⟩, f, join_emp w⟩
    simpa only [Model.val_var] using p

private theorem load (x : Var Γ loc) (P : Assn Md Γ) (Q : Assn Md (value :: Γ))
    (ok : ∀ γ w, w ∈ P.sat γ → ∃ v, w = Heap.single ((Md).var x γ) v ∧ emp ∈ Q.sat (γ, v)) :
    Der (withReserve sp) Ef (.reg .tot (.arr value Q .one) (embed Md (loadFree x)) P Fx.detNb) := by
  let H : Assn Md (value :: Γ) := .and .emp Q
  let T := (pt (N := N) (.var (.s x)) (.var .z)).star H
  refine .conseq (.exReg (𝓔 := Ef) (A := value) (P := T) ?_) ?_
  · change Der (withReserve sp) Ef (.reg .tot _ (embed Md (loadFree (.s x))) T Fx.detNb)
    have bound : (Fx.one.both .detNb).le .detNb :=
      ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
    refine .subEffectReg (.op (Sg := withReserve sp) (𝓔 := Ef) (f := .builtin .read)
      (ε := Fx.detNb) (F := H) (.var (.s x)) (.var .z) ?_) bound
    let U : Assn Md (value :: value :: Γ) := .and .emp (Q.ren Ren.wk.lift)
    refine release sp (.s (.s x)) U (.conseq (.app .stoup (.var (.s .z)) (Fx.one_le _)) ?_) ?_
    · rintro ⟨⟨⟨γ, b⟩, a⟩, _⟩ w ⟨_, h⟩
      change w ∈ Q.sat ((Md).renEnv Ren.wk.lift ((γ, b), a)) at h
      rw [Model.renEnv_lift, Model.renEnv_wk] at h
      change w ∈ Q.sat (γ, (Md).val (Γ := .unit :: value :: value :: Γ) (.var (.s .z)) (((γ, b), a), ()))
      simpa only [Model.val_var, Model.var] using h
    · rintro ⟨⟨γ, b⟩, a⟩ w ⟨p, _, ⟨he, hp⟩, ⟨rfl, hq⟩, j⟩
      rw [join_func j (join_emp p)]
      change (Md).ty value at b
      change a = (Md).val (Γ := value :: Γ) (.var .z) (γ, b) at he
      change p = Heap.single ((Md).val (Γ := value :: Γ) (.var (.s x)) (γ, b)) ((Md).val (Γ := value :: Γ) (.var .z) (γ, b)) at hp
      simp only [Model.val_var, Model.var] at he hp
      subst a
      refine ⟨b, hp, rfl, ?_⟩
      change emp ∈ Q.sat ((Md).renEnv Ren.wk.lift ((γ, b), b))
      rwa [Model.renEnv_lift, Model.renEnv_wk]
  · intro γ w u
    obtain ⟨v, hp, hv⟩ := ok γ w u
    refine ⟨v, w, emp, ?_, ⟨rfl, hv⟩, join_emp _⟩
    change w = Heap.single ((Md).val (Γ := value :: Γ) (.var (.s x)) (γ, v)) ((Md).val (Γ := value :: Γ) (.var .z) (γ, v))
    simpa only [Model.val_var, Model.var] using hp

private abbrev fresh : Assn Md (loc :: Γ) := .and .emp .fresh

abbrev start (r : RTm Md (.unit :: loc :: Γ) (.arr value) .reg) : RTm Md Γ (.arr value) .reg :=
  .op (.builtin .alloc) (.pop (S := sig) (Std.SPOp.num 0) .unit) (.op (.builtin .free) (.var .z) r)

private theorem start_type {Q : Assn Md (value :: Γ)} {r : RTm Md (.unit :: loc :: Γ) (.arr value) .reg}
    (d : Der (withReserve sp) Ef (.reg .tot (LTyR.arr value Q .one).wk.wk r fresh.wk Fx.detNb)) :
    Der (withReserve sp) Ef (.reg .tot (.arr value Q .one) (start r) .emp Fx.detNb) := by
  refine .subEffectReg (.conseq (.opFresh (𝓔 := Ef) (Sg := withReserve sp) (f := .builtin .alloc)
    (F := .emp) (ε := Fx.detNb) _ .unit rfl (release sp .z fresh d ?_)) ?_) combine
  · rintro ⟨γ, a⟩ w ⟨⟨p, _, hp, rfl, j⟩, hf⟩
    rw [join_func j (join_emp p)]
    exact ⟨_, hp, rfl, hf⟩
  · exact fun _ w e => ⟨emp, w, rfl, e, join_comm (join_emp w)⟩

theorem direct_type (Q : Assn Md (value :: Γ))
    (ok : ∀ γ (a : N), a ∉ supp γ → emp ∈ Q.sat (γ, .name a)) :
    Der (withReserve sp) Ef (.reg .tot (.arr value Q .one) (embed Md direct) .emp Fx.detNb) := by
  apply start_type sp
  refine .conseq (.app .stoup (ptr (.s .z)) (Fx.one_le _)) ?_
  rintro ⟨⟨γ, a⟩, u⟩ _ ⟨rfl, h⟩
  change emp ∈ Q.sat (γ, (Md).val (ptr (Γ := .unit :: loc :: Γ) (.s .z)) ((γ, a), u))
  rw [val_ptr]
  exact ok γ a (Finset.disjoint_left.mp h (by rw [supp_name]; simp))

abbrev copy (x : Var (.unit :: loc :: Γ) loc) : RTm Md Γ (.arr value) .reg :=
  start (.op .reserve (ptr x) (embed Md (loadFree .z)))

theorem copy_type (Q : Assn Md (value :: Γ)) (x : Var (.unit :: loc :: Γ) loc)
    (e : Tm sig .pure (.unit :: loc :: Γ) sp.G)
    (pre : ∀ γ, emp ∈ sp.pre ((Md).val (ptr x) γ) ((Md).val e γ))
    (ok : ∀ γ (a b : N) w, a ∉ supp γ →
      w ∈ sp.post ((Md).val (ptr x) ((γ, a), ())) ((Md).val e ((γ, a), ())) b →
      ∃ c, w = Heap.single b c ∧ emp ∈ Q.sat (γ, c)) :
    Der (withReserve sp) Ef (.reg .tot (.arr value Q .one) (copy x) .emp Fx.detNb) := by
  apply start_type sp
  refine .subEffectReg (.conseq (.op (Sg := withReserve sp) (𝓔 := Ef) (f := .reserve)
    (F := fresh.wk) (ε := Fx.detNb) (ptr x) e (load sp .z _ _ ?_)) ?_) combine
  · rintro ⟨⟨⟨γ, a⟩, u⟩, b⟩ w ⟨p, _, hp, ⟨rfl, hf⟩, j⟩
    rw [join_func j (join_emp p)]
    exact ok γ a b p (Finset.disjoint_left.mp hf (by rw [supp_name]; simp)) hp
  · exact fun γ w h => ⟨emp, w, pre γ, h, join_comm (join_emp w)⟩

theorem weak_sg : withReserve (N := N) BaseStructure.Weakening.alloc = specs N := rfl

theorem exact_sg : withReserve (N := N) Std.allocSpec = exactSpecs N := by
  dsimp only [withReserve, exactSpecs]
  congr 1
  funext f
  cases f <;> rfl

private theorem private_mem (γ : (Md).env Γ) (a : N) (h : a ∉ supp γ) :
    emp ∈ (privateReturn N).sat (γ, .name a) := by
  refine ⟨a, ⟨?_, rfl⟩, ?_⟩
  · rw [Model.renEnv_swap]
    change Val.name a = (Md).val (Γ := loc :: Γ) (ptr .z) (γ, a)
    rw [val_ptr]; rfl
  · change Disjoint (supp (𝔸 := N) a) (supp γ)
    rwa [supp_name, Finset.disjoint_singleton_left]

theorem direct_fresh :
    Der (withReserve sp) Ef (.reg (Γ := Γ) .tot (.arr value (privateReturn N) .one)
      (embed Md direct) .emp Fx.detNb) :=
  direct_type sp _ private_mem

theorem indirect_closed :
    Der (withReserve BaseStructure.Weakening.alloc) Ef (.reg (Γ := []) .tot (.arr value (privateReturn N) .one)
      (embed Md indirect) .emp Fx.detNb) := by
  apply copy_type BaseStructure.Weakening.alloc _ (.s .z) .unit (fun _ => rfl)
  rintro γ a b w h (hp | ⟨c, hc⟩)
  · rw [val_ptr] at hp
    exact ⟨.name a, hp, private_mem γ a h⟩
  · exact ⟨.name c, hc, private_mem γ c (by rw [Signature.Proofs.empty_support]; simp)⟩

theorem indirect_exact :
    Der (withReserve Std.allocSpec) Ef (.reg (Γ := Γ) .tot (.arr value (privateReturn N) .one)
      (embed Md indirect) .emp Fx.detNb) := by
  apply copy_type Std.allocSpec _ (.s .z) .unit (fun _ => rfl)
  intro γ a b w h hp
  rw [val_ptr] at hp
  exact ⟨.name a, hp, private_mem γ a h⟩

end SSA.BaseInsertion.Signature.Weakening.Proofs
