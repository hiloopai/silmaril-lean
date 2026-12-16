module

public import Silmaril.Proofs.SSA.ThreadLaws.PrivateMoves

/-! Ordinary thread nodes. The resource argument adapts Neel Krishnaswami’s Step.unframe
(lean/SSA/Thread/PoolUnframe.lean at 80df7eaef18731316a51ccf036a32b6eb662b033).
Here two different frames can complete the worker to the same resource. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {Q : Fml} {c : Option (Tree (thrSigF 𝔸 Fml S).R X)}
  {d e : Tree (thrSigF 𝔸 Fml S).R X} {pc pp p g z : Part 𝔸 W Fml}
  {s : 𝔸} {B N : Finset 𝔸}
local notation "PoolCfg" => Cfg 𝔸 S W Fml X
local notation "SlotValue" => Option (Fml × ThrE (Part 𝔸 W Fml))
local notation "U" => sys M sem E
local notation "Label" => Lbl 𝔸 W Fml
local notation "Table" => Tbl 𝔸 W Fml

/-- Result, footprint and table operation of a thread node other than fork or stop. -/
inductive Plain : (k : ThrKind) → ThrKind.ArgF 𝔸 Fml k → ThrKind.Ret 𝔸 k →
    Finset 𝔸 → Finset 𝔸 → Label → Prop
  | join (a : 𝔸) (r : Resource) : Plain .join a .unit ∅ (supp r) (.join a r)
  | detach (a : 𝔸) : Plain .detach a .unit ∅ ∅ (.detach a)
  | newlock (a : 𝔸) (R : Fml) (r : Resource) : Plain .newlock R a {a} {a} (.newlock a R r)
  | acquire (a : 𝔸) (r : Resource) : Plain .acquire a .unit ∅ (supp r) (.acquire a r)
  | release (a : 𝔸) (r : Resource) : Plain .release a .unit ∅ ∅ (.release a r)
  | destroy (a : 𝔸) (r : Resource) : Plain .destroy a .unit ∅ (supp r) (.destroy a r)

variable {k : ThrKind} {x : ThrKind.ArgF 𝔸 Fml k} {b : ThrKind.Ret 𝔸 k}
  {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
  {l : Lbl 𝔸 W Fml} {T T' : Tbl 𝔸 W Fml} {p' f pf pf' : Part 𝔸 W Fml}

noncomputable abbrev thr (k : ThrKind) (x : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Thread) : Thread := Tree.node ⟨.inr k, x⟩ κ

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem plain_inv (hs : Step M sem σ g s B N τ) (ht : σ.pool.val s = some (thr k x κ, p))
    (hf : k ≠ .fork) (hn : k ≠ .stop) :
    ∃ b l p' T', Plain k x b B N l ∧ TAct sem σ.toTbl p l T' p' ∧
      τ = (σ.withTbl T').setThr s (κ b) p' := by
  cases k with
  | stop => exact (hn rfl).elim
  | fork => exact (hf rfl).elim
  | join =>
    obtain ⟨_, _, _, rfl, rfl, ha, he⟩ := hs.join_inv ht
    exact ⟨_, _, _, _, .join _ _, ha, he⟩
  | detach =>
    obtain ⟨_, _, rfl, rfl, ha, he⟩ := hs.detach_inv ht
    exact ⟨_, _, _, _, .detach _, ha, he⟩
  | newlock =>
    obtain ⟨_, _, _, _, rfl, rfl, ha, he⟩ := hs.newlock_inv ht
    exact ⟨_, _, _, _, .newlock _ _ _, ha, he⟩
  | acquire =>
    obtain ⟨_, _, _, rfl, rfl, ha, he⟩ := hs.acquire_inv ht
    exact ⟨_, _, _, _, .acquire _ _, ha, he⟩
  | release =>
    obtain ⟨_, _, _, rfl, rfl, ha, he⟩ := hs.release_inv ht
    exact ⟨_, _, _, _, .release _ _, ha, he⟩
  | destroy =>
    obtain ⟨_, _, _, rfl, rfl, ha, he⟩ := hs.destroy_inv ht
    exact ⟨_, _, _, _, .destroy _ _, ha, he⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Plain.step (h : Plain k x b B N l) (ht : σ.pool.val s = some (thr k x κ, p))
    (ha : TAct sem σ.toTbl p l T' p') :
    Step M sem σ g s B N ((σ.withTbl T').setThr s (κ b) p') := by
  cases h with
  | join => exact .join ht ha
  | detach => exact .detach ht ha
  | newlock => exact .newlock ht ha
  | acquire => exact .acquire ht ha
  | release => exact .release ht ha
  | destroy => exact .destroy ht ha

theorem Plain.away (h : Plain k x b B N l) (hk : Known E (D.erase a) σ q)
    (ht : σ.pool.val t = some (thr k x κ, p)) : l.thrOf ≠ some a := by
  have hh := Tree.supports_node_arg (Cfg.supports_thr hk.pool ht).2.1
  cases h with
  | join b _ | detach b =>
    intro he
    have he' : b = a := Option.some.inj he
    have hb := supp_subset (show Supports (↑(D.erase a) : Set 𝔸) b from hh)
    simp [he', supp_name] at hb
  | newlock | acquire | release | destroy => simp [Lbl.thrOf]

theorem Plain.unframe {Qr : Finset 𝔸 → Set (X × Resource)} {Sp : Finset 𝔸 → Set Resource}
    (h : Plain k x b B N l) (ht : T.Good sem) (hs : M.SafeD sem Qr Sp D (thr k x κ) p)
    (hpf : Join p f pf) (hact : TAct sem T pf l T' pf') :
    ∃ p', TAct sem T p l T' p' ∧ Join p' f pf' := by
  cases h with
  | join a pq =>
    obtain ⟨Qj, p₀f, hj, ha, hj', rfl⟩ := hact.join_inv
    obtain ⟨Qf, p₀, hj₀, _⟩ := hs.unfold.join a κ rfl
    obtain rfl : Qj = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans
        (hdl_sub (Sub.trans (Sub.of_join_right hj₀) (Sub.of_join_left hpf)))))
    obtain ⟨x, hx, hxh⟩ := join_xchg hj₀ hpf
    obtain rfl : p₀f = x := join_cancel hj hxh
    obtain ⟨y, hy, hyf⟩ := join_xchg hx hj'
    exact ⟨y, .join a Qj pq hj₀ ha hy, hyf⟩
  | detach a =>
    obtain ⟨Qj, e, hj, hQ, ha, he, rfl⟩ := hact.detach_inv
    obtain ⟨Qf, p₀, hj₀, _, _⟩ := hs.unfold.detach a κ rfl
    obtain rfl : Qj = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans
        (hdl_sub (Sub.trans (Sub.of_join_right hj₀) (Sub.of_join_left hpf)))))
    obtain ⟨x, hx, hxh⟩ := join_xchg hj₀ hpf
    obtain rfl : pf' = x := join_cancel hj hxh
    exact ⟨p₀, .detach a Qj e hj₀ hQ ha he, hx⟩
  | newlock ℓ R r =>
    obtain ⟨p₀f, hP, hl, hr, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨-, pR', p₀, hr', hj₀, _⟩ := hs.unfold.newlock R κ rfl
    obtain rfl : r = pR' := hP _ _ _ hr hr' (Sub.of_join_left hj)
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hpf))
    obtain ⟨x, hx, hrx⟩ := join_assoc hj₀ hpf
    obtain rfl : p₀f = x := join_cancel (join_comm hj) (join_comm hrx)
    obtain ⟨y, hy, hyf⟩ := join_xchg hx hj'
    exact ⟨y, .newlock ℓ R r hP hl hr hj₀ hy, hyf⟩
  | acquire ℓ r =>
    obtain ⟨cl, p₀f, p₁f, hh, hj, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨cl', p₀, hh', hj₀, _⟩ := hs.unfold.acquire ℓ κ rfl
    obtain ⟨x, hx, hxc⟩ := join_xchg hj₀ hpf
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hj)
    have hch : cz.held = false := cell_plain_of_set hj hj₁ hcz hh
    obtain rfl := join_func hj₁ (cell_flip_part hj hcz (hh.trans hch.symm) true)
    have hxc' := cell_flip_part hxc hcz (hh'.trans hch.symm) true
    obtain ⟨p₁, hp₁, hp₁f⟩ := join_xchg hx hxc'
    obtain ⟨y, hy, hyf⟩ := join_xchg hp₁f hj'
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hcz).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hxc) hcz).1
    rw [hfml] at hl
    rw [hfml]
    exact ⟨y, .acquire ℓ cl' r hh' hj₀ hl hp₁ hy, hyf⟩
  | release ℓ r =>
    obtain ⟨cl, p₀f, p₁f, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cl', q₀, pR', q₁, hh', hjq, hr', hjq₀, _⟩ := hs.unfold.release ℓ κ rfl
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hj)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hcz).1.symm.trans
        (cell_sub_fml (Sub.trans (Sub.of_join_right hjq) (Sub.of_join_left hpf)) hcz).1
    have hP : Precise sem cl.fml := ht.precise ℓ _ hl
    obtain rfl : r = pR' := hP _ _ _ hr (hfml ▸ hr')
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
      (Sub.trans (Sub.trans (Sub.of_join_left hjq₀) (Sub.of_join_left hjq))
        (Sub.of_join_left hpf))
    obtain ⟨yf, hyf, hryf⟩ := join_assoc hj₀ hj
    obtain ⟨yp, hyp, hryp⟩ := join_assoc hjq₀ hjq
    obtain ⟨w, hw, hrw⟩ := join_assoc hryp hpf
    obtain rfl : yf = w := join_cancel (join_comm hryf) (join_comm hrw)
    obtain ⟨x', hx', hx'c⟩ := join_xchg hyp hw
    obtain ⟨cx, hcx, -⟩ := cell_sub (Sub.of_join_right hyf)
    have hcxh : cx.held = true := (cell_sub_fml (Sub.of_join_right hyf) hcx).2 hh
    obtain rfl := join_func hj' (cell_flip_part hyf hcx (hh.trans hcxh.symm) false)
    have hx'c' := cell_flip_part hx'c hcx (hh'.trans hcxh.symm) false
    obtain ⟨y, hy, hyff⟩ := join_xchg hx' hx'c'
    rw [hfml] at hl
    rw [hfml]
    exact ⟨y, .release ℓ cl' r hh' hjq hl hr' hjq₀ hy, hyff⟩
  | destroy ℓ r =>
    obtain ⟨R, p₀f, hj, hl, hj', rfl⟩ := hact.destroy_inv
    obtain ⟨Rf, p₀, hj₀, _⟩ := hs.unfold.destroy ℓ κ rfl
    obtain rfl : R = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans
        (cell_full_sub (Sub.trans (Sub.of_join_right hj₀) (Sub.of_join_left hpf)))))
    obtain ⟨x, hx, hxc⟩ := join_xchg hj₀ hpf
    obtain rfl : p₀f = x := join_cancel hj hxc
    obtain ⟨y, hy, hyf⟩ := join_xchg hx hj'
    exact ⟨y, .destroy ℓ R r hj₀ hl hy, hyf⟩

end SSA.Pool.ThreadLaws
