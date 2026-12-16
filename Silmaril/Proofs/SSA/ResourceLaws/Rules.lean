module

public import Silmaril.SSA.ResourceLaws.Exchange.Thms
public import Silmaril.SSA.LocalOutcomes.Examples.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! Neel Krishnaswami's λ_lab with assertions, base §4.8 and theory §5.4.
New proofs for the original regions and heap operations. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref Machine LocalOutcomes
open Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {Γ : Ctx S} {l : S.LTy} {f : S.EOp}
  {Q R : Assn I Γ} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W)

private theorem progress (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (hv : (Sg.sp f).Valid (Sg.fresh f)) (γ : I.env Γ) :
    ∀ p ∈ ((Sg.sp f).preAt v e).sat γ, ∃ o, I.M.ExitsTo (I.act f (I.val v γ)) p o := by
  intro p hp
  obtain ⟨O, hs, hn, _⟩ := hv _ _ p hp _ _ (join_emp p)
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.mpr hn
  exact ⟨o, exitsTo_op_iff.mpr ⟨O, hs, ho⟩⟩

private theorem op_reset (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) (γ : I.env Γ) :
    (RTm.op f v (RTm.havoc Q.wk r)).den γ =
      (I.act f (I.val v γ)).bind fun x => (I.havocT (Q.wk.fam γ)).bind fun _ => r.den (γ, x) := by
  change Tree.bind _ _ = _
  congr 1
  funext x
  exact RTm.den_havoc Q.wk r (γ, x)

include h1 in
/-- At an individual successful primitive step, I9 for this input
is equivalent to locality in the extended sequential machine. -/
theorem step_local_iff (a : I.ty (S.esrc f)) {p : W}
    {O : Set (Res 𝔸 (I.ty (S.etrg f) × W))} (st : I.mach.step ⟨f, a⟩ p = some O) :
    LocalAt I.M (I.act f a) p ↔ ∀ g w, Join p g w →
      Fits (some '' O) g ∧ ∃ O', I.mach.step ⟨f, a⟩ w = some O' ∧
        some '' O' = tensor (some '' O) g := by
  have out_step {w : W} {T : Set (Res 𝔸 (I.ty (S.etrg f) × W))}
      (s : I.mach.step ⟨f, a⟩ w = some T) :
      I.M.out (I.act f a) w = some (some '' T) :=
    out_op (M := I.M) (a := ⟨.inl f, a⟩) s
  constructor
  · intro h g w j
    obtain ⟨U, u, test⟩ := (localAt_iff_framed h1).mp h
    rw [Option.some.inj (u.symm.trans (out_step st))] at test
    obtain ⟨fit, eq⟩ := test g w j
    cases s : I.mach.step ⟨f, a⟩ w with
    | none => exact (h.safe j (faults_op_iff.mpr s)).elim
    | some T => exact ⟨fit, T, rfl, Option.some.inj ((out_step s).symm.trans eq)⟩
  · intro h
    apply (localAt_iff_framed h1).mpr
    refine ⟨_, out_step st, fun g w j => ?_⟩
    obtain ⟨fit, T, s, e⟩ := h g w j
    exact ⟨fit, (out_step s).trans (congrArg some e)⟩

/-- In a fixed frame, either endpoint triple upgrades agreement
to the full unannotated region equation. -/
theorem typed_agreement {L : LTyR I Γ l} {r s : RTm I Γ l .reg}
    (a : AgreeReg r s R) : EqReg L r s R ↔ TypReg L r R ∨ TypReg L s R := by
  rw [eqReg_iff]
  refine ⟨fun h => Or.inl h.1, ?_⟩
  rintro (h | h)
  · exact ⟨h, fun γ => (h γ).of_agree (a γ), a⟩
  · exact ⟨fun γ => (h γ).of_agree (a γ).symm, h, a⟩

include he hi h1 h2 in
/-- Havoc-past needs locality only where the given action contract applies. -/
theorem past_local (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (hl : ∀ γ, Local I.M (I.act f (I.val v γ)) (((Sg.sp f).preAt v e).sat γ))
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v (RTm.havoc Q.wk r))) (.op f v (RTm.havoc Q.wk r)) R := by
  intro γ u hu g w j
  obtain ⟨a, b, ha, _, k⟩ := h γ hu
  obtain ⟨t, _, jt⟩ := join_assoc k j
  have H := havoc_past he hi h1 h2 γ hq (supports_act v γ)
    (funSupports_cont r γ id (fun _ _ => rfl)) (((Sg.sp f).preAt v e).supports γ)
    (hl γ) (fun p hp => Or.inr (progress v e hv γ p hp))
  rw [RTm.den_havoc, op_reset]
  exact H a ha t w jt

include he hi h1 in
/-- Exchange for an individual local call reflecting compatibility. -/
theorem exchange_local (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (hn : ∀ γ, ReflectsFit I ⟨.inl f, I.val v γ⟩)
    (hl : ∀ γ, Local I.M (I.act f (I.val v γ)) (((Sg.sp f).preAt v e).sat γ))
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v r)) (.op f v (RTm.havoc Q.wk r)) R := by
  intro γ u hu g w j
  obtain ⟨a, b, ha, _, k⟩ := h γ hu
  obtain ⟨t, _, jt⟩ := join_assoc k j
  have H := havoc_exchange he hi h1 γ hq (hl γ) (hn γ)
    (progress v e hv γ) (funSupports_cont r γ id (fun _ _ => rfl))
  rw [RTm.den_havoc, op_reset]
  exact H a ha t w jt

include he hi h1 h2 in
/-- The actual havoc-past schema follows from the action's valid contract and I9. -/
theorem past_op (h9 : I9 Sg) (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v (RTm.havoc Q.wk r))) (.op f v (RTm.havoc Q.wk r)) R := by
  exact past_local he hi h1 h2 hv hq v e (fun _ => local_action h1 h9 f _ _) h r

include he hi h1 in
/-- The actual commute-havoc schema with a semantic nonfreeing premise. -/
theorem exchange_op (h9 : I9 Sg) (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (hn : ∀ γ, ReflectsFit I ⟨.inl f, I.val v γ⟩)
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v r)) (.op f v (RTm.havoc Q.wk r)) R := by
  exact exchange_local he hi h1 hv hq v e hn (fun _ => local_action h1 h9 f _ _) h r

/-- Successful standard actions other than free retain every occupied address. -/
theorem standard_domain (f : Std.SEOp) (v : (Std.model 𝔸).ty (Std.sig.esrc f))
    (hf : f ≠ .free) {w u : Heap 𝔸} {B : Finset 𝔸} {x : (Std.model 𝔸).ty (Std.sig.etrg f)}
    (ex : (Std.model 𝔸).M.Exits ((Std.model 𝔸).act f v) w B x u) :
    w.dom ⊆ u.dom := by
  obtain ⟨O, st, hm, sub, ha, hw⟩ := exits_op_iff.mp ex
  change (Std.mach 𝔸).step ⟨f, v⟩ w = some O at st
  rw [ActSig.supp_act] at ha
  cases f with
  | free => exact (hf rfl).elim
  | read =>
    obtain ⟨_, h⟩ := Std.read_ne_none (st.trans_ne (Option.some_ne_none _))
    rw [(Std.read_mem h st hm sub).2.2]
  | write =>
    obtain ⟨l, y⟩ := v
    have h := Std.write_ne_none (st.trans_ne (Option.some_ne_none _))
    rw [(Std.write_mem h st hm sub).2, Heap.set_dom]
    exact Finset.subset_insert _ _
  | alloc =>
    rw [(Std.alloc_mem st hm sub ha hw).2.2.2, Heap.set_dom]
    exact Finset.subset_insert _ _
  | ch =>
    rw [Std.step_ch] at st
    rw [← Option.some.inj st] at hm
    rcases hm with h | h <;> rw [Prod.mk.inj (Res.eq_of_mk_eq_mk_empty h).1 |>.2]

theorem standard_fit (f : Std.SEOp) (v : (Std.model 𝔸).ty (Std.sig.esrc f))
    (hf : f ≠ .free) : ReflectsFit (Std.model 𝔸) ⟨.inl f, v⟩ := by
  intro w B x u ex q t j
  exact ⟨w.union q, (Heap.join_iff.mp j).1.mono_left (standard_domain f v hf ex), rfl⟩

variable {Δ : Ctx Std.sig} {k : Std.sig.LTy} {op : Std.SEOp} {Q R : Assn (Std.model 𝔸) Δ}

/-- Standard read, write, allocation and choice with arbitrary precise assertions. -/
theorem standard_exchange (hf : op ≠ .free) (hq : Precise Q)
    (v : Tm Std.sig .pure Δ (Std.sig.esrc op)) (e : Tm Std.sig .pure Δ ((Std.specs 𝔸).sp op).G)
    (h : R.Entails ((Q.star (((Std.specs 𝔸).sp op).preAt v e)).star .top))
    (r : RTm (Std.model 𝔸) (Std.sig.etrg op :: Δ) k .reg) :
    AgreeReg (RTm.havoc Q (.op op v r)) (.op op v (RTm.havoc Q.wk r)) R := by
  exact exchange_op Std.equivariant Std.noInvent Heap.w1 (standard_i9 Std.specs_valid)
    (Std.specs_valid op) hq v e (fun _ => standard_fit op _ hf) h r

end SSA.ResourceLaws.Proofs
