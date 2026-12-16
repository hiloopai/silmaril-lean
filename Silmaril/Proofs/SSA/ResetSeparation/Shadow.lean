module

public import Silmaril.Proofs.SSA.ResetSeparation.Test

/-!
# An auxiliary machine on the unchanged denotation trees

New test for Neel Krishnaswami's base §4.9 (see NOTICES/KrishnaswamiSSA).
Only a nonempty shadow heap runs. It stores the entire visible heap.
-/

@[expose] public noncomputable section

namespace SSA.ResetSeparation
open Ref Nom SepAlg Silmaril.SSA.FixIgnores

/-- None permits arbitrarily many recursive calls. -/
abbrev Clock := Option ℕ

inductive World
  | emp
  | at (token : Token) (clock : Clock)
deriving DecidableEq

instance : NomSepAlg ℕ World where
  toNominal := Nominal.discrete ℕ World
  emp := .emp
  Join x y z := (x = .emp ∧ y = z) ∨ (y = .emp ∧ x = z)
  join_emp _ := .inr ⟨rfl, rfl⟩
  join_comm := Or.symm
  join_func := by grind
  join_cancel := by grind
  join_assoc := by
    rintro a b c ab abc (⟨rfl, rfl⟩|⟨rfl, rfl⟩) h
    · exact ⟨abc, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, .inl ⟨rfl, rfl⟩, h⟩
  join_smul := fun _ _ _ _ h => h

theorem world_supp (w : World) : supp (𝔸 := ℕ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

abbrev U : sig.Ty := .unit
abbrev B := I.ty Bit
abbrev A := I.sig.Act

def erase : A := ⟨.inr (.exhale U), (Q (Γ := [U])).fam .unit⟩
def fill : A := ⟨.inr (.inhale U), (Q (Γ := [U])).fam .unit⟩
def select : A := ⟨.inr (.inhale Bit), (Q (Γ := [Bit])).fam .unit⟩

def reset : Clock → Clock → Prop
  | none, some _ => True
  | some n, some m => n = m
  | _, none => False

def back : Clock → Clock → Prop
  | none, none => True
  | some n, some m => n = m + 1
  | _, _ => False

def tick : Clock → B → Clock → Prop
  | _, .inl _, j => j = some 0
  | i, .inr _, j => back i j

def act (a : A) (w : Token) (i : Clock) (x : I.sig.R a) (r : Token) (j : Clock) : Prop :=
  (a = erase ∧ w ≠ .empty ∧ r = .empty ∧ j = i) ∨
  (a = fill ∧ w = .empty ∧ r ≠ .empty ∧ reset i j) ∨
  (a = select ∧ w = .empty ∧ r ≠ .empty ∧ ∃ b : B, HEq x b ∧ tick i b j)

/-- All other ghost steps preserve the clock and use the nominal outcomes.
Missing matches block in this test. -/
def aux : Machine ℕ I.sig World where
  step a v := some {o | ∃ w i x r j, v = .at w i ∧
    ((act a w i x r j ∧ o = Res.mk ∅ (x, World.at r j)) ∨
      (a ≠ erase ∧ a ≠ fill ∧ a ≠ select ∧ i = j ∧
        ∃ D O, I.M.step a w = some O ∧ Res.mk D (x,r) ∈ O ∧ o = Res.mk D (x,World.at r j)))}

theorem safe {X} [Nominal ℕ X] (c : I.T X) (v) : ¬ aux.Faults c v := by
  rintro ⟨_,_,_,_,_,_,h⟩
  exact Option.some_ne_none _ h

theorem reset_idem (i j) : (∃ k, reset i k ∧ reset k j) ↔ reset i j := by
  constructor
  · rintro ⟨_ | k, a,b⟩
    · cases i <;> contradiction
    · cases j with
      | none => contradiction
      | some j => change k = j at b; subst j; exact a
  · intro h
    cases j with
    | none => cases i <;> contradiction
    | some j => exact ⟨some j, h, rfl⟩

/-- Reset before one recursive step equals reset after that step. -/
theorem exchange (i j) :
    (∃ k, back i k ∧ reset k j) ↔ ∃ k, reset i k ∧ back k j := by
  constructor
  · rintro ⟨k, a,b⟩
    cases i <;> cases j <;> cases k <;> simp_all [back, reset]
    · rename_i j; exact ⟨some (j+1), trivial, rfl⟩
    · rename_i i j k; exact ⟨some (j+1), rfl, rfl⟩
  · rintro ⟨k, a,b⟩
    cases i <;> cases j <;> cases k <;> simp_all [back, reset]
    · exact ⟨none, trivial, trivial⟩
    · rename_i i j k; exact ⟨some j, rfl, rfl⟩

private theorem distinct : erase ≠ fill ∧ erase ≠ select ∧ fill ≠ select := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> have hh := congrArg (fun a : A => a.kind) e <;> cases hh

/-- The three distinguished steps carry no private names. -/
def Special (a : A) := a = erase ∨ a = fill ∨ a = select

theorem special_supp {a : A} (hs : Special a) (x : I.sig.R a) : supp (𝔸 := ℕ) x = ∅ := by
  rcases hs with rfl | rfl | rfl
  · exact Std.supp_punit x
  · exact Std.supp_punit x
  · exact Std.supp_choice x

theorem one {X : Type} [Nominal ℕ X] {a : A} (hs : Special a)
    {f : I.sig.R a → I.T X} {w i D c v} (avoid : Avoids (∅ : Finset ℕ) (Tree.node a f)) :
    aux.Step (Tree.node a f) (.at w i) D c v ↔
      ∃ x r j, act a w i x r j ∧ D = ∅ ∧ c = f x ∧ v = .at r j := by
  constructor
  · rintro ⟨b,k,O,x,e,h,ho,hD,_,_,hc⟩
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    obtain rfl := Option.some.inj h
    obtain ⟨u,n,y,r,j,height,hj | ⟨ne,nf,ns,_⟩⟩ := ho
    · obtain ⟨rfl,rfl⟩ := World.at.inj height
      obtain ⟨hact,ho⟩ := hj
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty ho).1
      rw [supp_prod, special_supp hs x, world_supp, Finset.empty_union] at hD
      exact ⟨x,r,j,hact,Finset.subset_empty.mp hD,hc,rfl⟩
    · exact (hs.elim ne (fun h => h.elim nf ns)).elim
  · rintro ⟨x,r,j,h,rfl,rfl,rfl⟩
    exact ⟨a,f,_,x,rfl,rfl,⟨w,i,x,r,j,rfl,.inl ⟨h,rfl⟩⟩,
      Finset.empty_subset _,avoid,Finset.disjoint_empty_left _,rfl⟩

theorem erase_act (w i x r j) : act erase w i x r j ↔ w ≠ .empty ∧ r = .empty ∧ j = i := by
  simp [act, distinct.1, distinct.2.1]

theorem fill_act (w i x r j) : act fill w i x r j ↔ w = .empty ∧ r ≠ .empty ∧ reset i j := by
  simp [act, distinct.1.symm, distinct.2.2]

theorem select_act (w i x r j) : act select w i x r j ↔ w = .empty ∧ r ≠ .empty ∧ tick i x j := by
  simp only [act, distinct.2.1.symm, distinct.2.2.symm, false_and, false_or, true_and]
  constructor
  · rintro ⟨e,h,b,eq,k⟩; exact ⟨e,h,eq_of_heq eq ▸ k⟩
  · rintro ⟨e,h,k⟩; exact ⟨e,h,x,.refl _,k⟩

variable {X : Type} [Nominal ℕ X]

/-- Include actual binder sets so equality here implies equality of nominal outcomes. -/
def Seen (c : I.T X) (w : Token) (i : Clock) : Option (Finset ℕ × X × World) → Prop
  | none => aux.Diverges c (.at w i)
  | some (D,x,v) => aux.Exits c (.at w i) D x v

def FS (c : I.T X) := Avoids (∅ : Finset ℕ) c

theorem nextFS {c k : I.T X} {v u D} (h : FS c) (s : aux.Step c v D k u) : FS k := by
  obtain ⟨_,hc,_⟩ := h
  obtain ⟨d,hd⟩ := s.fs hc
  exact ⟨d,hd,Finset.disjoint_empty_left _⟩

theorem seen_node {a : A} (hs : Special a) {f : I.sig.R a → I.T X}
    (hf : FS (Tree.node a f)) (w i d) :
    Seen (Tree.node a f) w i d ↔ ∃ x r j, act a w i x r j ∧ Seen (f x) r j d := by
  cases d with
  | none =>
    constructor
    · intro h
      obtain e | ⟨D,c,v,s,h⟩ := Machine.Diverges.unfold h
      · exact (Tree.bot_ne_node _ _ e.symm).elim
      obtain ⟨x,r,j,k,_,rfl,rfl⟩ := (one hs hf).mp s
      exact ⟨x,r,j,k,h⟩
    · rintro ⟨x,r,j,k,h⟩
      exact Machine.Diverges.step ((one hs hf).mpr ⟨x,r,j,k,rfl,rfl,rfl⟩) h
  | some z =>
    obtain ⟨D,b,u⟩ := z
    change aux.Exits _ _ _ _ _ ↔ _
    constructor
    · intro h
      generalize eq : Tree.node a f = c at h
      cases h with
      | ret => exact (Tree.ret_ne_node _ _ _ eq.symm).elim
      | step s h =>
        rw [←eq] at s
        obtain ⟨x,r,j,k,rfl,rfl,rfl⟩ := (one hs hf).mp s
        rw [Finset.empty_union]
        exact ⟨x,r,j,k,h⟩
    · rintro ⟨x,r,j,k,h⟩
      rw [←Finset.empty_union D]
      exact Machine.Exits.step ((one hs hf).mpr ⟨x,r,j,k,rfl,rfl,rfl⟩) h

def H (c : I.T X) : I.T X := Tree.node erase fun _ => Tree.node fill fun _ => c

def C (f : B → I.T X) : I.T X := Tree.node erase fun _ => Tree.node select f

theorem first {c : I.T X} (hc : FS (Tree.node erase fun _ => c)) :
    aux.Step (Tree.node erase fun _ => c) (.at .red none) ∅ c (.at .empty none) :=
  (one (.inl rfl) hc).mpr ⟨.unit,_,_,(erase_act ..).mpr ⟨by decide,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem seen_erase {c : I.T X} (hc : FS (Tree.node erase fun _ => c)) (w i d) :
    Seen (Tree.node erase fun _ => c) w i d ↔ w ≠ .empty ∧ Seen c .empty i d := by
  rw [seen_node (.inl rfl) hc]
  simp only [erase_act]
  constructor
  · rintro ⟨_,_,_,⟨hw,rfl,rfl⟩,h⟩; exact ⟨hw,h⟩
  · rintro ⟨hw,h⟩; exact ⟨.unit,_,_,⟨hw,rfl,rfl⟩,h⟩

theorem seen_H {c : I.T X} (hc : FS (H c)) (w i d) :
    Seen (H c) w i d ↔ w ≠ .empty ∧ ∃ r j, r ≠ .empty ∧ reset i j ∧ Seen c r j d := by
  rw [H, seen_erase hc, seen_node (.inr (.inl rfl)) (nextFS hc (first hc))]
  simp only [fill_act, true_and, and_assoc]
  exact and_congr_right fun _ => ⟨fun ⟨_,h⟩ => h, fun h => ⟨.unit,h⟩⟩

theorem seen_C {f : B → I.T X} (hf : FS (C f)) (w i d) :
    Seen (C f) w i d ↔ w ≠ .empty ∧ ∃ b r j, r ≠ .empty ∧ tick i b j ∧ Seen (f b) r j d := by
  rw [C, seen_erase hf, seen_node (.inr (.inr rfl)) (nextFS hf (first hf))]
  simp only [select_act, true_and, and_assoc]
  rfl

abbrev entryTree := (loop (Γ := [])).den .unit .unit
abbrev rawTree := (t (Γ := [])).den .unit .unit
abbrev backTree := (onBack Q (t (Γ := []))).den .unit .unit

theorem finite {k : sig.LTy} (u : RTm I [] k (.lab L)) : FS (u.den .unit .unit) :=
  ⟨∅,fun π _ => RTm.den_smul π u .unit .unit,Finset.disjoint_empty_left _⟩

theorem resetTree {k : sig.LTy} (u : RTm I [] k (.lab L)) :
    (hv Q u).den .unit .unit = H (u.den .unit .unit) := by
  unfold hv
  simp only [RTm.den, RTm.den_havoc, Model.havocT, Tree.bind_assoc]
  rw [RTm.den_wk]
  change ((Tree.op erase).bind fun _ => (Tree.op fill).bind fun _ => u.den .unit .unit) = _
  simp only [H,Tree.node_eq_bind]

theorem raw_eq : rawTree = C Tree.ret := by
  unfold rawTree t code
  simp only [RTm.den]
  unfold C
  simp only [Tree.node_eq_bind]
  congr 1
  funext x
  apply Eq.trans _ (Tree.node_eq_bind select Tree.ret).symm
  congr 1
  funext b
  rcases b with b|b <;> cases b <;> simp [Model.val, Model.var] <;> rfl

omit [Nominal ℕ X] in
theorem bind_C (k : B → I.T X) : (C Tree.ret).bind k = C k := by
  unfold C
  rw [Tree.bind_node]
  congr 1
  funext x
  exact (Tree.node_eq_bind select k).symm

def next : B → I.T (I.lab L) := Sum.elim Tree.ret fun _ => entryTree

theorem unfold_entry : entryTree = C next := by
  have e : entryTree = Tree.dagger ((t (Γ := [])).den .unit) .unit := Tree.bind_ret _
  rw [e, Tree.dagger_fix]
  change Tree.bind rawTree _ = _
  rw [raw_eq]
  rw [bind_C]
  congr 1
  funext b
  cases b
  · rfl
  · exact e.symm

def arm : B → I.T B := Sum.elim (fun x => .ret (.inl x)) (fun x => H (.ret (.inr x)))

theorem back_eq : backTree = C arm := by
  unfold backTree
  rw [den_onBack]
  change Tree.bind rawTree _ = _
  rw [raw_eq]
  rw [bind_C]
  congr 1
  funext b
  rcases b with u | u
  · rfl
  · cases u
    simp only [Machine.hat, Sum.elim_inr, entry, resetTree, H, arm, Tree.bind_node,
      RTm.den, Tree.ret_bind]

private theorem cycling {f : B → I.T X} (h : FS (C f)) :
    aux.Step (Tree.node select f) (.at .empty none) ∅ (f (.inr ())) (.at .red none) :=
  (one (.inr (.inr rfl)) (nextFS h (first h))).mpr
    ⟨.inr (),.red,none,(select_act ..).mpr ⟨rfl,by decide,trivial⟩,rfl,rfl,rfl⟩

theorem infinite : aux.Diverges entryTree (.at .red none) := by
  have h : FS (C next) := unfold_entry ▸ finite loop
  refine ⟨fun c w => (c = entryTree ∧ w = .at .red none) ∨
      (c = Tree.node select next ∧ w = .at .empty none), .inl ⟨rfl,rfl⟩, ?_⟩
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact .inr ⟨∅,_,_,unfold_entry.symm ▸ first h, .inr ⟨rfl,rfl⟩⟩
  · exact .inr ⟨∅,_,_,cycling h, .inl ⟨rfl,rfl⟩⟩

theorem bounded (n : ℕ) (w : Token) : ¬ aux.Diverges entryTree (.at w (some n)) := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro hd
    rw [unfold_entry] at hd
    obtain ⟨_,b,r,j,_,hj,hr⟩ := (seen_C (unfold_entry ▸ finite loop) w (some n) none).mp hd
    cases b with
    | inl u => exact aux.not_diverges_ret hr
    | inr u =>
      cases j with
      | none => contradiction
      | some k =>
        change n = k + 1 at hj
        exact ih k (by omega) r hr

theorem loses : ¬ aux.Diverges ((hv Q (loop (Γ := []))).den .unit .unit) (.at .red none) := by
  rw [resetTree]
  intro h
  obtain ⟨_,r,j,_,hj,hr⟩ := (seen_H (resetTree loop ▸ finite _) .red none none).mp h
  cases j with
  | none => contradiction
  | some k => exact bounded k r hr

theorem separates :
    aux.out entryTree (.at .red none) ≠ aux.out ((hv Q (loop (Γ := []))).den .unit .unit)
      (.at .red none) := by
  intro h
  simp only [Machine.out, safe, ↓reduceIte, Option.some.injEq] at h
  have k := Set.ext_iff.mp h none
  exact loses ((k.mp (.inr ⟨infinite,rfl⟩)).resolve_left (by simp)).1

theorem arm_fs : FS (H (Tree.ret (.inr () : B))) := by
  have h : FS (C arm) := back_eq ▸ finite _
  exact nextFS (nextFS h (first h)) (cycling h)

def modified (i : Clock) (b : B) (j : Clock) : Prop :=
  match b with
  | .inl _ => j = some 0
  | .inr _ => ∃ k, back i k ∧ reset k j

theorem reset_exists (i) : ∃ j, reset i j := by
  cases i with
  | none => exact ⟨some 0, trivial⟩
  | some n => exact ⟨some n, rfl⟩

theorem absorbs (i b j) :
    (∃ k, reset i k ∧ modified k b j) ↔ modified i b j := by
  cases b with
  | inl b =>
    exact ⟨fun ⟨_,_,h⟩ => h, fun h => (reset_exists i).imp (fun _ hk => ⟨hk,h⟩)⟩
  | inr b =>
    simp only [modified, exchange]
    constructor
    · rintro ⟨k,h,l,h',p⟩
      exact ⟨l,(reset_idem ..).mp ⟨k,h,h'⟩,p⟩
    · rintro ⟨l,h,p⟩
      obtain ⟨k,h,h'⟩ := (reset_idem ..).mpr h
      exact ⟨k,h,l,h',p⟩

theorem seen_back {w} (hw : w ≠ .empty) (i d) :
    Seen backTree w i d ↔ ∃ b r j, r ≠ .empty ∧ modified i b j ∧ Seen (Tree.ret b) r j d := by
  rw [back_eq, seen_C (back_eq ▸ finite _), and_iff_right hw]
  constructor
  · rintro ⟨b,r,j,hr,hb,hd⟩
    cases b with
    | inl u => exact ⟨.inl u,r,j,hr,hb,hd⟩
    | inr u =>
      cases u
      obtain ⟨_,s,k,hs,hk,hd⟩ := (seen_H arm_fs r j d).mp hd
      exact ⟨.inr (),s,k,hs,⟨j,hb,hk⟩,hd⟩
  · rintro ⟨b,r,j,hr,hb,hd⟩
    cases b with
    | inl u => exact ⟨.inl u,r,j,hr,hb,hd⟩
    | inr u =>
      cases u
      obtain ⟨k,hk,hrj⟩ := hb
      exact ⟨.inr (),r,k,hr,hk,(seen_H arm_fs r k d).mpr ⟨hr,r,j,hr,hrj,hd⟩⟩

theorem seen_eq {w} (hw : w ≠ .empty) (i d) :
    Seen backTree w i d ↔ Seen (H backTree) w i d := by
  rw [seen_back hw, seen_H (resetTree (onBack Q t) ▸ finite _), and_iff_right hw]
  constructor
  · rintro ⟨b,r,j,hr,hb,hd⟩
    obtain ⟨k,hk,hb⟩ := (absorbs ..).mpr hb
    exact ⟨w,k,hw,hk,(seen_back hw ..).mpr ⟨b,r,j,hr,hb,hd⟩⟩
  · rintro ⟨s,k,hs,hk,hd⟩
    obtain ⟨b,r,j,hr,hb,hd⟩ := (seen_back hs ..).mp hd
    exact ⟨b,r,j,hr,(absorbs ..).mp ⟨k,hk,hb⟩,hd⟩

theorem round_agrees (w : Token) (hw : w ≠ .empty) (i : Clock) :
    aux.out backTree (.at w i) =
      aux.out ((hv Q (onBack Q (t (Γ := [])))).den .unit .unit) (.at w i) := by
  rw [resetTree]
  have hd : aux.Diverges backTree (.at w i) ↔ aux.Diverges (H backTree) (.at w i) :=
    seen_eq hw i none
  have he (D x v) : aux.Exits backTree (.at w i) D x v ↔ aux.Exits (H backTree) (.at w i) D x v :=
    seen_eq hw i (some (D,x,v))
  change aux.out backTree _ = aux.out (H backTree) _
  simp only [Machine.out, safe, ↓reduceIte, hd, he]

/-- Lift an owned part against a fixed external visible frame. -/
def pre (g : Token) (P : Set Token) : Set World :=
  {v | ∃ h w i, h ∈ P ∧ Join h g w ∧ v = .at w i}

/-- Outcomes use the same frame, even when the clock changes. -/
def post (g : Token) (J : Set (X × Token)) : Set (X × World) :=
  {z | z.2 ∈ pre g {h | (z.1,h) ∈ J}}

/-- Extra nonblocking invariant needed to transport the replacement law. -/
def keep (c : I.T X) (P : Set World) : Prop :=
  ∀ w i, World.at w i ∈ P → ∀ D x v, aux.Exits c (.at w i) D x v → ∃ r, v = .at r i

def valid (m : Mode) (e : Fx) (D : Finset ℕ) (c : I.T X)
    (P : Set Token) (J : Set (X × Token)) (f : X → Fx) : Prop :=
  ∀ g, aux.HoldsL m e D c (pre g P) (post g J) f ∧ (e.nb → keep c (pre g P))

def agrees (c k : I.T X) (P : Set Token) : Prop :=
  ∀ g, aux.Agree c k (pre g P)

def Test (j : Judg I E) : Prop :=
  match j with
  | .reg m J r P ε => ∀ γ, valid m (E.fx ε) (supp γ) (r.den γ) (P.sat γ) (J.post γ) J.fx
  | .lab m J u N => ∀ γ x, valid m (N.fx x) (supp γ ∪ supp x) (u.den γ x)
      (N.at γ x) (J.post γ) J.fx
  | .eqReg _ r s P => ∀ γ, agrees (r.den γ) (s.den γ) (P.sat γ)
  | .eqLab _ u v N => ∀ γ x, agrees (u.den γ x) (v.den γ x) (N.at γ x)

theorem test_premise : Test (.eqLab (R (Γ := [])) (onBack Q t) (hv Q (onBack Q t)) M) := by
  rintro ⟨⟩ ⟨⟩ g v ⟨h,w,i,hh,hj,rfl⟩ f s (⟨e,_⟩ | ⟨_,rfl⟩)
  · cases e
  change h ∈ (Assn.emp.star (Q (Γ := [U]))).sat (.unit,.unit) at hh
  rw [Std.emp_star] at hh
  exact round_agrees w ((occupied (join_comm hj) hh).2 ▸ hh) i

theorem fails_test : ¬ Test (.eqLab (M (Γ := [])) loop (hv Q loop) M) := by
  intro h
  apply separates
  apply h .unit .unit .empty (.at .red none) _ .emp (.at .red none) (join_emp _)
  refine ⟨.red,.red,none,?_,join_emp _,rfl⟩
  change Token.red ∈ (Assn.emp.star (Q (Γ := [U]))).sat (.unit,.unit)
  rw [Std.emp_star]
  exact Token.noConfusion

end SSA.ResetSeparation
