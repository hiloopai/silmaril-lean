module

public import Silmaril.SSA.HigherEEC.Terms

/-! # Equations for higher-order EEC† with explicit context substitution -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open _root_.SSA (Sig)
open _root_.SSA.EEC (Val Cmp VEq CEq Side)

variable {S : Sig} {K : Constants S}

/-- A syntactic relation. Uniformity uses a pure change of state induced
by a payload map. In particular arbitrary linear applications do not
acquire a purity rule. -/
inductive Eqn : {X Y : Value S.Base} → Term K X Y → Term K X Y → Prop
  | refl {X Y} (f : Term K X Y) : Eqn f f
  | symm {X Y} {f g : Term K X Y} : Eqn f g → Eqn g f
  | trans {X Y} {f g h : Term K X Y} : Eqn f g → Eqn g h → Eqn f h
  | value {Γ A} {f g : Val S Γ A} : VEq Side.pure f g → Eqn (.value f) (.value g)
  | compute {Γ Δ P} {f g : Cmp S Γ Δ P} : CEq Side.pure f g → Eqn (.compute f) (.compute g)
  -- Congruence under every constructor with term operands.
  | comp {X Y Z} {f f' : Term K X Y} {g g' : Term K Y Z} :
      Eqn f f' → Eqn g g' → Eqn (.comp f g) (.comp f' g')
  | pair {X A B} {f f' : Term K X A} {g g' : Term K X B} :
      Eqn f f' → Eqn g g' → Eqn (.pair f g) (.pair f' g')
  | cases {X A B Y} {f f' : Term K (.prod X A) Y} {g g' : Term K (.prod X B) Y} :
      Eqn f f' → Eqn g g' → Eqn (.cases f g) (.cases f' g')
  | lam {X A B} {f g : Term K (.prod X A) B} : Eqn f g → Eqn f.lam g.lam
  | unlam {X A B} {f g : Term K X (.fn A B)} : Eqn f g → Eqn f.unlam g.unlam
  | seq {X P Q R} {f f' : Term K X (.hom P Q)} {g g' : Term K X (.hom Q R)} :
      Eqn f f' → Eqn g g' → Eqn (.seq f g) (.seq f' g')
  | cur {X A P Q} {f g : Term K (.prod X A) (.hom P Q)} : Eqn f g → Eqn f.cur g.cur
  | cocur {X A P Q} {f g : Term K (.prod X A) (.hom P Q)} : Eqn f g → Eqn f.cocur g.cocur
  | pairC {X P Q R} {f f' : Term K X (.hom P Q)} {g g' : Term K X (.hom P R)} :
      Eqn f f' → Eqn g g' → Eqn (.pairC f g) (.pairC f' g')
  | casesC {X P Q R} {f f' : Term K X (.hom P R)} {g g' : Term K X (.hom Q R)} :
      Eqn f f' → Eqn g g' → Eqn (.casesC f g) (.casesC f' g')
  | mapRet {X} (p q : Ports S.Base) {f g : Term K (.prod X p.payload) q.payload} :
      Eqn f g → Eqn (.mapRet p q f) (.mapRet p q g)
  | mapLab {X} (p q : Ports S.Base) {f g : Term K (.prod X p.payload) q.payload} :
      Eqn f g → Eqn (.mapLab p q f) (.mapLab p q g)
  | iter {X} (p q : Ports S.Base) {f g : Term K X (.hom p.returns (.sum q.returns p.returns))} :
      Eqn f g → Eqn (.iter p q f) (.iter p q g)
  | fix {X} (p q : Ports S.Base) {f g : Term K X (.hom (.prod p.labels q.labels) q.labels)} :
      Eqn f g → Eqn (.fix p q f) (.fix p q g)
  -- Context substitution and value connectives.
  | id_comp {X Y} (f : Term K X Y) : Eqn (.comp .id f) f
  | comp_id {X Y} (f : Term K X Y) : Eqn (.comp f .id) f
  | assoc {W X Y Z} (f : Term K W X) (g : Term K X Y) (h : Term K Y Z) :
      Eqn (.comp (.comp f g) h) (.comp f (.comp g h))
  | comp_const {X Y A} (f : Term K X Y) (c : K A) : Eqn (.comp f (.const c)) (.const c)
  | unit {X} (f : Term K X .unit) : Eqn f .unit
  | fst {X A B} (f : Term K X A) (g : Term K X B) : Eqn (.comp (.pair f g) .fst) f
  | snd {X A B} (f : Term K X A) (g : Term K X B) : Eqn (.comp (.pair f g) .snd) g
  | pair_eta {X A B} (f : Term K X (.prod A B)) : Eqn (.pair (.comp f .fst) (.comp f .snd)) f
  | abort {X Y} (f : Term K (.prod X .zero) Y) : Eqn f .abort
  | inl {X A B Y} (f : Term K (.prod X A) Y) (g : Term K (.prod X B) Y) :
      Eqn (.comp (.pair .fst (.comp .snd .inl)) (.cases f g)) f
  | inr {X A B Y} (f : Term K (.prod X A) Y) (g : Term K (.prod X B) Y) :
      Eqn (.comp (.pair .fst (.comp .snd .inr)) (.cases f g)) g
  | cases_eta {X A B Y} (h : Term K (.prod X (.sum A B)) Y) :
      Eqn (.cases (.comp (.pair .fst (.comp .snd .inl)) h)
        (.comp (.pair .fst (.comp .snd .inr)) h)) h
  | unlam_lam {X A B} (t : Term K (.prod X A) B) : Eqn t.lam.unlam t
  | lam_unlam {X A B} (t : Term K X (.fn A B)) : Eqn t.unlam.lam t
  | comp_lam {X Y A B} (s : Term K X Y) (t : Term K (.prod Y A) B) :
      Eqn (.comp s t.lam) ((s.extend A).comp t).lam
  -- Linear maps, powers and copowers.
  | id_seq {X P Q} (f : Term K X (.hom P Q)) : Eqn (.seq .linId f) f
  | seq_id {X P Q} (f : Term K X (.hom P Q)) : Eqn (.seq f .linId) f
  | seq_assoc {X P Q R T} (f : Term K X (.hom P Q)) (g : Term K X (.hom Q R))
      (h : Term K X (.hom R T)) : Eqn (.seq (.seq f g) h) (.seq f (.seq g h))
  | comp_seq {X Y P Q R} (s : Term K X Y) (f : Term K Y (.hom P Q)) (g : Term K Y (.hom Q R)) :
      Eqn (.comp s (.seq f g)) (.seq (.comp s f) (.comp s g))
  | comp_linId {X Y P} (s : Term K X Y) : Eqn (.comp s (.linId (P := P))) .linId
  | comp_fstC {X Y P Q} (s : Term K X Y) : Eqn (.comp s (.fstC (P := P) (Q := Q))) .fstC
  | comp_sndC {X Y P Q} (s : Term K X Y) : Eqn (.comp s (.sndC (P := P) (Q := Q))) .sndC
  | comp_inlC {X Y P Q} (s : Term K X Y) : Eqn (.comp s (.inlC (P := P) (Q := Q))) .inlC
  | comp_inrC {X Y P Q} (s : Term K X Y) : Eqn (.comp s (.inrC (P := P) (Q := Q))) .inrC
  | comp_cur {X Y A P Q} (s : Term K X Y) (f : Term K (.prod Y A) (.hom P Q)) :
      Eqn (.comp s f.cur) ((s.extend A).comp f).cur
  | comp_cocur {X Y A P Q} (s : Term K X Y) (f : Term K (.prod Y A) (.hom P Q)) :
      Eqn (.comp s f.cocur) ((s.extend A).comp f).cocur
  | cur_beta {X A P Q} (f : Term K (.prod X A) (.hom P Q)) :
      Eqn (.seq (.comp .fst f.cur) (.comp .snd .ev)) f
  | cur_eta {X A P Q} (f : Term K X (.hom P (.pow A Q))) :
      Eqn (.cur (.seq (.comp .fst f) (.comp .snd .ev))) f
  | cocur_beta {X A P Q} (f : Term K (.prod X A) (.hom P Q)) :
      Eqn (.seq (.comp .snd .inn) (.comp .fst f.cocur)) f
  | cocur_eta {X A P Q} (f : Term K X (.hom (.cop A P) Q)) :
      Eqn (.cocur (.seq (.comp .snd .inn) (.comp .fst f))) f
  | fstC {X P Q R} (f : Term K X (.hom P Q)) (g : Term K X (.hom P R)) :
      Eqn (.seq (.pairC f g) .fstC) f
  | sndC {X P Q R} (f : Term K X (.hom P Q)) (g : Term K X (.hom P R)) :
      Eqn (.seq (.pairC f g) .sndC) g
  | pairC_eta {X P Q R} (f : Term K X (.hom P (.prod Q R))) :
      Eqn (.pairC (.seq f .fstC) (.seq f .sndC)) f
  | top {X P} (f : Term K X (.hom P .top)) : Eqn f .top
  | inlC {X P Q R} (f : Term K X (.hom P R)) (g : Term K X (.hom Q R)) :
      Eqn (.seq .inlC (.casesC f g)) f
  | inrC {X P Q R} (f : Term K X (.hom P R)) (g : Term K X (.hom Q R)) :
      Eqn (.seq .inrC (.casesC f g)) g
  | casesC_eta {X P Q R} (f : Term K X (.hom (.sum P Q) R)) :
      Eqn (.casesC (.seq .inlC f) (.seq .inrC f)) f
  | empty {X Q} (f : Term K X (.hom .empty Q)) : Eqn f .empty
  -- On single ports the pure lifts are expressible by coevaluation and evaluation.
  | mapRet_one {X A B} (w : Term K (.prod X A) B) :
      Eqn (.mapRet (.one A) (.one B) w) (.cocur (.comp w .inn))
  | mapLab_one {X A B} (w : Term K (.prod X A) B) :
      Eqn (.mapLab (.one A) (.one B) w) (.cur (.comp w .ev))
  | mapRet_id {X} (p : Ports S.Base) : Eqn (.mapRet (X := X) p p .snd) .linId
  | mapLab_id {X} (p : Ports S.Base) : Eqn (.mapLab (X := X) p p .snd) .linId
  -- Feedback over arbitrary trees of higher-order payloads.
  | iter_subst {X Y} (p q : Ports S.Base) (s : Term K X Y)
      (t : Term K Y (.hom p.returns (.sum q.returns p.returns))) :
      Eqn (.comp s (.iter p q t)) (.iter p q (.comp s t))
  | fix_subst {X Y} (p q : Ports S.Base) (s : Term K X Y)
      (t : Term K Y (.hom (.prod p.labels q.labels) q.labels)) :
      Eqn (.comp s (.fix p q t)) (.fix p q (.comp s t))
  | iter_unfold {X} (p q : Ports S.Base) (t : Term K X (.hom p.returns (.sum q.returns p.returns))) :
      Eqn (.iter p q t) (.seq t (.casesC .linId (.iter p q t)))
  | fix_unfold {X} (p q : Ports S.Base) (t : Term K X (.hom (.prod p.labels q.labels) q.labels)) :
      Eqn (.fix p q t) (.seq (.pairC .linId (.fix p q t)) t)
  | iter_nat {X} (p q r : Ports S.Base) (t : Term K X (.hom p.returns (.sum q.returns p.returns)))
      (u : Term K X (.hom q.returns r.returns)) :
      Eqn (.seq (.iter p q t) u) (.iter p r (.seq t (.casesC (.seq u .inlC) .inrC)))
  | fix_nat {X} (p q r : Ports S.Base) (t : Term K X (.hom (.prod p.labels q.labels) q.labels))
      (u : Term K X (.hom r.labels p.labels)) :
      Eqn (.seq u (.fix p q t)) (.fix r q (.seq (.pairC (.seq .fstC u) .sndC) t))
  | iter_diag {X} (p q : Ports S.Base)
      (t : Term K X (.hom p.returns (.sum (.sum q.returns p.returns) p.returns))) :
      Eqn (.iter p q (.iter p (.branch q p) t)) (.iter p q (.seq t (.casesC .linId .inrC)))
  | fix_diag {X} (p q : Ports S.Base)
      (t : Term K X (.hom (.prod (.prod p.labels q.labels) q.labels) q.labels)) :
      Eqn (.fix p q (.fix (.branch p q) q t)) (.fix p q (.seq (.pairC .linId .sndC) t))
  | iter_uniform {X} (p p' q : Ports S.Base) (w : Term K (.prod X p.payload) p'.payload)
      (t : Term K X (.hom p.returns (.sum q.returns p.returns)))
      (t' : Term K X (.hom p'.returns (.sum q.returns p'.returns))) :
      Eqn (.seq t (.casesC .inlC (.seq (.mapRet p p' w) .inrC))) (.seq (.mapRet p p' w) t') →
      Eqn (.iter p q t) (.seq (.mapRet p p' w) (.iter p' q t'))
  | fix_uniform {X} (p q q' : Ports S.Base) (w : Term K (.prod X q.payload) q'.payload)
      (t : Term K X (.hom (.prod p.labels q.labels) q.labels))
      (t' : Term K X (.hom (.prod p.labels q'.labels) q'.labels)) :
      Eqn (.seq (.pairC .fstC (.seq .sndC (.mapLab q q' w))) t) (.seq t' (.mapLab q q' w)) →
      Eqn (.fix p q t) (.seq (.fix p q' t') (.mapLab q q' w))

end Silmaril.SSA.HigherEEC
