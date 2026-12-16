module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Effects
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Valid
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Helper

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs

set_option maxHeartbeats 4000000

theorem simulate (m : Mode) (l : Layout) (ts : List Nat) (k : Code) (hg : canonicalLiterals k)
    (f : Frame) {t env x vs} (ht : EnvRel f k.length t env) (hx : StackRel f k.length x vs) :
    walk l (allocate m ts k t x) f = run m l ts k f.guest env f.caller vs := by
  induction k generalizing f t env x vs with
  | nil => simp [allocate,run]
  | cons i k ih =>
    have q := keep f f k.length rfl
    have T := retain q ht
    have X := carry q hx
    have G : canonicalLiterals k := by cases i <;> first | exact hg | exact hg.2
    specialize ih G
    cases i with
    | trap => simp [allocate,run]
    | literal w v =>
      exact ih f T (.cons (.cons ⟨rfl,rfl,.inl rfl,hg.1⟩ .nil) X)
    | nil => exact ih f T (.cons .nil X)
    | ret => simp only [allocate,run,walk_cons]; rfl
    | branch => simp only [allocate,run,walk_cons]; rfl
    | memory e w =>
      simp only [allocate,run]
      cases e <;> cases m <;> by_cases h : w = 8 <;>
        simp [h,ih f T X] <;> rfl
    | fresh64 i =>
      simp only [allocate,run]
      have eq : checkRetTemp ts (t.map fun p => (p.1,p.2.bits,0)) i = checkRetTemp ts env i := by
        simp only [checkRetTemp,erased ht]
      rw [eq]
      cases checkRetTemp ts env i <;> simp [ih f T X,bind,Except.bind]
    | declare i =>
      simp only [allocate,run,present ht]
      cases ts[i]? with
      | none => simp; rfl
      | some w =>
        have v : Live f k.length (constant w 0) (w,0) := ⟨rfl,rfl,.inl rfl,by omega⟩
        cases hv : validWidth w <;> cases (env.find? (·.1 == i)).isSome <;>
          simp [hv,ih f T (.cons (.cons v .nil) X)] <;> rfl
    | fetch i =>
      have h := lookup T i
      simp only [allocate,run,lookupTemp]
      split at h
      · simp_all only [trapped]; rfl
      · simp_all only [bind,Except.bind]
        exact ih f T (.cons (.cons h .nil) X)
      · contradiction
    | alu n | helper n _ =>
      cases hx with
      | nil => simp [allocate,run]
      | @cons as ys xs zs h rest =>
        have H : Accepts l f k
            (fun w => allocate m ts k t ([slot k w]::xs))
            (fun v => run m l ts k f.guest env f.caller ([v]::zs)) := by
          intro w v u g s p b
          simpa only [g,s] using ih u (retain p ht) (.cons (.cons b .nil) (carry p rest))
        first | exact alu _ _ _ _ _ H n h | exact helper _ _ _ _ _ H n _ h
    | width d =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨w,v⟩,_,_,ha,r'⟩
      · simp [allocate,run]
      cases r' with
      | cons => simp [allocate,run]
      | nil =>
        by_cases e : w = d <;> simp [allocate,run,ha.width,e,ih f T X] <;> rfl
    | rip pc =>
      let h := {f with guest := {f.guest with rip := pc}}
      have p := keep f h k.length rfl
      simp only [allocate,run,walk_cons]
      exact ih h (retain p ht) (carry p hx)
    | read o w =>
      have e := readCheck f.guest o w
      simp only [allocate,run]
      cases a : Guest.read {} o w <;> cases b : f.guest.read o w <;> simp only [a,b] at e
      · simp [e,bind,Except.bind]
      · rename_i _ v
        rw [unary _ _ _ _ _ "COPY" _ v v (by exact b) rfl]
        have p := written f k v
        exact ih _ (retain p ht) (.cons (.cons (born _ _ _ _ (by omega)) .nil) (carry p hx))
    | cons =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      have group := h
      rcases r with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨wa,va⟩,_,_,ha,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      exact ih f T (.cons (.cons (q _ _ ha) (group.mono q)) (carry q r))

    | save i =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨wa,va⟩,_,_,ha,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      rcases r with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨b,⟨wb,vb⟩,_,_,hb,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      simp only [allocate,run,ha.width,hb.width]
      by_cases e : wa = wb
      · subst wb; simp only [bne_self_eq_false,beq_self_eq_true,↓reduceIte,Bool.false_eq_true]
        exact ih f (.cons ⟨rfl,q _ _ ha⟩ T) (carry q r)
      · simp [e]; rfl

    | cbranch pc =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨wa,va⟩,_,_,ha,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      simp only [allocate,run,walk_cons,conditional _ _ _ _ _ _ _ ha]
      by_cases e : (if wa == 1 then va == 1 else va != 0) = true <;> simp only [e,↓reduceIte] <;> simp [jump,dest,ih f T (carry q r)]

    | write o =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨wa,va⟩,_,_,ha,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      have e := writeCheck f.guest o wa va
      simp only [allocate,run,ha.width]
      cases u : Guest.write {} o wa 0 <;> cases v : f.guest.write o wa va <;> simp only [u,v] at e
      · simp [e,bind,Except.bind]
      · rename_i _ g
        let h := {f with guest := g}
        have p := keep f h k.length rfl
        simp [walk_cons,step,emit,ha.value,arithmetic,Frame.write,reg,v,bind,Except.bind,pure,Except.pure]
        exact ih h (retain p ht) (carry p r)

    | load =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨wa,va⟩,_,_,ha,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      simp only [allocate,run,walk_cons,step,emit,ha.value,bind,Except.bind]
      cases Codec.load l f.caller va with
      | error => rfl
      | ok pair =>
        obtain ⟨v,s⟩ := pair
        let h := {f with caller := s}
        have p : Keeps f (put h k v) k.length :=
          fun a y u => keep (put f k v) (put h k v) _ rfl a y (above f k v a y u)
        exact ih _ (retain p ht) (.cons (.cons (born h k 8 v (by omega)) .nil) (carry p r))

    | store =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨wa,va⟩,_,_,ha,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      rcases r with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨b,⟨wb,vb⟩,_,_,hb,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      simp only [allocate,run,ha.width]
      split
      · simp only [walk_cons,step,effect,ha.value,hb.value,ha.width,bind,Except.bind]
        cases Codec.store l f.caller vb (wa/8) va with
        | error => rfl
        | ok s =>
          let h := {f with caller := s}
          have p := keep f h k.length rfl
          exact ih h (retain p ht) (carry p r)
      · rw [trapped]; rfl

    | select =>
      rcases hx with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨a,⟨wa,va⟩,_,_,ha,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      rcases r with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨b,⟨wb,vb⟩,_,_,hb,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      rcases r with _ | @⟨_,_,xs,ys,h,r⟩
      · simp [allocate,run]
      rcases h with _ | @⟨c,⟨wc,vc⟩,_,_,hc,more⟩
      · simp [allocate,run]
      cases more
      case cons => simp [allocate,run]
      simp only [allocate,run,ha.width,hb.width]
      by_cases e : wb = wa
      · subst wa
        simp only [bne_self_eq_false,beq_self_eq_true,↓reduceIte,Bool.false_eq_true,
          List.cons_append,List.nil_append]
        rw [unary _ _ _ _ _ "COPY" _ vb vb hb.value rfl, walk_cons,
          conditional _ _ _ _ _ _ _ (above f k vb _ _ hc)]
        by_cases yes : (if wc == 1 then vc == 1 else vc != 0) = true
        · simp only [yes,↓reduceIte]; simp [jump,constant]
          have p := written f k vb
          exact ih _ (retain p ht) (.cons (.cons (born f k wb vb hb.boolean) .nil) (carry p r))
        · simp only [yes]; simp
          rw [unary _ _ _ _ _ "COPY" _ va va (above f k vb _ _ ha).value rfl]
          have p : Keeps f (put (put f k vb) k va) k.length :=
            fun a y u => written _ _ _ a y (above f k vb a y u)
          exact ih _ (retain p ht) (.cons (.cons (born _ k wb va ha.boolean) .nil) (carry p r))
      · simp [e]; rfl


theorem allocation : Task.allocation :=
  fun m l b g s => simulate m l b.types (code b) (goodCode b) ⟨g,s,[]⟩ .nil .nil
