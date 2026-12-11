open HolKernel Parse boolLib bossLib wireTheory clientTheory CheckedGoals
val _ = new_theory "verifyWire"

val _ = matches
  ``(!x (f:'a -> 'r) z. wire$packet_CASE (wire$Msg x) f z = f x) /\
    (!f:'a -> 'r. !z. wire$packet_CASE wire$Stop f z = z)`` packet_case_def
val _ = matches
  ``!b (x:'a) y. wire$choose b x y = if b then x else y`` choose_def

(* Lem places the assertions before the theorem in the auxiliary script. *)
val _ = statements "client.statements" (simp [choose_def] >> metis_tac []) [
  (true,  ``wire$choose T T F``),
  (false, ``~(wire$choose F T F)``),
  (true,  ``!p:'a wire$packet -> bool. !x.
    if p (wire$Msg x) then p (wire$choose (p (wire$Msg x)) (wire$Msg x) wire$Stop) else T``)]

val _ = export_theory()
