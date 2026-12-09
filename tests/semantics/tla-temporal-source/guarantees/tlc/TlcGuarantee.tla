----------------------------- MODULE TlcGuarantee -----------------------------
VARIABLES x, y
Init == x = TRUE /\ y = TRUE
Next == UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>>
Contract == [](y = TRUE) -+-> [](x = TRUE)
=============================================================================
