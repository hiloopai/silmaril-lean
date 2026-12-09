---------------------------- MODULE GuaranteeHost ----------------------------
VARIABLE w
I == INSTANCE GuaranteeInner WITH x <- w
Replayed == I!Contract
=============================================================================
