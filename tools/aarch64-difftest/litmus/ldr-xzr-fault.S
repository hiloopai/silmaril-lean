// Litmus ldr-xzr-fault: a load into the zero register still reads memory, so it faults when
// the bytes may not be read. The test starts with X0 = 0x2000, eight bytes there with no
// access permission (Silmaril.Machine.AArch64.Litmus.Defs): the outcome is a data fault, where
// a load that skipped the access because the value is discarded would retire. One
// instruction, LDR (immediate), Arm ARM DDI 0487 M.d, C6.2.216.
	ldr	xzr, [x0]
