// Litmus outcome-sep-data-fault: a store to bytes that may be read and not written faults.
// The test starts with X0 = 0x2000 and X1 = 0x1122334455667788, eight read-only bytes there
// (Silmaril.Machine.AArch64.Litmus.Defs): the outcome is a data fault. One instruction,
// STR (immediate), Arm ARM DDI 0487 M.d, C6.2.415.
	str	x1, [x0]
