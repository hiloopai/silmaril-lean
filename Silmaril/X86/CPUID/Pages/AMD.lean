module

public import Silmaril.X86.CPUID.Pages.Schema

/-! # AMD64 APM Volume 3, Appendix E

Bit positions are inclusive at the low end. Numeric fields return the
encoded value. See the page survey for editions, units and preconditions.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages.AMD

-- 01H.0
def version : Schema where
  eax := bit_layout% 32 {
    stepping : 0 + 4, model : 4 + 4, family : 8 + 4, _ : 12 + 4, extendedModel : 16 + 4,
    extendedFamily : 20 + 8, _ : 28 + 4 }
  ebx := bit_layout% 32 {
    brandIndex : 0 + 8, clflushUnits : 8 + 8, logicalProcessors : 16 + 8, initialApicId : 24 + 8 }
  ecx := bit_layout% 32 {
    sse3 @ 0, pclmulqdq @ 1, _ : 2 + 1, monitor @ 3, _ : 4 + 5, ssse3 @ 9, _ : 10 + 2, fma @ 12,
    cmpxchg16b @ 13, _ : 14 + 5, sse41 @ 19, sse42 @ 20, x2apic @ 21, movbe @ 22, popcnt @ 23,
    _ : 24 + 1, aesni @ 25, xsave @ 26, osxsave @ 27, avx @ 28, f16c @ 29, rdrand @ 30,
    hypervisor @ 31 }
  edx := bit_layout% 32 {
    fpu @ 0, vme @ 1, de @ 2, pse @ 3, tsc @ 4, msr @ 5, pae @ 6, mce @ 7, cx8 @ 8, apic @ 9,
    _ : 10 + 1, sep @ 11, mtrr @ 12, pge @ 13, mca @ 14, cmov @ 15, pat @ 16, pse36 @ 17,
    _ : 18 + 1, clfsh @ 19, _ : 20 + 3, mmx @ 23, fxsr @ 24, sse @ 25, sse2 @ 26, _ : 27 + 1,
    htt @ 28, _ : 29 + 3 }

-- 05H.0
def monitor : Schema where
  eax := bit_layout% 32 { smallestMonitorLineSize : 0 + 16, _ : 16 + 16 }
  ebx := bit_layout% 32 { largestMonitorLineSize : 0 + 16, _ : 16 + 16 }
  ecx := bit_layout% 32 { monitorMwaitExtensions @ 0, interruptAsBreakEvent @ 1, _ : 2 + 30 }
  edx := reservedWord

-- 06H.0
def thermal : Schema where
  eax := bit_layout% 32 { _ : 0 + 2, alwaysRunningApicTimer @ 2, _ : 3 + 29 }
  ebx := reservedWord
  ecx := bit_layout% 32 { effFreq @ 0, _ : 1 + 31 }
  edx := reservedWord

-- 07H.0
def features0 : Schema where
  eax := bit_layout% 32 { maxSubleaf : 0 + 32 }
  ebx := bit_layout% 32 {
    fsgsbase @ 0, tscAdjust @ 1, _ : 2 + 1, bmi1 @ 3, _ : 4 + 1, avx2 @ 5, _ : 6 + 1, smep @ 7,
    bmi2 @ 8, erms @ 9, invpcid @ 10, _ : 11 + 1, pqm @ 12, _ : 13 + 2, pqe @ 15, avx512f @ 16,
    avx512dq @ 17, rdseed @ 18, adx @ 19, smap @ 20, avx512Ifma @ 21, _ : 22 + 1,
    clflushopt @ 23, clwb @ 24, _ : 25 + 3, avx512cd @ 28, sha @ 29, avx512bw @ 30,
    avx512vl @ 31 }
  ecx := bit_layout% 32 {
    _ : 0 + 1, avx512vbmi @ 1, umip @ 2, pku @ 3, ospke @ 4, _ : 5 + 1, avx512vbmi2 @ 6,
    cetSs @ 7, gfni @ 8, vaes @ 9, vpclmulqdq @ 10, avx512Vnni @ 11, avx512Bitalg @ 12,
    _ : 13 + 1, avx512Vpopcntdq @ 14, _ : 15 + 1, la57 @ 16, _ : 17 + 5, rdpid @ 22, _ : 23 + 1,
    buslocktrap @ 24, _ : 25 + 2, movdiri @ 27, movdir64b @ 28, _ : 29 + 3 }
  edx := bit_layout% 32 { _ : 0 + 23, avx512fp16 @ 23, _ : 24 + 4, l1dFlush @ 28, _ : 29 + 3 }

-- 07H.1
def features1 : Schema where
  eax := bit_layout% 32 {
    _ : 0 + 4, avxVnni @ 4, avx512Bf16 @ 5, _ : 6 + 11, fred @ 17, lkgs @ 18, _ : 19 + 4,
    avxIfma @ 23, _ : 24 + 8 }
  ebx := reservedWord
  ecx := reservedWord
  edx := bit_layout% 32 { _ : 0 + 4, avxVnniInt8 @ 4, avxNeConvert @ 5, _ : 6 + 26 }

-- 0DH.0
def xcr0 : Schema where
  eax := bit_layout% 32 { xcr0Low : 0 + 32 }
  ebx := bit_layout% 32 { enabledBytes : 0 + 32 }
  ecx := bit_layout% 32 { maximumBytes : 0 + 32 }
  edx := bit_layout% 32 { xcr0High : 0 + 32 }

-- 0DH.1
def xss : Schema where
  eax := bit_layout% 32 { xsaveopt @ 0, xsavec @ 1, xgetbv1 @ 2, xsaves @ 3, _ : 4 + 28 }
  ebx := bit_layout% 32 { compactedBytes : 0 + 32 }
  ecx := bit_layout% 32 { _ : 0 + 11, cetU @ 11, cetS @ 12, _ : 13 + 19 }
  edx := reservedWord

-- 0BH, subfunctions 0 (thread) and 1 (core)
def topology : Schema where
  eax := bit_layout% 32 { shiftRight : 0 + 5, _ : 5 + 27 }
  ebx := bit_layout% 32 { logicalProcessors : 0 + 16, _ : 16 + 16 }
  ecx := bit_layout% 32 { levelNumber : 0 + 8, levelType : 8 + 8, _ : 16 + 16 }
  edx := bit_layout% 32 { x2ApicId : 0 + 32 }

-- 0DH, state components. E.3.10 singles out YMM, CET and LWP.
def component (i : Nat) : Schema where
  eax := bit_layout% 32 { componentSize : 0 + 32 }
  ebx := bit_layout% 32 { componentOffset : 0 + 32 }
  ecx :=
    if i == 11 || i == 12 then bit_layout% 32 { compSup @ 0, _ : 1 + 31 }
    else if i == 2 || i == 62 then reservedWord else unlistedWord

-- 0FH and 10H, PQOS monitoring and enforcement
def monitoring : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 { maxRmid : 0 + 32 }
  ecx := reservedWord
  edx := bit_layout% 32 { _ : 0 + 1, l3Mon @ 1, _ : 2 + 30 }

def l3Monitoring : Schema where
  eax := bit_layout% 32 { ctrWidth : 0 + 8, overflowBit @ 8, _ : 9 + 23 }
  ebx := bit_layout% 32 { scaleFactor : 0 + 32 }
  ecx := bit_layout% 32 { maxRmidL3 : 0 + 32 }
  edx := bit_layout% 32 { occupancy @ 0, bandwidthEvent0 @ 1, bandwidthEvent1 @ 2, _ : 3 + 29 }

/-- The tables in E.3.13 and APM Vol. 2 §19.4.1 say EDX, the prose in
    §19.4.1 says EBX. Expose both readings without deciding support. -/
def allocation : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 { _ : 0 + 1, l3AllocProse @ 1, _ : 2 + 30 }
  ecx := reservedWord
  edx := bit_layout% 32 { _ : 0 + 1, l3AllocTable @ 1, _ : 2 + 30 }

def catL3 : Schema where
  eax := bit_layout% 32 { maskLengthMinusOne : 0 + 5, _ : 5 + 27 }
  ebx := bit_layout% 32 { sharingMask : 0 + 32 }
  ecx := bit_layout% 32 { _ : 0 + 2, cdp @ 2, _ : 3 + 29 }
  edx := bit_layout% 32 { maxCos : 0 + 16, _ : 16 + 16 }

-- 80000001H
def extendedFeatures : Schema where
  eax := bit_layout% 32 { signature : 0 + 32 }
  ebx := bit_layout% 32 { brandId : 0 + 16, _ : 16 + 12, pkgType : 28 + 4 }
  ecx := bit_layout% 32 {
    lahfSahf @ 0, cmpLegacy @ 1, svm @ 2, extApicSpace @ 3, altMovCr8 @ 4, lzcnt @ 5, sse4a @ 6,
    misalignSse @ 7, prefetchw @ 8, osvw @ 9, ibs @ 10, xop @ 11, skinit @ 12, wdt @ 13,
    _ : 14 + 1, lwp @ 15, fma4 @ 16, tce @ 17, _ : 18 + 3, tbm @ 21, topologyExtensions @ 22,
    perfCtrExtCore @ 23, perfCtrExtNB @ 24, _ : 25 + 1, dataBkptExt @ 26, perfTsc @ 27,
    perfCtrExtLLC @ 28, monitorx @ 29, addrMaskExt @ 30, _ : 31 + 1 }
  edx := bit_layout% 32 {
    fpu @ 0, vme @ 1, de @ 2, pse @ 3, tsc @ 4, msr @ 5, pae @ 6, mce @ 7, cx8 @ 8, apic @ 9,
    _ : 10 + 1, syscall @ 11, mtrr @ 12, pge @ 13, mca @ 14, cmov @ 15, pat @ 16, pse36 @ 17,
    _ : 18 + 2, nx @ 20, _ : 21 + 1, mmxExt @ 22, mmx @ 23, fxsr @ 24, ffxsr @ 25, page1GB @ 26,
    rdtscp @ 27, _ : 28 + 1, longMode @ 29, amd3DNowExt @ 30, amd3DNow @ 31 }

-- 80000005H
def amdL1CacheInfo : Schema where
  eax := bit_layout% 32 {
    l1ITlb2and4MSize : 0 + 8, l1ITlb2and4MAssociativity : 8 + 8, l1DTlb2and4MSize : 16 + 8,
    l1DTlb2and4MAssociativity : 24 + 8 }
  ebx := bit_layout% 32 {
    l1ITlb4KSize : 0 + 8, l1ITlb4KAssociativity : 8 + 8, l1DTlb4KSize : 16 + 8,
    l1DTlb4KAssociativity : 24 + 8 }
  ecx := bit_layout% 32 {
    l1DataLineSize : 0 + 8, l1DataLinesPerTag : 8 + 8, l1DataAssociativity : 16 + 8,
    l1DataSizeKB : 24 + 8 }
  edx := bit_layout% 32 {
    l1InstructionLineSize : 0 + 8, l1InstructionLinesPerTag : 8 + 8,
    l1InstructionAssociativity : 16 + 8, l1InstructionSizeKB : 24 + 8 }

-- 80000006H
def extendedCacheInfo : Schema where
  eax := bit_layout% 32 {
    l2ITlb2and4MSize : 0 + 12, l2ITlb2and4MAssociativity : 12 + 4, l2DTlb2and4MSize : 16 + 12,
    l2DTlb2and4MAssociativity : 28 + 4 }
  ebx := bit_layout% 32 {
    l2ITlb4KSize : 0 + 12, l2ITlb4KAssociativity : 12 + 4, l2DTlb4KSize : 16 + 12,
    l2DTlb4KAssociativity : 28 + 4 }
  ecx := bit_layout% 32 {
    l2LineSize : 0 + 8, l2LinesPerTag : 8 + 4, l2Associativity : 12 + 4, l2SizeKB : 16 + 16 }
  edx := bit_layout% 32 {
    l3LineSize : 0 + 8, l3LinesPerTag : 8 + 4, l3Associativity : 12 + 4, _ : 16 + 2,
    l3Size512KB : 18 + 14 }

-- 80000007H
def powerManagement : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 {
    mcaOverflowRecov @ 0, succor @ 1, hwa @ 2, scalableMca @ 3, _ : 4 + 11, mcaQueryMsr @ 15,
    _ : 16 + 16 }
  ecx := bit_layout% 32 { cpuPwrSampleTimeRatio : 0 + 32 }
  edx := bit_layout% 32 {
    ts @ 0, fid @ 1, vid @ 2, ttp @ 3, tm @ 4, _ : 5 + 1, steps100MHz @ 6, hwPstate @ 7,
    invariantTsc @ 8, cpb @ 9, effFreqRO @ 10, procFeedbackInterface @ 11,
    procPowerReporting @ 12, _ : 13 + 3, cppcPerfPriority @ 16, _ : 17 + 15 }

-- 80000008H
def addressWidth : Schema where
  eax := bit_layout% 32 {
    physicalAddressBits : 0 + 8, linearAddressBits : 8 + 8, guestPhysicalAddressBits : 16 + 8,
    _ : 24 + 8 }
  ebx := bit_layout% 32 {
    clzero @ 0, instRetCntMsr @ 1, rstrFpErrPtrs @ 2, invlpgb @ 3, rdpru @ 4, _ : 5 + 1, be @ 6,
    _ : 7 + 1, mcommit @ 8, wbnoinvd @ 9, _ : 10 + 2, ibpb @ 12, intWbinvd @ 13, ibrs @ 14,
    stibp @ 15, ibrsAlwaysOn @ 16, stibpAlwaysOn @ 17, ibrsPreferred @ 18, ibrsSameMode @ 19,
    eferLmsleUnsupported @ 20, invlpgbNestedPages @ 21, _ : 22 + 2, ssbd @ 24,
    ssbdVirtSpecCtrl @ 25, ssbdNotRequired @ 26, cppc @ 27, psfd @ 28, btcNo @ 29, ibpbRet @ 30,
    _ : 31 + 1 }
  ecx := bit_layout% 32 {
    threadsMinusOne : 0 + 8, _ : 8 + 4, apicIdSize : 12 + 4, perfTscSize : 16 + 2, _ : 18 + 14 }
  edx := bit_layout% 32 { invlpgbCountMax : 0 + 16, maxRdpruID : 16 + 16 }

-- 8000000AH
def svm : Schema where
  eax := bit_layout% 32 { svmRevision : 0 + 8, _ : 8 + 24 }
  ebx := bit_layout% 32 { asidCount : 0 + 32 }
  ecx := bit_layout% 32 {
    gaat @ 0, pw @ 1, vpw @ 2, guestPmcFiltering @ 3, pml @ 4, enhancedTlbi @ 5, x2avicExt @ 6,
    _ : 7 + 25 }
  edx := bit_layout% 32 {
    nestedPaging @ 0, lbrVirt @ 1, svml @ 2, nrips @ 3, tscRateMsr @ 4, vmcbClean @ 5,
    flushByAsid @ 6, decodeAssists @ 7, pmcVirt @ 8, _ : 9 + 1, pauseFilter @ 10, _ : 11 + 1,
    pauseFilterThreshold @ 12, avic @ 13, _ : 14 + 1, vmsaveVirt @ 15, vgif @ 16, gmet @ 17,
    x2AVIC @ 18, sssCheck @ 19, specCtrl @ 20, rogpt @ 21, _ : 22 + 1, hostMceOverride @ 23,
    tlbiCtl @ 24, vnmi @ 25, ibsVirt @ 26, extLvtAvicAccessChg @ 27, nestedVirtVmcbAddrChk @ 28,
    busLockThreshold @ 29, idleHltIntercept @ 30, _ : 31 + 1 }

-- 80000019H
def tlb1GB : Schema where
  eax := bit_layout% 32 {
    l1ITlb1GSize : 0 + 12, l1ITlb1GAssociativity : 12 + 4, l1DTlb1GSize : 16 + 12,
    l1DTlb1GAssociativity : 28 + 4 }
  ebx := bit_layout% 32 {
    l2ITlb1GSize : 0 + 12, l2ITlb1GAssociativity : 12 + 4, l2DTlb1GSize : 16 + 12,
    l2DTlb1GAssociativity : 28 + 4 }
  ecx := reservedWord
  edx := reservedWord

-- 8000001AH
def optimizations : Schema where
  eax := bit_layout% 32 { fp128 @ 0, movu @ 1, fp256 @ 2, fp512 @ 3, _ : 4 + 28 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- 8000001BH
def ibs : Schema where
  eax := bit_layout% 32 {
    ibsffv @ 0, fetchSam @ 1, opSam @ 2, rdWrOpCnt @ 3, opCnt @ 4, brnTrgt @ 5, opCntExt @ 6,
    ripInvalidChk @ 7, opBrnFuse @ 8, ibsFetchCtlExtd @ 9, _ : 10 + 1, ibsL3MissFiltering @ 11,
    ibsLoadLatencyFiltering @ 12, ibsDis @ 13, ibsFetchLatencyFiltering @ 14,
    ibsAddrBit63Filtering @ 15, ibsStrmStAndRmtSocket @ 16, ibsBufferV1 @ 17,
    ibsMemProfilerV1 @ 18, ibsUpdtdDtlbStats @ 19, _ : 20 + 12 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- 8000001CH
def lwp : Schema where
  eax := bit_layout% 32 {
    lwpAvail @ 0, lwpVAL @ 1, lwpIRE @ 2, lwpBRE @ 3, lwpDME @ 4, lwpCNH @ 5, lwpRNH @ 6,
    _ : 7 + 22, lwpCont @ 29, lwpPTSC @ 30, lwpInt @ 31 }
  ebx := bit_layout% 32 {
    lwpCbSize : 0 + 8, lwpEventSize : 8 + 8, lwpMaxEvents : 16 + 8, lwpEventOffset : 24 + 8 }
  ecx := bit_layout% 32 {
    lwpLatencyMax : 0 + 5, lwpDataAddress @ 5, lwpLatencyRnd : 6 + 3, lwpVersion : 9 + 7,
    lwpMinBufferSize : 16 + 8, _ : 24 + 4, lwpBranchPrediction @ 28, lwpIpFiltering @ 29,
    lwpCacheLevels @ 30, lwpCacheLatency @ 31 }
  edx := bit_layout% 32 {
    lwpAvailSupported @ 0, lwpVALSupported @ 1, lwpIRESupported @ 2, lwpBRESupported @ 3,
    lwpDMESupported @ 4, lwpCNHSupported @ 5, lwpRNHSupported @ 6, _ : 7 + 22,
    lwpContSupported @ 29, lwpPTSCSupported @ 30, lwpIntSupported @ 31 }

-- 8000001DH
def amdDeterministicCache : Schema where
  eax := bit_layout% 32 {
    cacheType : 0 + 5, cacheLevel : 5 + 3, selfInitializing @ 8, fullyAssociative @ 9,
    _ : 10 + 4, sharingMinusOne : 14 + 12, _ : 26 + 6 }
  ebx := bit_layout% 32 {
    lineBytesMinusOne : 0 + 12, partitionsMinusOne : 12 + 10, waysMinusOne : 22 + 10 }
  ecx := bit_layout% 32 { setsMinusOne : 0 + 32 }
  edx := bit_layout% 32 { lowerFlushNotGuaranteed @ 0, inclusiveCache @ 1, _ : 2 + 30 }

-- 8000001EH
def amdTopology : Schema where
  eax := bit_layout% 32 { extendedApicId : 0 + 32 }
  ebx := bit_layout% 32 { computeUnitId : 0 + 8, threadsPerUnitMinusOne : 8 + 8, _ : 16 + 16 }
  ecx := bit_layout% 32 { nodeId : 0 + 8, nodesMinusOne : 8 + 3, _ : 11 + 21 }
  edx := reservedWord

-- 8000001FH
def sev : Schema where
  eax := bit_layout% 32 {
    sme @ 0, sev @ 1, pageFlushMsr @ 2, sevEs @ 3, sevSnp @ 4, vmpl @ 5, rmpquery @ 6,
    vmplSSS @ 7, secureTsc @ 8, tscAuxVirtualization @ 9, hwEnfCacheCoh @ 10, host64Bit @ 11,
    restrictedInjection @ 12, alternateInjection @ 13, debugVirt @ 14, preventHostIbs @ 15,
    vte @ 16, vmgexitParameter @ 17, virtualTomMsr @ 18, ibsVirtGuestCtl @ 19,
    pmcVirtGuestCtl @ 20, rmpread @ 21, guestInterceptCtl @ 22, segmentedRmp @ 23,
    vmsaRegProt @ 24, smtProtection @ 25, secureAvic @ 26, allowedSevFeatures @ 27,
    svsmCommPageMsr @ 28, nestedVirtSnpMsr @ 29, hvInUseWrAllowed @ 30, ibpbOnEntry @ 31 }
  ebx := bit_layout% 32 {
    cbitPosition : 0 + 6, physAddrReduction : 6 + 6, numVMPL : 12 + 4, _ : 16 + 15,
    coherencySfwNo @ 31 }
  ecx := bit_layout% 32 { numEncryptedGuests : 0 + 32 }
  edx := bit_layout% 32 { minSevNoEsAsid : 0 + 32 }

-- 80000020H, sparse PQOS capability and resource IDs
def qos : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 {
    _ : 0 + 1, l3mbe @ 1, l3smbe @ 2, bmec @ 3, l3rr @ 4, abmc @ 5, sdciae @ 6,
    glbe @ 7, glsbe @ 8, plza @ 9, _ : 10 + 22 }
  ecx := reservedWord
  edx := reservedWord

def bandwidth (globalScope : Bool) : Schema where
  eax := bit_layout% 32 { bandwidthLength : 0 + 32 }
  ebx := if globalScope then bit_layout% 32 { multiplier : 0 + 16, _ : 16 + 16 }
         else reservedWord
  ecx := reservedWord
  edx := bit_layout% 32 { maxCos : 0 + 32 }

def bandwidthEvents : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 { eventCount : 0 + 8, _ : 8 + 24 }
  ecx := bit_layout% 32 {
    localFill @ 0, remoteFill @ 1, localNtWrite @ 2, remoteNtWrite @ 3,
    localSlowFill @ 4, remoteSlowFill @ 5, dirtyVictim @ 6, _ : 7 + 25 }
  edx := reservedWord

def assignableCounters : Schema where
  eax := bit_layout% 32 { ctrWidth : 0 + 8, overflowBit @ 8, _ : 9 + 23 }
  ebx := bit_layout% 32 { maxCounterId : 0 + 16, _ : 16 + 16 }
  ecx := bit_layout% 32 { selectCos @ 0, _ : 1 + 31 }
  edx := reservedWord

-- 80000021H
def amdFeatures2 : Schema where
  eax := bit_layout% 32 {
    noNestedDataBp @ 0, fsGsBaseWriteNotSerializing @ 1, lfenceAlwaysSerializing @ 2,
    smmPgCfgLock @ 3, _ : 4 + 1, verwClear @ 5, nullSelectClearsBase @ 6, upperAddressIgnore @ 7,
    automaticIBRS @ 8, noSmmCtlMSR @ 9, fastShortRepStosb @ 10, fastShortRepeCmpsb @ 11,
    preciseRetirePmc2Manual @ 12, prefetchCtlMsr @ 13, l2TlbSizeX32 @ 14, amdErmsb @ 15,
    opcode0F017Reclaim @ 16, cpuidUserDis @ 17, epsf @ 18, fastRepScasb @ 19, prefetchi @ 20,
    fp512Downgrade @ 21, _ : 22 + 1, avx512Bmm @ 23, eraps @ 24, _ : 25 + 2, sbpb @ 27,
    ibpbBrtype @ 28, srsoNo @ 29, srsoUserKernelNo @ 30, srsoMsrFix @ 31 }
  ebx := bit_layout% 32 { microcodePatchSize : 0 + 16, rapSize : 16 + 8, _ : 24 + 8 }
  ecx := bit_layout% 32 {
    _ : 0 + 1, tsaSqNo @ 1, tsaL1No @ 2, _ : 3 + 1, aspPatchAuth @ 4, sfsPatchLoad @ 5,
    _ : 6 + 2, btbCtxIsolation @ 8, _ : 9 + 1, sameFpWidthReporting @ 10, _ : 11 + 21 }
  edx := reservedWord

-- 80000022H
def amdPerfmon : Schema where
  eax := bit_layout% 32 { perfMonV2 @ 0, lbrStack @ 1, lbrAndPmcFreeze @ 2, _ : 3 + 29 }
  ebx := bit_layout% 32 {
    numPerfCtrCore : 0 + 4, lbrStackSize : 4 + 6, numPerfCtrNB : 10 + 6, _ : 16 + 16 }
  ecx := reservedWord
  edx := reservedWord

-- 80000023H
def multiKey : Schema where
  eax := bit_layout% 32 { memHmk @ 0, _ : 1 + 31 }
  ebx := bit_layout% 32 { maxMemHmkEncrKeyID : 0 + 16, _ : 16 + 16 }
  ecx := reservedWord
  edx := reservedWord

-- 80000025H
def sev2 : Schema where
  eax := bit_layout% 32 { minRmpSegSize : 0 + 6, maxRmpSegSize : 6 + 6, _ : 12 + 20 }
  ebx := bit_layout% 32 { numCachedSegments : 0 + 10, numSegReduction @ 10, _ : 11 + 21 }
  ecx := reservedWord
  edx := bit_layout% 32 { rmpOpt @ 0, enhSmtProtection @ 1, rmpDirty @ 2, _ : 3 + 29 }

-- 80000026H. Ranking and model fields apply only to the core level.
def topologyV2 (core : Bool) : Schema where
  eax := if core then bit_layout% 32 {
    shiftRight : 0 + 5, _ : 5 + 24, rankingAvailable @ 29, heterogeneous @ 30, asymmetric @ 31 }
    else bit_layout% 32 { shiftRight : 0 + 5, _ : 5 + 24, heterogeneous @ 30, asymmetric @ 31 }
  ebx := if core then bit_layout% 32 {
    logicalProcessors : 0 + 16, ranking : 16 + 8, nativeModel : 24 + 4, coreType : 28 + 4 }
    else bit_layout% 32 { logicalProcessors : 0 + 16 }
  ecx := topology.ecx
  edx := topology.edx

def schema? (id : PageId) (n : Nat) (w : CPUIDWords) : Option Schema :=
  match id, n with
  | .maximumBasic, _ | .extendedMaximum, _ => some Schema.vendor
  | .versionInfo, _ => some version
  | .monitor, _ => some monitor
  | .thermal, _ => some thermal
  | .structuredFeatures, 0 => some features0
  | .structuredFeatures, 1 => some features1
  | .topology, 0 => some topology
  | .topology, 1 =>
    some { topology with ebx := bit_layout% 32 { logicalCores : 0 + 16, _ : 16 + 16 } }
  | .xsave, 0 => some xcr0
  | .xsave, 1 => some xss
  | .xsave, i => if i ≤ 62 then some (component i) else none
  | .platformQuality, 0 => some monitoring
  | .platformQuality, 1 => some l3Monitoring
  | .allocation, 0 => some allocation
  | .allocation, 1 => some catL3
  | .brandString0, _ | .brandString1, _ | .brandString2, _ => some Schema.brand
  | .extendedFeatures, _ => some extendedFeatures
  | .amdL1CacheInfo, _ => some amdL1CacheInfo
  | .extendedCacheInfo, _ => some extendedCacheInfo
  | .powerManagement, _ => some powerManagement
  | .addressWidth, _ => some addressWidth
  | .svm, _ => some svm
  | .tlb1GB, _ => some tlb1GB
  | .optimizations, _ => some optimizations
  | .ibs, _ => some ibs
  | .lwp, _ => some lwp
  | .amdDeterministicCache, _ => some amdDeterministicCache
  | .amdTopology, _ => some amdTopology
  | .sev, _ => some sev
  | .amdQos, 0 => some qos
  | .amdQos, 1 | .amdQos, 2 => some (bandwidth false)
  | .amdQos, 3 => some bandwidthEvents
  | .amdQos, 5 => some assignableCounters
  | .amdQos, 7 | .amdQos, 8 => some (bandwidth true)
  | .amdFeatures2, _ => some amdFeatures2
  | .amdPerfmon, _ => some amdPerfmon
  | .multiKey, _ => some multiKey
  | .sev2, _ => some sev2
  | .amdTopologyV2, _ => some (topologyV2 (w.ecx &&& 0xff00 == 0x100))
  | _, _ => none

end Silmaril.X86.CPUID.Pages.AMD
