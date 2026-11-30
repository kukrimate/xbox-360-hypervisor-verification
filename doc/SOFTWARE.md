# hv.bin behaviour

What hv.bin does, as read from its code (`data/pcode.json`), described to the level the
[spec](SPEC.md) needs. Bit 0 is the least significant bit. Addresses in backquotes are code addresses.
None of this is assumed by the proofs: the proofs are about the code itself, and the descriptions here
will be established as lemmas where the proofs need them.

## 1. Entry points and locks

- Interrupt vectors at `0x100`–`0x1800` (hv.bin page 0). The data and instruction storage interrupts
  `0x300` and `0x400` are the TLB refill handlers (§2).
- The syscall dispatcher at `0xc00` calls one of 120 syscall handlers through the table at `0x15fd0`.
- Locks: acquire `0x1b0` and release `0x1e0` (lwarx/stwcx. on the lock word). The paging structures
  (§3) are protected by the lock at RA 0x102_0001_6920; writers of the SLB tables (§3) hold the lock
  at RA 0x102_0001_62c0. The acquire's literal arguments are 13 lock words in image page 1, at
  offsets 0x62c0, 0x62c4, 0x65e0, 0x6610, 0x665c, 0x6668, 0x6920, 0x6978, 0x6a90, 0x6a98, 0x6ae0,
  0x6e50, 0x6e54 (`hv.lockWord`); one call site passes an argument (r7).
- Per-thread registers, set once by boot for thread t: HSPRG0 = 0x62_001b_0000 + 0x1000·t (this
  thread's block of the HV save page, `0x1934`) and HSPRG1 = 0x6a_01f6_0000 + 0x2000·t (this thread's
  block of the HV stack region, `0x1944`).

## 2. Address translation

The TLB is filled only by the refill handlers. A TLB entry (Cell registers manual, PPE_TLB_RPN and
PPE_TLB_VPN) holds the real page in RPN[41:12] and the control bits AC (9), R (8), C (7), W (6), I (5),
M (4), G (3), N (2), PP (1:0). Pages are 4 KB, or large: 64 KB, or 16 MB when LP = RPN[12] is set.

The handlers dispatch on MSR[PR] of the faulting context. In kernel mode (PR = 0) they dispatch on
EA[31:28] through the table at `0x8c0`; instruction faults are refilled only for segments 8 and 9, other
segments take the fault path `0x1634`. In user mode (PR = 1) they use `0x1390`. Faults that are not TLB
misses (bit 30 of DSISR for data faults, of SRR1 for instruction faults, clear) do not refill. Only the
low 32 bits of the EA are used. K is the 64 KB page that follows the one HSPRG0 points into
(PA = (HSPRG0[31:16] + 1) · 64K), read through the raw pathway.

### Kernel mode

| EA[31:28] | handler | entry read | valid if | page | translation |
|---|---|---|---|---|---|
| 0–3 | `0x1070` | L1: u32, raw, K + 4·EA[31:22]; L2: u32, raw, L1[28:12]·4K + 4·EA[21:12] | L1[0], L2[0] | 4 KB | raw, PA[31:12] = L2[31:12]; R C W I M G = L2[9:4]; N = 1; PP = L2[2:1] |
| 4–7 | `0x1248` | u32, raw, PA 0x1f70000 + 4·EA[29:16] | e[0] | 64 KB | raw, PA[31:13] = e[31:13]; R C W I M G = e[9:4]; N = 1; PP = e[2:1] |
| 7 (EA[29:16] = 0x3fff) | `0x1248` | none | always | 64 KB | fixed: SoC page 0x5_0000 (RA 0x200_0005_0000); R C I M G N = 1; PP = 0b10 |
| 8 | `0x12bc` | PTE[EA[28:16]] (index < 0x1000) | PTE & 0x8 | 64 KB | RA[41:16] = PTE[31:6] (sel, w, page); R C M = 1; N = PTE[2]; PP = 0b1·PTE[0] |
| 9 | `0x10c4` | PTE[EA[28:16]] (index ≥ 0x1000) and nibble n = NIB[EA[27:13]] >> 4·EA[12] | PTE & 0x8, n ≠ 0 | 4 KB | n ≥ 8: RA[41:16] = PTE[31:6]; 1 ≤ n < 8: raw, PA[29:16] = PTE[19:6]; both: PA[15:12] = EA[15:12]; R C M = 1; N = n[2]; PP = 0b1·n[0] |
| a–b | `0x12f0` | nibble n of byte K + 0x1000 + EA[28:17], selected by EA[16] | n ≠ 0 | 64 KB | raw, PA[28:16] = EA[28:16]; G = n[3]; I = n[2]; R C M N = 1; PP = n[1:0] |
| c–d | `0x1338` | nibble n of byte K + 0xc00 + EA[28:25], selected by EA[24] | n ≠ 0 | 16 MB | raw, PA[28:24] = EA[28:24]; G = n[3]; I = n[2]; R C M N = 1; PP = n[1:0] |
| e–f | `0x1124` | u32, raw, PA 0x1f80000 + 4·(EA + 0x1000)[28:12] | e[1:0] = 3 | 4 KB | raw, PA[28:12] = (EA + 0x1000)[28:12]; G = e[7]; I = e[6]; R C M N = 1; PP = e[5:4] |

### User mode (`0x1390`), data and instruction faults

- A context c = bit 1 of the u32 at HSPRG0 + 0x58 selects the context entry at RA 0x102_0001_0330 +
  16c: a root R (u64, +0) and attributes A (u64, +8). R = 0 faults. The segment type is
  t = (A >> (32 + 2·EA[31:28])) & 3; A[31:0] is placed in the VPN.
- t = 3, 16 MB pages: e = u32 at EA R[63:10]·EA[31:24]·R[1:0] + 0x400.
- t = 2, 64 KB pages: q = u16 at EA R[63:6]·EA[31:27]·R[0] + 0x800; e = u32, raw, q·8K + 4·EA[26:16].
- t < 2, 4 KB pages: q = u16 at EA R[63:10]·EA[31:23]·R[0]; e = u32, raw, q·8K + 4·EA[22:12].
- q = 0 or e = 0 faults. The translation is raw: PA[31:13] = e[31:13] for large pages (LP = 1 for
  16 MB, 0 for 64 KB), PA[31:12] = e[31:12] for 4 KB pages. The control bits are e[11:0], except that
  PP = 0b11 if e[2] = 0, and on a store fault with e[7] = 0 the handler sets C and writes e | 0x80 back
  to e's location.
- The EAs derived from R are used as given (real-mode addressing), so R chooses the pathway of the
  t = 3 entry, of q, and of the t = 3 write-back.
- R is written only by HvxCreateUserMode (syscall 0x1f, `0x31e60`): R = 0x8000_0000_0000_0000 + PA
  for a PA checked to be 4 KB-aligned and below 0x2000_0000 (`0x31cc0`–`0x31cd8`) and at least
  0x40000 (`0x29d8`), so every address derived from it is raw. HvxDeleteUserMode (0x20, `0x31ed4`)
  sets it to 0.

Every translation is raw (RA[41:32] = 0), except those of segments 8 and 9 and the fixed SoC page.

## 3. HV data

### Where the HV keeps its data
- The image: hv.bin pages 0–3 at w = 0, 2, 4, 6, PA 0–0x3ffff, hashed.
- The HV stacks: hashed, w = 0x6a, PA 0x1f60000 onwards.
- Further hashed regions at w = 0x64, 0x66, 0x68, 0x6c, 0x6e, 0x76, PA 0x1ee0000–0x1f6ffff. The PTE,
  NIB and PPT tables below lie in them; the region descriptors, user contexts and SLB tables lie in
  image page 1 (w = 2).
- The per-thread HV save page (KPCR): hashed, w = 0x62, PA 0x1b0000–0x1bffff, mapped read-write to the
  kernel at VA 0x801b0000 by boot.
- Crypted data, e.g. at EA 0x8000_0300_01ef_0000.

### Paging structures (hashed)
- `PTE[i]`, i < 0x2000: u32 at RA 0x168_01f5_0000 + 4i, for kernel VA 0x8000_0000 + i·64K.
  sel = bits 31:30, w = bits 29:22, page = bits 21:6 (PA = page · 64K). 0x8 valid; 0x4 → N and
  0x1 → PP (segment 8); 0x10 and 0x20 mark the first and last cell of an allocation (chain bookkeeping
  of the paging syscalls). The refill handlers do not read 0x2, 0x10 or 0x20.
- `NIB[j]`, j < 0x8000: u8 at RA 0x168_01f5_8000 + j: the 4 KB nibbles of segment 9 (low nibble for
  EA[12] = 0).
- `PPT[p]`, p < 0x2000: u16 at RA 0x16a_01f6_c000 + 2p, for physical 64K page p; 0x800 = in use.
- Region descriptors `D[k]`, k ∈ {0, 1}: 56 bytes at RA 0x102_0001_6680 + 56k (PTE-pointer bounds
  +0x0 / +0x8, size +0x14, cursor +0x18, digest +0x20, state byte +0x34).

### Other tables
- User contexts (§2): 2 × 16 bytes at RA 0x102_0001_0330.
- Per-context SLB tables: u64 entries at RA 0x102_0001_0130 + 8k, k < 64, in contexts of 16 entries;
  accessors `0x5d8` and `0x5ec`; written by syscalls 0x20 and 0x21 and by boot. The dispatcher reloads
  the SLB from them in loops (`0x9cc`, `0xac8`) that stop at an entry whose bits 15:12 are 0xf, without
  holding the lock.

## 4. Shared routines
zerochk `0x3570`, memcmp `0x23500`, memset `0xad20`, memcpy `0xa880`, linecopy `0xe14` (128-byte
lines), cache flush `0xd7c`, SHA `0x22db8`, AES key schedule `0x200f8`, AES block `0x20108`; the loader
uses RSA and SHA-1 in `0x2a7d0` and `0x2a120`.

Three routines in page 2 that the long handlers loop in (found in Lean, branch `lean`, SYM.md E24),
read from their
instructions:
- `0x23218` is RC4: the keystream generator over a 256-byte state at r3, with i and j at r3+0x100
  and r3+0x101, XORed into the r5 bytes at r4. It stores only to the state, i, j and the buffer.
- `0x29318` checks the status bytes of the block at r2+0x1_6b00 and returns 0xC800009D,
  0xC800009E or 0xC800009F accordingly. It then zeroes the block's 128 bytes.
- `0x2ad00` takes the lock at r2+0x1_6920 and selects descriptor r3 (r3 < 2) of the 0x38-byte
  table at r2+0x1_6680. If its state byte D+0x34 is 3 or 4 and the word at D+0x18 is 0, it either
  rewrites a byte range (D+0x35 bit 0 set) or sets bit 2 of each word from the pointer at D+0 up
  to the one at D+8. In both cases it sets the state to 0 and releases the lock. Its stores go
  through pointers held in HV data.

## 5. Sibling TLB-register lock (`0x1188`–`0x1244`)
The two threads of a core share the TLB registers. Before the SPR sequence 947 → 949 → 948, the refill
handler takes a two-flag lock at HSPRG1-derived addresses (flag[t] and flag[t^1], 0x40 apart): it
stores its own flag, executes `lwsync`, and loads the sibling's flag. These are the only writes of
PPE_TLB_Index (`0x11b8`), PPE_TLB_RPN (`0x11bc`) and PPE_TLB_VPN (`0x11c0`) in hv.bin: every refill path
installs its entry here, with the RPN in r1 from `0x1188` on.

## 6. Syscalls
Names: a syscall list for build 17559 provided by the project owner. They come from the development
build; in this retail build some syscalls are stubs that do nothing (user), marked below. Entry: the
address in the syscall table at `0x15fd0`. Far function: where the entry is a trampoline
(`li r11, offset; b 0x77c`), the function it reaches through the far-call table at `0xae80`.

| # | name | entry | far function | retail stub |
|---|---|---|---|---|
| 0x00 | HvxGetVersion | `0x1cc8` |  |  |
| 0x01 | HvxStartupProcessors | `0xc44` |  |  |
| 0x02 | HvxQuiesceProcessor | `0x8b40` |  |  |
| 0x03 | HvxFlushEntireTb | `0x1838` |  |  |
| 0x04 | HvxFlushSingleTb | `0x2510` |  |  |
| 0x05 | HvxRelocateAndFlush | `0x31b0` |  |  |
| 0x06 | HvxGetSpecialPurposeRegister | `0x2bb8` |  | returns 0 |
| 0x07 | HvxSetSpecialPurposeRegister | `0x2bb8` |  | returns 0 |
| 0x08 | HvxGetSocRegister | `0x2588` |  |  |
| 0x09 | HvxSetSocRegister | `0x26c8` |  |  |
| 0x0a | HvxSetTimebaseToZero | `0xc34` |  |  |
| 0x0b | HvxZeroPage | `0x2af0` |  |  |
| 0x0c | HvxFlushDcacheRange | `0x2a80` |  |  |
| 0x0d | HvxPostOutput | `0x2540` |  |  |
| 0x0e | HvxEnablePPUPerformanceMonitor | `0x177c` |  | returns 0 |
| 0x0f | HvxGetImagePageTableEntry | `0xb270` | `0x29be8` |  |
| 0x10 | HvxSetImagePageTableEntry | `0xb318` | `0x29c60` |  |
| 0x11 | HvxCreateImageMapping | `0xb180` | `0x2c990` |  |
| 0x12 | HvxMapImagePage | `0xb2e8` | `0x29cc0` |  |
| 0x13 | HvxCompleteImageMapping | `0xb178` | `0x29de8` |  |
| 0x14 | HvxLoadImageData | `0xb2e0` | `0x2a120` |  |
| 0x15 | HvxFinishImageDataLoad | `0xb258` | `0x2a410` |  |
| 0x16 | HvxStartResolveImports | `0xb330` | `0x2a560` |  |
| 0x17 | HvxResolveImports | `0xb2f0` | `0x2a7d0` |  |
| 0x18 | HvxXexUnk24 | `0xb338` | `0x2c800` |  |
| 0x19 | HvxXexUnk25 | `0xb310` | `0x2c8b8` |  |
| 0x1a | HvxFinishImageLoad | `0xb260` | `0x2ad00` |  |
| 0x1b | HvxAbandonImageLoad | `0xb170` | `0x2a0b0` |  |
| 0x1c | HvxUnmapImagePages | `0xb348` | `0x29eb0` |  |
| 0x1d | HvxUnmapImage | `0xb340` | `0x29f58` |  |
| 0x1e | HvxUnmapImageRange | `0xb350` | `0x2ae18` |  |
| 0x1f | HvxCreateUserMode | `0xb188` | `0x31c70` |  |
| 0x20 | HvxDeleteUserMode | `0xb190` | `0x31e80` |  |
| 0x21 | HvxFlushUserModeTb | `0xb268` | `0x31f28` |  |
| 0x22 | HvxSetPowerMode | `0x9370` |  |  |
| 0x23 | HvxShadowBoot | `0xb328` | `0x31c68` |  |
| 0x24 | HvxBlowFuses | `0xa560` |  |  |
| 0x25 | HvxFsbInterrupt | `0x27f0` |  |  |
| 0x26 | HvxLockL2 | `0x2910` |  |  |
| 0x27 | HvxDvdAuthBuildNVPage | `0xb198` | `0x250b8` |  |
| 0x28 | HvxDvdAuthVerifyNVPage | `0xb218` | `0x268a0` |  |
| 0x29 | HvxDvdAuthRecordAuthenticationPage | `0xb1e0` | `0x26a10` |  |
| 0x2a | HvxDvdAuthRecordXControl | `0xb1e8` | `0x26b10` |  |
| 0x2b | HvxDvdAuthGetAuthPage | `0xb1c0` | `0x27cf0` |  |
| 0x2c | HvxDvdAuthVerifyAuthPage | `0xb208` | `0x27298` |  |
| 0x2d | HvxDvdAuthGetNextLBAIndex | `0xb1d8` | `0x27928` |  |
| 0x2e | HvxDvdAuthVerifyLBA | `0xb210` | `0x27a70` |  |
| 0x2f | HvxDvdAuthClearDiscAuthInfo | `0xb1a0` | `0x251b8` |  |
| 0x30 | HvxKeysInitialize | `0x7698` |  |  |
| 0x31 | HvxKeysGetKeyProperties | `0x5088` |  |  |
| 0x32 | HvxKeysGetStatus | `0x5b38` |  |  |
| 0x33 | HvxKeysGenerateRandomKey | `0x7db0` |  |  |
| 0x34 | HvxKeysGetFactoryChallenge | `0x4250` |  |  |
| 0x35 | HvxKeysSetFactoryResponse | `0x7978` |  |  |
| 0x36 | HvxKeysSaveBootLoader | `0x42d8` |  |  |
| 0x37 | HvxKeysSaveKeyVault | `0x4f90` |  |  |
| 0x38 | HvxKeysSetKey | `0x7a90` |  |  |
| 0x39 | HvxKeysGetKey | `0x7ea0` |  |  |
| 0x3a | HvxKeysGetDigest | `0x50d8` |  |  |
| 0x3b | HvxKeysRsaPrvCrypt | `0x51b8` |  |  |
| 0x3c | HvxKeysHmacSha | `0x5518` |  |  |
| 0x3d | HvxKeysAesCbc | `0x55e0` |  |  |
| 0x3e | HvxKeysDes2Cbc | `0x5778` |  |  |
| 0x3f | HvxKeysDesCbc | `0x58e8` |  |  |
| 0x40 | HvxKeysObscureKey | `0x5a20` |  |  |
| 0x41 | HvxKeysSaveSystemUpdate | `0x5b40` |  |  |
| 0x42 | HvxKeysExecute | `0x5f68` |  |  |
| 0x43 | HvxDvdAuthTestMode | `0xb200` | `0x25708` |  |
| 0x44 | HvxEnableTimebase | `0x8d88` |  |  |
| 0x45 | HvxHdcpCalculateMi | `0xb288` | `0x29648` |  |
| 0x46 | HvxHdcpCalculateAKsvSignature | `0xb278` | `0x29660` |  |
| 0x47 | HvxHdcpCalculateBKsvSignature | `0xb280` | `0x29668` |  |
| 0x48 | HvxSetRevocationList | `0xb320` | `0x2d0f8` |  |
| 0x49 | HvxEncryptedAllocationReserve | `0xb230` | `0x2b178` |  |
| 0x4a | HvxEncryptedAllocationMap | `0xb220` | `0x2b300` |  |
| 0x4b | HvxEncryptedAllocationUnmap | `0xb238` | `0x2b408` |  |
| 0x4c | HvxEncryptedAllocationRelease | `0xb228` | `0x2b4c8` |  |
| 0x4d | HvxEncryptedSweepAddressRange | `0xb240` | `0x2b5c0` |  |
| 0x4e | HvxKeysExCreateKeyVault | `0x6240` |  |  |
| 0x4f | HvxKeysExLoadKeyVault | `0x62c0` |  |  |
| 0x50 | HvxKeysExSaveKeyVault | `0x63c0` |  |  |
| 0x51 | HvxKeysExSetKey | `0x6498` |  |  |
| 0x52 | HvxKeysExGetKey | `0x65e8` |  |  |
| 0x53 | HvxGetUpdateSequence | `0x6738` |  |  |
| 0x54 | HvxSecurityInitialize | `0x68d8` |  |  |
| 0x55 | HvxSecurityLoadSettings | `0x6a50` |  |  |
| 0x56 | HvxSecuritySaveSettings | `0x6968` |  |  |
| 0x57 | HvxSecuritySetDetected | `0x6bb0` |  |  |
| 0x58 | HvxSecurityGetDetected | `0x6c48` |  |  |
| 0x59 | HvxSecuritySetActivated | `0x6c98` |  |  |
| 0x5a | HvxSecurityGetActivated | `0x6d08` |  |  |
| 0x5b | HvxSecuritySetStat | `0x6d58` |  |  |
| 0x5c | HvxGetProtectedFlags | `0x6dc8` |  |  |
| 0x5d | HvxSetProtectedFlag | `0x6dd8` |  |  |
| 0x5e | HvxDvdAuthGetAuthResults | `0xb1c8` | `0x25760` |  |
| 0x5f | HvxDvdAuthSetDriveAuthResult | `0xb1f8` | `0x258a8` |  |
| 0x60 | HvxDvdAuthSetDiscAuthResult | `0xb1f0` | `0x258f0` |  |
| 0x61 | HvxImageTransformImageKey | `0xb2a0` | `0x2b6d8` |  |
| 0x62 | HvxImageXexHeader | `0xb2b0` | `0x2ba08` |  |
| 0x63 | HvxRevokeLoad | `0xb2f8` | `0x2dc90` |  |
| 0x64 | HvxRevokeSave | `0xb300` | `0x2de70` |  |
| 0x65 | HvxRevokeUpdate | `0xb308` | `0x2dfe0` |  |
| 0x66 | HvxDvdAuthGetMediaId | `0xb1d0` | `0x25a90` |  |
| 0x67 | HvxXexActivationGetNonce | `0xb358` | `0x30170` |  |
| 0x68 | HvxXexActivationSetLicense | `0xb360` | `0x301c0` |  |
| 0x69 | HvxXexActivationVerifyOwnership | `0xb368` | `0x30360` |  |
| 0x6a | HvxIptvSetBoundaryKey | `0xb2c8` | `0x309f8` |  |
| 0x6b | HvxIptvSetSessionKey | `0xb2d0` | `0x30b70` |  |
| 0x6c | HvxIptvVerifyOmac1Signature | `0xb2d8` | `0x30d28` |  |
| 0x6d | HvxIptvGetAesCtrTransform | `0xb2b8` | `0x30ea8` |  |
| 0x6e | HvxIptvGetSessionKeyHash | `0xb2c0` | `0x31048` |  |
| 0x6f | HvxImageDvdEmulationMode | `0xb290` | `0x2bb10` |  |
| 0x70 | HvxImageUserMode | `0xb2a8` | `0x2bb38` | returns 0xc8004007 |
| 0x71 | HvxImageShim | `0xb298` | `0x2be60` |  |
| 0x72 | HvxExpansionInstall | `0xb250` | `0x30710` |  |
| 0x73 | HvxExpansionCall | `0xb248` | `0x30970` |  |
| 0x74 | HvxDvdAuthFwcr | `0xb1b8` | `0x26278` |  |
| 0x75 | HvxDvdAuthFcrt | `0xb1b0` | `0x267b8` |  |
| 0x76 | HvxDvdAuthEx | `0xb1a8` | `0x29528` |  |
| 0x77 | HvxTest | `0x2bb8` |  | returns 0 |
