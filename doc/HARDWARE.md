# Hardware model

The facts about the Xenon CPU and its system-on-chip (SoC) that [SPEC.md](SPEC.md) relies on
(assumptions A2–A6). They cannot be derived from hv.bin. Each section names its sources:
- **user**: stated by the project owner;
- **model**: a reference implementation of the memory encryption and a SoC register map, provided by
  the project owner (not part of this repository);
- **manual**: the IBM Cell Broadband Engine manuals (see the README at the repository root).

Where the sources say nothing about a register's function, this document gives only its name, and the
spec makes a conservative assumption instead.

## 1. Addresses (A2; user, manual)

The hypervisor runs in real mode: an effective address (EA) becomes a 42-bit real address (RA) without
page tables.

| EA bit 63 | RA |
|---|---|
| 1 | EA & (2^42 − 1) |
| 0 | (EA & (2^42 − 1)) \| HRMOR |

HRMOR = 0x100_0000_0000, set by the bootloader. RA bits above 41 have no known meaning.

## 2. Memory pathways (A3; user, model)

```
 RA bits  41..40     39..32        31..0
         selector    whitening w   physical address PA
```

| selector | pathway | encrypted | integrity-checked |
|---|---|---|---|
| 0 | raw | no | no |
| 1 | hashed | yes | yes |
| 2 | SoC registers (§4), not memory | n/a | n/a |
| 3 | crypted | yes | no |

- **Encryption** (model). Memory is encrypted in 16-byte blocks as `C = T ⊕ AES(P ⊕ T)`, where the tweak
  T is computed from a whitening key and the block's w and PA. The encryption also depends on the
  pathway: hashed and crypted encrypt the same (w, PA) differently (user). The keys are loaded into the
  SoC security engine (SECENG) by the bootloader before hv.bin runs (user).
- **Integrity** (user, model). For every 128-byte line of hashed memory a 16-bit keyed checksum, computed
  from the line's plaintext and ciphertext, is kept in on-chip SRAM (SECRAM). It is checked when the line
  is loaded from DRAM into the L2 cache; a mismatch locks up the CPU.

Consequences used by the spec:
1. Data depends on the whole triple (selector, w, PA): the same PA under another selector or whitening
   value holds unrelated data. Locations are therefore triples (SPEC §3.1).
2. Crypted memory has no integrity check, so the attacker can change it through a raw mapping of the
   same PA. Crypted memory is not secure (user): its data is never trusted or secret.
3. Hashed memory is assumed to give confidentiality and integrity. This idealises the 16-bit checksum.

### Where hv.bin lives (user, model)

hv.bin (256 KB) is loaded as hashed memory at PA = file offset; 64 KB page k uses w = 2k.

| hv.bin offset | w | RA |
|---|---|---|
| 0x00000–0x0ffff | 0 | 0x100_0000_0000–0x100_0000_ffff |
| 0x10000–0x1ffff | 2 | 0x102_0001_0000–0x102_0001_ffff |
| 0x20000–0x2ffff | 4 | 0x104_0002_0000–0x104_0002_ffff |
| 0x30000–0x3ffff | 6 | 0x106_0003_0000–0x106_0003_ffff |

## 3. Translation (A5, A6; user, manual)

- The TLB is software-managed (LPCR[TL] = 1): entries are installed by the HV's storage-interrupt
  handlers.
- The TLB registers (SPR 947, 948, 949) are shared by the two hardware threads of a core (Cell Handbook
  §4.2.7.5), so the refill path has to exclude its sibling thread ([SOFTWARE.md](SOFTWARE.md) §5).
- Writing PPE_TLB_VPN installs an entry atomically, from the last-written PPE_TLB_RPN and the LVPN
  field of PPE_TLB_Index, at the index last written (Handbook §4.2.7.4).
- Page size (Registers §12.1.11): VPN[2] = L selects a large page; then RPN[12] = LP selects one of the
  two large sizes configured in HID6[LB]; with L = 0 the page is 4 KB and RPN[12] is an address bit.
  The real page is RPN[41:12]. The configured sizes are 64 KB (LP = 0) and 16 MB (LP = 1) (user, A13).
- The kernel performs TLB shoot-down between cores and may withhold it.

## 4. SoC registers (A4; model, user)

Selector 2 reaches the SoC registers in its low part; the highest known register offset is below
0x7_0000. The high part mirrors raw physical MMIO (user).
Block map, with the names used in the register map:

| offset | size | block |
|---|---|---|
| 0x0_0000 | 0x10000 | SECROM |
| 0x1_0000 | 0x10000 | SECRAM (holds the hashed-memory checksums, §2) |
| 0x2_0000 | 0x4000 | SECOTP (eFuses) |
| 0x2_4000 | 0x2000 | SECENG (security engine; holds the memory-encryption keys, §2) |
| 0x2_6000 | 0x2000 | SECRNG |
| 0x2_8000 | 0x8000 | CBI (includes FSBDisplayAlterCommand, FSBDisplayAlterData) |
| 0x3_0000 | 4 × 0x8000 | FSB TTX, TRX, LTX, LRX |
| 0x5_0000 | 0x8000 | INTS |
| 0x6_0000 | 0x2000 | PMW, PRV |

Which of these the kernel must not be able to influence is a policy of the spec (SPEC §3.4).

## 5. Interrupts (A14; manual)

- A data storage interrupt (vector 0x300) sets SRR0 to the EA of the instruction that caused it and
  SRR1 from the MSR of the interrupted context (Handbook §9.5.3, Table 9-6, and the SRR0/SRR1
  register descriptions); `rfid` resumes at SRR0 with the MSR from SRR1. So an `rfid` with SRR0 and
  SRR1 unchanged resumes the interrupted context, with its own privilege, and an `rfid` with
  SRR1[HV] = 0 does not enter hypervisor state.
- The interrupt sets MSR[HV] to 1 if LPCR[LPES] = 0b00, and clears MSR[EE], MSR[IR] and MSR[DR]
  (Handbook Table 9-40): the handler runs in hypervisor real mode with external interrupts disabled.
- DABR and DABRX (data address breakpoints, which also raise a data storage interrupt) can only be
  accessed by the hypervisor (Handbook §11.2.4.7).
- Every system-caused interrupt is enabled only if MSR[EE] = 1 or MSR[HV] = 0: decrementer,
  hypervisor decrementer, external, system error, maintenance (system-caused), thermal management
  (Handbook §9.5). A system reset interrupt is caused by a reset signal (power-on, restart) or by an
  exception of a suspended thread (§9.5.1). A machine check enters vector 0x200.
- An alignment interrupt is raised by an integer load or store only if it is misaligned and in
  caching-inhibited storage, or for lmw/stmw/string instructions, lwarx/stwcx. and lha/lwa in
  caching-inhibited storage, misaligned lwarx/stwcx., and dcbz in caching-inhibited storage
  (§9.5.8). In real mode, data accesses above the HID6[RMSC] boundary are caching-inhibited if
  LPCR[RMI] = 1 (§4.2.8.2).

## 6. Cache-line zeroing (A1; manual, binutils)

- `dcbz` zeroes the 128-byte cache line containing its address (Handbook §6.1.6.4: "the DCache
  line size for the dcbz instruction is 128 bytes").
- `dcbzl` is the form of `dcbz` with bit 10 of the instruction word set (the L bit). It
  "signifies a 128-byte cache line zeroing" (B. Elliston, "[PPC] add dcbzl opcode for PPC970",
  binutils mailing list, April 2004,
  https://sourceware.org/pipermail/binutils/2004-April/034685.html; pointed to by the project
  owner). hv.bin uses only `dcbzl`.
