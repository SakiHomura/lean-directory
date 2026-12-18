import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hmono : ∀ (l : List Memory.Region) (a n : Nat),
      l.any (fun r => r.isData && r.writable && r.contains a n) = true →
      l.any (fun r => r.isData && r.contains a n) = true := by
    intro l
    induction l with
    | nil =>
      intro a n h
      simp at h
    | cons r t ih =>
      intro a n h
      simp only [List.any_cons, Bool.or_eq_true] at h ⊢
      cases h with
      | inl hr =>
        left
        simp only [Bool.and_eq_true] at hr ⊢
        exact ⟨hr.1.1, hr.2⟩
      | inr ht =>
        right
        exact ih a n ht
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    hmono s.regions.regions _ _ writable
  have h16 : ∀ (mem : Memory.Mem) (addr val : Nat), val < 2 ^ 16 →
      Memory.readU16 (Memory.writeU16 mem addr val) addr = val := by
    intro mem addr val hlt
    unfold Memory.readU16
    show (Memory.writeU16 mem addr val).read addr % 256 +
        (Memory.writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
    rw [Memory.writeU16_read_at_0, Memory.writeU16_read_at_1]
    omega
  have hstx : step (.stx w dst off src) s =
      { s with
        mem := Memory.writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % (2 ^ (w.bytes * 8))) w,
        pc := s.pc + 1 } := by
    simp only [step]
    rw [if_pos writable]
  rw [hstx]
  have hldx : (step (.ldx w dst' src' off')
        { s with
          mem := Memory.writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % (2 ^ (w.bytes * 8))) w,
          pc := s.pc + 1 }).regs.get dst' =
      Memory.readByWidth
        (Memory.writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % (2 ^ (w.bytes * 8))) w)
        (effectiveAddr (s.regs.get dst) off) w := by
    simp only [step]
    rw [sameAddr, if_pos hrange]
    exact RegFile.get_set_self _ _ _ notFp
  rw [hldx]
  cases w with
  | byte =>
    exact Memory.readU8_writeU8_same _ _ _ (Nat.mod_lt _ (show 0 < 2 ^ 8 by decide))
  | half =>
    exact h16 _ _ _ (Nat.mod_lt _ (show 0 < 2 ^ 16 by decide))
  | word =>
    exact Memory.readU32_writeU32_same _ _ _ (Nat.mod_lt _ (show 0 < 2 ^ 32 by decide))
  | dword =>
    exact Memory.readU64_writeU64_same _ _ _ (Nat.mod_lt _ (show 0 < 2 ^ 64 by decide))
