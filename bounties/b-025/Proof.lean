import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have hrem0 : ∀ (q : Pool) (sh : Nat),
      (removeLiq q sh).2.1 = min sh q.shares * q.r0 / q.shares := by
    intro q sh
    simp [removeLiq]
  have hrem1 : ∀ (q : Pool) (sh : Nat),
      (removeLiq q sh).2.2 = min sh q.shares * q.r1 / q.shares := by
    intro q sh
    simp [removeLiq]
  rw [hrem0, hrem1]
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have hq0 : (addLiq p a0 a1).1.r0 = a0 := by
      simp [addLiq, hs, hr0]
    have hq1 : (addLiq p a0 a1).1.r1 = a1 := by
      simp [addLiq, hs, hr1]
    have hqsh : (addLiq p a0 a1).1.shares = Nat.sqrt (a0 * a1) := by
      simp [addLiq, hs]
    have hmint : (addLiq p a0 a1).2 = Nat.sqrt (a0 * a1) := by
      simp [addLiq, hs]
    rw [hmint, hq0, hq1, hqsh, Nat.min_eq_left (Nat.le_refl _)]
    by_cases hm : Nat.sqrt (a0 * a1) = 0
    · rw [hm]
      simp
    · have hmpos : 0 < Nat.sqrt (a0 * a1) := Nat.pos_of_ne_zero hm
      constructor
      · have h : Nat.sqrt (a0 * a1) * a0 / Nat.sqrt (a0 * a1) = a0 :=
          Nat.mul_div_cancel_left a0 hmpos
        omega
      · have h : Nat.sqrt (a0 * a1) * a1 / Nat.sqrt (a0 * a1) = a1 :=
          Nat.mul_div_cancel_left a1 hmpos
        omega
  · have hq0 : (addLiq p a0 a1).1.r0 = p.r0 + a0 := by
      simp [addLiq, hs]
    have hq1 : (addLiq p a0 a1).1.r1 = p.r1 + a1 := by
      simp [addLiq, hs]
    have hqsh : (addLiq p a0 a1).1.shares =
        p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := by
      simp [addLiq, hs]
    have hmint : (addLiq p a0 a1).2 =
        min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := by
      simp [addLiq, hs]
    have hm0le : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤
        a0 * p.shares / p.r0 :=
      Nat.min_le_left _ _
    have hm1le : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤
        a1 * p.shares / p.r1 :=
      Nat.min_le_right _ _
    have key0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0 ≤
        a0 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul hm0le (Nat.le_refl p.r0))
        (Nat.div_mul_le_self _ _)
    have key1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1 ≤
        a1 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul hm1le (Nat.le_refl p.r1))
        (Nat.div_mul_le_self _ _)
    rw [hmint, hq0, hq1, hqsh]
    generalize hm_def : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    rw [hm_def] at key0 key1
    have hmin_eq : min m (p.shares + m) = m :=
      Nat.min_eq_left (by omega)
    rw [hmin_eq]
    constructor
    · apply Nat.div_le_of_le_mul
      have hcomm : p.shares * a0 = a0 * p.shares := Nat.mul_comm _ _
      rw [Nat.mul_add, Nat.add_mul]
      omega
    · apply Nat.div_le_of_le_mul
      have hcomm : p.shares * a1 = a1 * p.shares := Nat.mul_comm _ _
      rw [Nat.mul_add, Nat.add_mul]
      omega

