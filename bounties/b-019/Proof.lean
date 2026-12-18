import LeanBunker.Action

macro "finish" h:term : tactic => `(tactic|
  (unfold LeanBunker.Action.decode LeanBunker.Action.takeOpt at $h
   simp_all [Bind.bind, LeanSVM.SolanaM.bind, LeanSVM.SolanaM.require,
     LeanSVM.SolanaM.fail, LeanSVM.SolanaM.pure, Pure.pure, LeanSVM.loadU8,
     LeanSVM.loadU64, LeanSVM.rawLoadU8, LeanSVM.rawLoadU64,
     LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
     LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
     LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN,
     LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN,
     LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] at $h
   repeat' split at h <;> simp_all [SvmStep.ok.injEq] <;> omega))

open LeanSVM in
private theorem aux0 (p len : UInt64) (s s' : SvmState) (a : LeanBunker.ActionView)
    (htag : s.readU8 p = 0)
    (h : LeanBunker.Action.decode p len s = .ok a s') : a.tag = 0 ∧ len = 73 := by
  by_cases hlen1 : 1 ≤ len <;> by_cases hlen : len = 73 <;> finish h

open LeanSVM in
private theorem aux1 (p len : UInt64) (s s' : SvmState) (a : LeanBunker.ActionView)
    (htag : s.readU8 p = 1)
    (h : LeanBunker.Action.decode p len s = .ok a s') : a.tag = 1 ∧ len = 65 := by
  by_cases hlen1 : 1 ≤ len <;> by_cases hlen : len = 65 <;> finish h

open LeanSVM in
private theorem aux3 (p len : UInt64) (s s' : SvmState) (a : LeanBunker.ActionView)
    (htag : s.readU8 p = 3)
    (h : LeanBunker.Action.decode p len s = .ok a s') : a.tag = 3 ∧ len = 899 := by
  by_cases hlen1 : 1 ≤ len <;> by_cases hlen : len = 899 <;> finish h

open LeanSVM in
private theorem aux4 (p len : UInt64) (s s' : SvmState) (a : LeanBunker.ActionView)
    (htag : s.readU8 p = 4)
    (h : LeanBunker.Action.decode p len s = .ok a s') : a.tag = 4 ∧ len = 2 := by
  by_cases hlen1 : 1 ≤ len <;> by_cases hlen : len = 2 <;> finish h

open LeanSVM in
private theorem auxOther (p len : UInt64) (s s' : SvmState) (a : LeanBunker.ActionView)
    (h0 : s.readU8 p ≠ 0) (h1 : s.readU8 p ≠ 1) (h2 : s.readU8 p ≠ 2)
    (h3 : s.readU8 p ≠ 3) (h4 : s.readU8 p ≠ 4)
    (h : LeanBunker.Action.decode p len s = .ok a s') : False := by
  by_cases hlen1 : 1 ≤ len <;> finish h

open LeanSVM in
open LeanSVM in
private theorem bind_elim {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    (s s' : SvmState) (b : β) (h : (Bind.bind m f) s = .ok b s') :
    ∃ a s₁, m s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  cases hm : m s with
  | ok a s₁ => exact ⟨a, s₁, rfl, by simpa [Bind.bind, SolanaM.bind, hm] using h⟩
  | err e s₁ => simp [Bind.bind, SolanaM.bind, hm] at h

open LeanSVM in
private theorem require_elim (c : Prop) [Decidable c] (e : Err) (s s' : SvmState)
    (h : SolanaM.require c e s = .ok () s') : c ∧ s' = s := by
  unfold SolanaM.require at h
  split at h
  · simp [SolanaM.pure, SvmStep.ok.injEq] at h
    exact ⟨by assumption, h.symm⟩
  · simp [SolanaM.fail] at h

open LeanSVM in
private theorem loadU8_elim (p off : UInt64) (s s' : SvmState) (v : UInt8)
    (h : loadU8 p off s = .ok v s') : v = s.readU8 (p + off) ∧ s' = s := by
  simp only [loadU8, rawLoadU8, SolanaM.pure, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

open LeanSVM in
private theorem takeOpt_spec (p len off size : UInt64) (s s' : SvmState)
    (b : Bool) (voff noff : UInt64)
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (b, voff, noff) s') :
    (b = false ∧ s.readU8 (p + off) = 0 ∧ noff = off + 1 ∧ s' = s) ∨
    (b = true ∧ s.readU8 (p + off) = 1 ∧ voff = off + 1 ∧
      noff = off + 1 + size ∧ s' = s) := by
  unfold LeanBunker.Action.takeOpt at h
  by_cases hlt : off < len
  · by_cases hflag : s.readU8 (p + off) = 0
    · simp_all [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure,
        Pure.pure, loadU8, rawLoadU8, SvmStep.ok.injEq]
    · by_cases hflag1 : s.readU8 (p + off) = 1 ∧ off + 1 + size ≤ len
      · simp_all [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure,
          Pure.pure, loadU8, rawLoadU8, SvmStep.ok.injEq]
      · simp_all [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure,
          Pure.pure, loadU8, rawLoadU8, SvmStep.ok.injEq]
  · simp_all [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure,
      Pure.pure, loadU8, rawLoadU8, SvmStep.ok.injEq]

open LeanSVM in
private theorem aux2 (p len : UInt64) (s s' : SvmState) (a : LeanBunker.ActionView)
    (htag : s.readU8 p = 2)
    (h : LeanBunker.Action.decode p len s = .ok a s') :
    a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0) := by
  unfold LeanBunker.Action.decode at h
  cases hr : SolanaM.require (1 ≤ len) Err.invalidInstructionData s with
  | err e s₁ => simp [Bind.bind, SolanaM.bind, hr] at h
  | ok u s₁ =>
    simp only [Bind.bind, SolanaM.bind, hr] at h
    obtain ⟨-, rfl⟩ := require_elim _ _ _ _ hr
    cases ht : loadU8 p 0 s with
    | err e s₂ => simp [Bind.bind, SolanaM.bind, ht] at h
    | ok v s₂ =>
      simp only [Bind.bind, SolanaM.bind, ht] at h
      obtain ⟨rfl, rfl⟩ := loadU8_elim p 0 s s₂ v ht
      simp [htag, LeanBunker.Action.TAG_WITHDRAW,
        LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
        LeanBunker.Action.TAG_SET_LOCKUP] at h
      cases hx1 : LeanBunker.Action.takeOpt p len 33 8 s with
      | err e s₃ => simp [Bind.bind, SolanaM.bind, hx1] at h
      | ok r1 s₃ =>
        obtain ⟨b1, v1, o1⟩ := r1
        simp only [Bind.bind, SolanaM.bind, hx1] at h
        cases hx2 : LeanBunker.Action.takeOpt p len o1 8 s₃ with
        | err e s₄ => simp [Bind.bind, SolanaM.bind, hx2] at h
        | ok r2 s₄ =>
          obtain ⟨b2, v2, o2⟩ := r2
          simp only [Bind.bind, SolanaM.bind, hx2] at h
          cases hx3 : LeanBunker.Action.takeOpt p len o2 32 s₄ with
          | err e s₅ => simp [Bind.bind, SolanaM.bind, hx3] at h
          | ok r3 s₅ =>
            obtain ⟨b3, v3, o3⟩ := r3
            simp only [Bind.bind, SolanaM.bind, hx3] at h
            cases hreq : SolanaM.require (o3 == len) Err.invalidInstructionData s₅ with
            | err e s₆ => simp [Bind.bind, SolanaM.bind, hreq] at h
            | ok u s₆ =>
              simp only [Bind.bind, SolanaM.bind, hreq] at h
              obtain ⟨hlen, rfl⟩ := require_elim _ _ _ _ hreq
              have h1 := takeOpt_spec p len 33 8 s s₃ b1 v1 o1 hx1
              have h2 := takeOpt_spec p len o1 8 s₃ s₄ b2 v2 o2 hx2
              have h3 := takeOpt_spec p len o2 32 s₄ s₅ b3 v3 o3 hx3
              cases h1 <;> cases h2 <;> cases h3 <;>
                simp_all [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
                  LeanSVM.loadU64, LeanSVM.rawLoadU64, SvmStep.ok.injEq] <;>
                (first | (obtain ⟨rfl, rfl⟩ := h) | skip) <;> simp_all <;>
                (first | omega |
                  (constructor <;>
                    simp only [UInt64.add_assoc, show (8:UInt64)+8=16 from rfl,
                      show (35:UInt64)+16=51 from rfl, show (34:UInt64)+8=42 from rfl,
                      show (35:UInt64)+8=43 from rfl, show (35:UInt64)+0=35 from rfl,
                      show (34:UInt64)+0=34 from rfl, show (0:UInt64)+8=8 from rfl,
                      show (8:UInt64)+0=8 from rfl, show (0:UInt64)+0=0 from rfl] <;>
                    (first | assumption | exact h2.2.1 | exact h2.2.2.1 |
                      exact h3.2.1 | exact h3.2.2.1 | omega)) |
                  (simp only [UInt64.add_assoc, show (8:UInt64)+8=16 from rfl,
                      show (35:UInt64)+16=51 from rfl, show (34:UInt64)+8=42 from rfl,
                      show (35:UInt64)+8=43 from rfl, show (35:UInt64)+0=35 from rfl,
                      show (34:UInt64)+0=34 from rfl, show (0:UInt64)+8=8 from rfl,
                      show (8:UInt64)+0=8 from rfl, show (0:UInt64)+0=0 from rfl];
                    first | assumption | exact h2.2.1 | exact h2.2.2.1 |
                      exact h3.2.1 | exact h3.2.2.1 | omega))

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  by_cases h0 : s.readU8 p = 0
  · exact Or.inl (aux0 p len s s' a h0 h)
  by_cases h1 : s.readU8 p = 1
  · exact Or.inr (Or.inl (aux1 p len s s' a h1 h))
  by_cases h2 : s.readU8 p = 2
  · exact Or.inr (Or.inr (Or.inl (aux2 p len s s' a h2 h)))
  by_cases h3 : s.readU8 p = 3
  · exact Or.inr (Or.inr (Or.inr (Or.inl (aux3 p len s s' a h3 h))))
  by_cases h4 : s.readU8 p = 4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (aux4 p len s s' a h4 h))))
  exact absurd h (fun hh => auxOther p len s s' a h0 h1 h2 h3 h4 hh)
