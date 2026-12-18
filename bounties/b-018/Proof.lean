import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have approve_approved_eq : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalApprove ms q member now = .ok q' →
      q'.approved = insertKeySorted member q.approved := by
    intro q q' member now h
    unfold proposalApprove at h
    split at h
    · cases h
    split at h
    · cases h
    cases hst : q.status with
    | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      rfl
    | _ => rw [hst] at h; cases h
  have reject_approved_eq : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalReject ms q member now = .ok q' →
      q'.approved = removeKey member q.approved := by
    intro q q' member now h
    unfold proposalReject at h
    split at h
    · cases h
    split at h
    · cases h
    cases hst : q.status with
    | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      rfl
    | _ => rw [hst] at h; cases h
  have reject_not_approved : ∀ (q q' : Proposal) (member : Pubkey) (now ts' : Int),
      proposalReject ms q member now = .ok q' →
      q'.status ≠ .approved ts' := by
    intro q q' member now ts' h hts
    unfold proposalReject at h
    split at h
    · cases h
    split at h
    · cases h
    cases hst : q.status with
    | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      dsimp only at hts
      split at hts
      · cases hts
      · cases hts
    | _ => rw [hst] at h; cases h
  have hcreate_fields : p0.approved = [] ∧ p0.rejected = [] ∧
      p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  have key : ∀ (vs : List (Bool × Pubkey × Int)) (q : Proposal),
      q.approved.Nodup →
      q.rejected.Nodup →
      (∀ k, k ∈ q.approved → k ∉ q.rejected) →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ ts', q.status = .approved ts' → ms.threshold ≤ q.approved.length) →
      ∀ r, vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q = .ok r →
      r.approved.Nodup ∧ r.rejected.Nodup ∧
        (∀ k, k ∈ r.approved → k ∉ r.rejected) ∧
        (∀ k ∈ r.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts', r.status = .approved ts' → ms.threshold ≤ r.approved.length) := by
    intro vs
    induction vs with
    | nil =>
      intro q hndA hndR hdisj hperm hthr r hr
      have hrq : q = r := by
        exact Except.ok.inj hr
      subst hrq
      exact ⟨hndA, hndR, hdisj, hperm, hthr⟩
    | cons v vs ih =>
      intro q hndA hndR hdisj hperm hthr r hr
      simp only [List.foldlM] at hr
      cases hv : v.1 with
      | true =>
        simp only [hv, ↓reduceIte] at hr
        cases hstep : proposalApprove ms q v.2.1 v.2.2 with
        | error e =>
          rw [hstep] at hr
          cases hr
        | ok q' =>
          rw [hstep] at hr
          dsimp only [bind, Except.bind] at hr
          obtain ⟨hndA', hndR', hdisj'⟩ :=
            LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
              ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
          have hperm' : ∀ k ∈ q'.approved,
              ms.memberHasPermission k .vote = true := by
            intro k hk
            rw [approve_approved_eq q q' v.2.1 v.2.2 hstep] at hk
            rw [LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
            cases hk with
            | inl hkm =>
              subst hkm
              exact (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
                ms q q' v.2.1 v.2.2 hstep).2
            | inr hka =>
              exact hperm k hka
          have hthr' : ∀ ts', q'.status = .approved ts' →
              ms.threshold ≤ q'.approved.length := by
            intro ts' hts
            exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
              ms q q' v.2.1 v.2.2 ts' hstep hts
          exact ih q' hndA' hndR' hdisj' hperm' hthr' r hr
      | false =>
        simp only [hv] at hr
        cases hstep : proposalReject ms q v.2.1 v.2.2 with
        | error e =>
          rw [hstep] at hr
          cases hr
        | ok q' =>
          rw [hstep] at hr
          dsimp only [bind, Except.bind] at hr
          obtain ⟨hndA', hndR', hdisj'⟩ :=
            LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
              ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
          have hperm' : ∀ k ∈ q'.approved,
              ms.memberHasPermission k .vote = true := by
            intro k hk
            rw [reject_approved_eq q q' v.2.1 v.2.2 hstep] at hk
            exact hperm k
              (LeanMultisig.Model.Proofs.mem_removeKey_imp v.2.1 k q.approved hk)
          have hthr' : ∀ ts', q'.status = .approved ts' →
              ms.threshold ≤ q'.approved.length := by
            intro ts' hts
            exact absurd hts (reject_not_approved q q' v.2.1 v.2.2 ts' hstep)
          exact ih q' hndA' hndR' hdisj' hperm' hthr' r hr
  obtain ⟨hA0, hR0, hst0⟩ := hcreate_fields
  obtain ⟨hnd, -, -, hperm, hthr⟩ := key votes p0
    (by rw [hA0]; exact List.nodup_nil)
    (by rw [hR0]; exact List.nodup_nil)
    (by intro k hk; rw [hA0] at hk; cases hk)
    (by intro k hk; rw [hA0] at hk; cases hk)
    (by intro ts' hts; rw [hst0] at hts; cases hts)
    p hrun
  exact ⟨hnd, hperm, hthr ts happ⟩
