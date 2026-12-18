import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hinit : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 :=
    initialized
  have keyCheck : ∀ p1 p2 : Ptr,
      pubkeyEq p1 p2 state =
        .ok (decide (readPubkey state p1 = readPubkey state p2)) state :=
    fun p1 p2 => (pubkeyEq_ok_iff p1 p2 _ state state).mpr ⟨rfl, rfl⟩
  obtain ⟨after1, hnext⟩ : ∃ after1,
      AccountView.nextCursor authority state = .ok after1 state :=
    ⟨_, (nextCursor_ok_iff authority _ state state).mpr ⟨rfl, rfl⟩⟩
  by_cases hcount : state.readU64 input = 2
  · have hskip : Input.skipAccounts after1 0 = SolanaM.pure after1 := by
      unfold Input.skipAccounts
      simp [SolanaM.pure, Pure.pure]
    have second' : AccountView.nextCursor (input + 8) state = .ok authority state := second
    have hparse : Input.parse2 input state =
        .ok (Input.firstAccount input, authority,
          { ptr := after1 + 8, len := state.readU64 after1 },
          after1 + 8 + state.readU64 after1) state := by
      simp [Input.parse2, Input.numAccounts, Input.firstAccount, rawLoadU64,
        Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, Pure.pure,
        hcount, second', hnext, hskip]
    by_cases hixlen : state.readU64 after1 = 24
    · by_cases hdupq : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
      · by_cases hdupa : state.readU8 authority = ABI.nonDupMarker
        · by_cases hwrit :
              state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
          · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
              Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
              SolanaM.fail, SolanaM.runEntry, hcount, hparse, hixlen,
              AccountView.requireNonDup, AccountView.requireWritable,
              AccountView.isWritable, hdupq, hdupa, hwrit,
              Err.invalidAccountData] at accepted
          · by_cases hsign :
                state.readU8 (authority + ABI.accIsSignerOffset) = 0
            · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount, hparse,
                hixlen, AccountView.requireNonDup, AccountView.requireWritable,
                AccountView.requireSigner, AccountView.isWritable,
                AccountView.isSigner, hdupq, hdupa, hwrit, hsign,
                Err.missingRequiredSignature] at accepted
            · by_cases howner :
                  readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
                    readPubkey state (after1 + 8 + 24)
              · by_cases hsize :
                    state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = 72
                · by_cases hop : state.readU64 (after1 + 8) = 1
                  · by_cases hqsign :
                        state.readU8
                          (Input.firstAccount input + ABI.accIsSignerOffset) = 0
                    · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                        Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                        SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount,
                        hparse, hixlen, AccountView.requireNonDup,
                        AccountView.requireWritable, AccountView.requireSigner,
                        AccountView.isWritable, AccountView.isSigner,
                        requireKeyEq, keyCheck, AccountView.dataLen, loadU64,
                        hdupq, hdupa, hwrit, hsign, howner, hsize, hop,
                        initializeQuota, AccountView.readDataU64, hinit, hqsign,
                        Err.missingRequiredSignature] at accepted
                    · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                        Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                        SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount,
                        hparse, hixlen, AccountView.requireNonDup,
                        AccountView.requireWritable, AccountView.requireSigner,
                        AccountView.isWritable, AccountView.isSigner,
                        requireKeyEq, keyCheck, AccountView.dataLen, loadU64,
                        hdupq, hdupa, hwrit, hsign, howner, hsize, hop,
                        initializeQuota, AccountView.readDataU64, hinit, hqsign,
                        Err.accountAlreadyInitialized] at accepted
                  · by_cases hop2 : state.readU64 (after1 + 8) = 2
                    · by_cases hkey :
                          readPubkey state
                              (AccountView.dataPtr (Input.firstAccount input) +
                                authorityOffset) =
                            readPubkey state (AccountView.keyPtr authority)
                      · exact ⟨hsign, hkey⟩
                      · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                          Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                          SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount,
                          hparse, hixlen, AccountView.requireNonDup,
                          AccountView.requireWritable, AccountView.requireSigner,
                          AccountView.isWritable, AccountView.isSigner,
                          requireKeyEq, keyCheck, AccountView.dataLen, loadU64,
                          hdupq, hdupa, hwrit, hsign, howner, hsize, hop, hop2,
                          reserveQuota, AccountView.readDataU64, hinit, hkey,
                          Err.incorrectProgramId] at accepted
                    · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                        Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                        SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount,
                        hparse, hixlen, AccountView.requireNonDup,
                        AccountView.requireWritable, AccountView.requireSigner,
                        AccountView.isWritable, AccountView.isSigner,
                        requireKeyEq, keyCheck, AccountView.dataLen, loadU64,
                        hdupq, hdupa, hwrit, hsign, howner, hsize, hop, hop2,
                        Err.invalidInstructionData] at accepted
                · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                    SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount,
                    hparse, hixlen, AccountView.requireNonDup,
                    AccountView.requireWritable, AccountView.requireSigner,
                    AccountView.isWritable, AccountView.isSigner,
                    requireKeyEq, keyCheck, AccountView.dataLen, loadU64,
                    hdupq, hdupa, hwrit, hsign, howner, hsize,
                    Err.invalidAccountData] at accepted
              · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                  Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                  SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount,
                  hparse, hixlen, AccountView.requireNonDup,
                  AccountView.requireWritable, AccountView.requireSigner,
                  AccountView.isWritable, AccountView.isSigner,
                  requireKeyEq, keyCheck, hdupq, hdupa, hwrit, hsign, howner,
                  Err.illegalOwner] at accepted
        · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
            Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
            SolanaM.fail, SolanaM.runEntry, hcount, hparse, hixlen,
            AccountView.requireNonDup, hdupq, hdupa,
            Err.invalidAccountData] at accepted
      · simp [entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
          Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
          SolanaM.fail, SolanaM.runEntry, hcount, hparse, hixlen,
          AccountView.requireNonDup, hdupq, Err.invalidAccountData] at accepted
    · simp [entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, Pure.pure,
        SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
        SolanaM.runEntry, hcount, hparse, hixlen,
        Err.invalidInstructionData] at accepted
  · simp [entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.fail, SolanaM.runEntry, hcount,
      Err.invalidArgument] at accepted
