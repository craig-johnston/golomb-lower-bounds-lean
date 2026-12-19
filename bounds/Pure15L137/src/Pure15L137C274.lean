import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1103 : Forces 15 137 8 [1,0,0,0,0,0,4,0,6,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebae98a49729072689e6962882),(2,p 0xebab96a49525072279a4922082),(2,p 0xeaea94a49321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step3006 : Forces 15 137 10 [1,7,0,0,0,0,4,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7346 : Forces 15 137 11 [1,7,9,0,0,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step7347 : Forces 15 137 11 [1,7,9,10,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(96,p 0x1d75d39492e5a0e55320a40e51872883942),(385,p 0x1d75d2d492a520e4cf1ca40c51852882942),(384,p 0x75d5cb524a9483913c62902946),(385,p 0x3aeae5a9254941c89e2948),(192,p 0x3acae52924c841c79a2948)] ?_
  decide +kernel

theorem step16341 : Forces 15 137 12 [1,7,9,0,10,0,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16342 : Forces 15 137 12 [1,7,9,11,10,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16343 : Forces 15 137 12 [1,7,9,0,10,11,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(482,p 0xebae9ca4972d0714830941478e41872083902),(301,p 0x75d5cb524992838841858841842082102),(60,p 0x3acaa52924c841c2108),(663,p 0x3abaa52924c841c2108),(60,p 0xeaea94a4884202108)] ?_
  decide +kernel

theorem step16344 : Forces 15 137 12 [1,7,9,0,10,0,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step16345 : Forces 15 137 12 [1,7,9,0,10,0,4,0,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step16346 : Forces 15 137 12 [1,7,9,0,10,0,4,0,6,0,11,0,3,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d39492e5a0e54931478e41862083102),(1,p 0xe9cc59d35492e5a0e4c931478c41852082902),(1,p 0xe9cc5972d492a4a0e44731458a41842082102),(2,p 0xe9cc5972d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step16347 : Forces 15 137 12 [1,7,9,0,10,0,4,0,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7348 : Forces 15 137 11 [1,7,9,0,10,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16342⟩, True.intro⟩, step16343⟩, True.intro⟩, step16344⟩, True.intro⟩, step16345⟩, step16346⟩, step16347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7349 : Forces 15 137 11 [1,7,9,0,0,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0x1d75d39492e5a0e29062688e41872083902),(281,p 0x1d75d39492e5a0e29062678e41862083102),(140,p 0x1d7572d492a4a0e25061e58841842082102),(386,p 0x1d7572d49264a0e21061e58841842082102),(71,p 0xeaea94a49321071a2108),(386,p 0xeaea94a4912107162108)] ?_
  decide +kernel

theorem step7350 : Forces 15 137 11 [1,7,9,0,0,0,4,10,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step7351 : Forces 15 137 11 [1,7,9,0,0,0,4,0,6,10,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step7352 : Forces 15 137 11 [1,7,9,0,0,0,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step7353 : Forces 15 137 11 [1,7,9,0,0,0,4,0,6,0,0,10,3,2] [] Required := by
  refine priced 10000 [(750,p 0xeb25a9254941c89e58a41842082102),(500,p 0xeae5a924c941c79e58841842082102),(83,p 0xbaa52924c941c79a58841842082102),(667,p 0x2ea94a49321071e6922106),(83,p 0x2ea94a49321071e5922106),(167,p 0xbaa529221081e5922106),(750,p 0x2ea94a4884207962108)] ?_
  decide +kernel

theorem step3007 : Forces 15 137 10 [1,7,9,0,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7347⟩, step7348⟩, step7349⟩, True.intro⟩, step7350⟩, True.intro⟩, step7351⟩, step7352⟩, step7353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3008 : Forces 15 137 10 [1,7,0,9,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(312,p 0x3aeba629254a41c99e39482c518828c2),(313,p 0x3aeb65a9254a41c99e39482c518828c2),(625,p 0x3aeb25a9254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step7354 : Forces 15 137 11 [1,7,0,0,9,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16348 : Forces 15 137 12 [1,7,10,0,9,0,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16349 : Forces 15 137 12 [1,7,10,11,9,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16350 : Forces 15 137 12 [1,7,10,0,9,11,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(482,p 0xebae9ca4972d0714830941478e41872083902),(301,p 0x75d5cb524992838841858841842082102),(60,p 0x3acaa52924c841c2108),(663,p 0x3abaa52924c841c2108),(60,p 0xeaea94a4884202108)] ?_
  decide +kernel

theorem step16351 : Forces 15 137 12 [1,7,10,0,9,0,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step16352 : Forces 15 137 12 [1,7,10,0,9,0,4,0,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step16353 : Forces 15 137 12 [1,7,10,0,9,0,4,0,6,0,11,0,3,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d39492e5a0e54931478e41862083102),(1,p 0xe9cc59d35492e5a0e4c931478c41852082902),(1,p 0xe9cc5972d492a4a0e44731458a41842082102),(2,p 0xe9cc5972d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step16354 : Forces 15 137 12 [1,7,10,0,9,0,4,0,6,0,0,11,3,2] [] Required := by
  refine priced 10000 [(864,p 0x75d31492a520e4c831478a41852082902),(124,p 0x1d5ca524992838f1cc5162106),(247,p 0x1954a524992838f1cc5162106),(246,p 0x5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step7355 : Forces 15 137 11 [1,7,10,0,9,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16349⟩, True.intro⟩, step16350⟩, True.intro⟩, step16351⟩, True.intro⟩, step16352⟩, step16353⟩, step16354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7356 : Forces 15 137 11 [1,7,0,10,9,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x1d75d31492e520e4c8314398834518828c2),(257,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7357 : Forces 15 137 11 [1,7,0,0,9,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(460,p 0x1d75d39492e5a0e29061282913c718838c2),(574,p 0xebab94a493250710830b24318818c2),(115,p 0x75d5ca524990838b24318818c2),(115,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7358 : Forces 15 137 11 [1,7,0,0,9,0,4,10,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x1d75d2d4916a40a51c992628f2c518828c2),(323,p 0x1d75d2d4914a40a51c990628d2c518828c2),(322,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step7359 : Forces 15 137 11 [1,7,0,0,9,0,4,0,6,10,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1d74e5a872d25cb41ca92628f3c518828c2),(1,p 0x1d74e5a872d25ca41ca92628f34518828c2),(1,p 0x1d74e5a862d25ca41c990628f34518828c2),(1,p 0x1d74e5a862d254a41c990628f2c518828c2),(2,p 0x3a5ad64c841c78c628b24318818c2)] ?_
  decide +kernel

theorem step7360 : Forces 15 137 11 [1,7,0,0,9,0,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 10001 [(135,p 0x1d398b3a72925ca41c992628f34518828c2),(676,p 0x1d398b3a62925ca41c992628f34518828c2),(270,p 0x1d398b2e52924c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step7361 : Forces 15 137 11 [1,7,0,0,9,0,4,0,6,0,0,10,3,2] [] Required := by
  refine priced 10000 [(864,p 0xeba629254a41c990628f2c518828c2),(124,p 0xeae52924c941c78e628b24318818c2),(247,p 0xcaa52924c941c78e628b24318818c2),(246,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3009 : Forces 15 137 10 [1,7,0,0,9,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7355⟩, step7356⟩, True.intro⟩, step7357⟩, True.intro⟩, step7358⟩, True.intro⟩, step7359⟩, step7360⟩, step7361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3010 : Forces 15 137 10 [1,7,0,0,0,9,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(128,p 0x3aeba72925cb41c520c4d13c718838c2),(383,p 0x3aeba72925ca41c520c4cf3c518828c2),(337,p 0x3aeae5a9254941c4a0c3cd24418820c2),(197,p 0x3aeae52924c941c420c3cb24418820c2),(24,p 0x1d5d5294926420e3491c318818c2),(197,p 0x75754a52442102c91c318818c2)] ?_
  decide +kernel

theorem step3011 : Forces 15 137 10 [1,7,0,0,0,0,4,9,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0x3aeba62922d4814a3934cf2c518828c2),(98,p 0x3aeb25a922d4814a39344d2c518828c2),(388,p 0x3aeae5a92294814a3933cd2c418820c2),(194,p 0x1d7572d4914a4113cb24418820c2),(97,p 0xeb2a94a48f34b1c318818c2),(194,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step3012 : Forces 15 137 10 [1,7,0,0,0,0,4,0,6,9,0,0,3,2] [] Required := by
  refine priced 5002 [(115,p 0x3ae9cb50e5a4b9683954cf3c518828c2),(230,p 0x3ae9cb50e5a4b94839544f34518828c2),(115,p 0x1d5cb5a8992838f3cb24418820c2),(172,p 0x74b5ac990838f34b24318818c2)] ?_
  decide +kernel

theorem step3013 : Forces 15 137 10 [1,7,0,0,0,0,4,0,6,0,9,0,3,2] [] Required := by
  refine priced 10006 [(69,p 0x3a731674e524b9683954d13c718838c2),(70,p 0x3a731674e524b9683954cf3c618830c2),(417,p 0x3a731674d524b9683934cf34518828c2),(138,p 0x3a73165cb52499283913cb2c418820c2),(487,p 0x3a73165cb52499283913cb24418820c2)] ?_
  decide +kernel

theorem step7362 : Forces 15 137 11 [1,7,0,0,0,0,4,0,6,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7363 : Forces 15 137 11 [1,7,10,0,0,0,4,0,6,0,0,9,3,2] [] Required := by
  refine priced 10000 [(750,p 0xeb25a9254941c89e58a41842082102),(500,p 0xeae5a924c941c79e58841842082102),(83,p 0xbaa52924c941c79a58841842082102),(667,p 0x2ea94a49321071e6922106),(83,p 0x2ea94a49321071e5922106),(167,p 0xbaa529221081e5922106),(750,p 0x2ea94a4884207962108)] ?_
  decide +kernel

theorem step7364 : Forces 15 137 11 [1,7,0,10,0,0,4,0,6,0,0,9,3,2] [] Required := by
  refine priced 10002 [(244,p 0xeba629254a41c9a239482c518828c2),(163,p 0xeba629254a41c99e39482c518828c2),(243,p 0xeba5a9254a41c99e39482c518828c2),(407,p 0xeb25a9254a41c99e39482c418820c2),(163,p 0xeae529254941c89e314824418820c2),(81,p 0xbaa52924c841c79629481c318818c2),(81,p 0xa52842103c529418c6)] ?_
  decide +kernel

theorem step7365 : Forces 15 137 11 [1,7,0,0,10,0,4,0,6,0,0,9,3,2] [] Required := by
  refine priced 10000 [(864,p 0xeba629254a41c990628f2c518828c2),(124,p 0xeae52924c941c78e628b24318818c2),(247,p 0xcaa52924c941c78e628b24318818c2),(246,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7366 : Forces 15 137 11 [1,7,0,0,0,10,4,0,6,0,0,9,3,2] [] Required := by
  refine collision 5 7 11 14 14 ?_
  decide +kernel

theorem step7367 : Forces 15 137 11 [1,7,0,0,0,0,4,10,6,0,0,9,3,2] [] Required := by
  refine collision 6 8 11 14 14 ?_
  decide +kernel

theorem step7368 : Forces 15 137 11 [1,7,0,0,0,0,4,0,6,10,0,9,3,2] [] Required := by
  refine priced 9997 [(92,p 0xe9cb50e5a4b94839544f34518828c2),(91,p 0xe9cb50d5a4a94839544f2c518828c2),(734,p 0xe9cb50c5a4a94839344f2c518828c2),(459,p 0xb5ac890838f2c91c318818c2),(275,p 0x1121071e59218c6)] ?_
  decide +kernel

theorem step7369 : Forces 15 137 11 [1,7,0,0,0,0,4,0,6,0,10,9,3,2] [] Required := by
  refine priced 10000 [(157,p 0x74e524b9483934cf2c518828c2),(217,p 0x74d524a94839344f2c418820c2),(571,p 0x64b52499283913cd2c418820c2),(59,p 0x64b524992838f3cd2c418820c2),(236,p 0x5ca524992838f3cb24318818c2),(335,p 0x5ca524992838f3cb1c318818c2),(236,p 0x5ca524992838f2cb1c318818c2)] ?_
  decide +kernel

theorem step3014 : Forces 15 137 10 [1,7,0,0,0,0,4,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7363⟩, step7364⟩, step7365⟩, step7366⟩, True.intro⟩, step7367⟩, True.intro⟩, step7368⟩, step7369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1656 : Forces 15 137 9 [1,7,0,0,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step3006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3007⟩, step3008⟩, step3009⟩, step3010⟩, True.intro⟩, step3011⟩, True.intro⟩, step3012⟩, step3013⟩, step3014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1104 : Forces 15 137 8 [1,7,0,0,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1656
  decide +kernel

theorem step1105 : Forces 15 137 8 [1,0,7,0,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(172,p 0x75d74e524b9683954cf1c831a3082),(58,p 0x75d74e524b9683954cf1c83162882),(230,p 0x75d74e524b9483934cf1c83162882),(574,p 0x75d5cb524a9283913cb1483122082),(345,p 0x75754a524990838f34910830e1882)] ?_
  decide +kernel

theorem step1106 : Forces 15 137 8 [1,0,0,7,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(103,p 0x75d74e524b9483954472906962882),(359,p 0x75d74c524b9483934472906962882),(103,p 0x75d74c524a9483934472906962882),(377,p 0x75d64b524a9483933c72905922082),(68,p 0x75d5cb524a9283913c72905922082),(17,p 0x75d5cb524a9283913c62904922082),(69,p 0x75d5cb52499283913c62904922082),(120,p 0x75754a524992838f2c52904922082),(222,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1107 : Forces 15 137 8 [1,0,0,0,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(152,p 0x75d74e524b94839324c51e6962882),(151,p 0x75d74c524b94839324c51e6962882),(606,p 0x75d74b524a94839320c51e5962882),(303,p 0x7595ca524992838f1cc51638e1882),(606,p 0x38a1082)] ?_
  decide +kernel

theorem step1108 : Forces 15 137 8 [1,0,0,0,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(71,p 0x75d74e524b96838b418aa279e3882),(7,p 0x75d74e524b96838a4189a279e3882),(161,p 0x75d74e524b96838a41899e79e3882),(7,p 0x75d74e524b94838a41899e79e3882),(414,p 0x75d74b524a94838941889e5922082),(233,p 0x75d5cb524a92838841879a4922082),(181,p 0x75d5cb52499283884187964922082),(91,p 0x3abaa529244841c69248e1882),(97,p 0x3abaa529244841c69238e1882),(91,p 0x3abaa529244841c59238e1882)] ?_
  decide +kernel

theorem step1109 : Forces 15 137 8 [1,0,0,0,0,0,4,7,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(223,p 0x75d74e52472902d472a9a269a3082),(168,p 0x75d74d5245a9029472699a6962882),(56,p 0x75d64b5245a9029472699a5962882),(559,p 0x3aeae5a9229482679a5922082),(55,p 0x3acaa529229481a69648e1882),(168,p 0x1d5d529491a69648e1882),(112,p 0x1d5d529491a59238e1882),(112,p 0x14a50a1082)] ?_
  decide +kernel

theorem step1110 : Forces 15 137 8 [1,0,0,0,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(109,p 0x75d396a1cb49729072a99e79a3082),(465,p 0x75d396a1cb49729072a99e6962882),(109,p 0x75d396a1cb49529072a79e6962882),(27,p 0x75d396a1cb49529072679e6962882),(205,p 0x7572d6a16b49525071e6964922082),(55,p 0xe96b59525071e69648e1882),(205,p 0x3a5ad629081e69648e1882),(27,p 0x1d2d6b1e59248e1882)] ?_
  decide +kernel

theorem step1111 : Forces 15 137 8 [1,0,0,0,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x74e62ce9ca4972d072699e69a3082),(69,p 0x74e62cb96a49525072679a5922082),(208,p 0x74e62cb96a49525072279a5922082),(139,p 0x74e62cb96a49525072279a4922082),(278,p 0x74e62cb96a4952507227964922082),(70,p 0x74e62cb96a49525072279648e1882),(69,p 0x74e62cb96a49525071e79648e1882)] ?_
  decide +kernel

theorem step1112 : Forces 15 137 8 [1,0,0,0,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 10002 [(203,p 0x3ae9ca49529072689e5962882),(405,p 0x3ae96a49529072689e5962882),(203,p 0x3ae96a49529072679a5922082),(135,p 0x3ab94a4952507227964922082),(338,p 0x3aa94a49325071e79648e1882),(67,p 0xbaa529221081e59238e1882),(676,p 0x529421081a59238a1082),(68,p 0x294a1a59238a1082)] ?_
  decide +kernel

theorem step568 : Forces 15 137 7 [1,0,0,0,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1104⟩, step1105⟩, step1106⟩, step1107⟩, step1108⟩, True.intro⟩, step1109⟩, True.intro⟩, step1110⟩, step1111⟩, step1112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step569 : Forces 15 137 7 [1,0,0,0,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0xeba72d465729072a89e6962882),(435,p 0xeba72d465729072689e6962882),(434,p 0x3a5ad655121071e59238e1882)] ?_
  decide +kernel

theorem step570 : Forces 15 137 7 [1,0,0,0,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10005 [(38,p 0xe9cc59d7572d072eaa279e3882),(639,p 0xe9cc59d65729072689e6962882),(75,p 0xe9cc5975d52507228964922082),(225,p 0xe9cc5975d52507227964922082),(76,p 0xe9cc5975d32507227964922082),(75,p 0xe9cc5975d325072279648e1882),(75,p 0xe9cc59755325072279648e1882),(75,p 0x4a523c529438a1082),(38,p 0x94a438a1082)] ?_
  decide +kernel

theorem step571 : Forces 15 137 7 [1,0,0,0,0,0,4,0,0,0,0,6,3,2] [] Required := by
  refine priced 10002 [(203,p 0x75d75529072689e5962882),(405,p 0x75d5d529072689e5962882),(203,p 0x75d5d529072679a5922082),(135,p 0x7575552507227964922082),(338,p 0x75555325071e79648e1882),(67,p 0x1755521081e59238e1882),(676,p 0x55321081a59238a1082),(68,p 0x1525291a59238a1082)] ?_
  decide +kernel

theorem step572 : Forces 15 137 7 [1,0,0,0,0,0,0,4,0,0,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x1d75d64b4a0aa689e6962882),(2,p 0x1d7575ca4a09a279a4922082),(2,p 0x1d5d55494a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1657 : Forces 15 137 9 [1,6,0,0,0,0,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0xebaeb25a5055344f34518828c2),(2,p 0xebabae52504d13cd24418820c2),(2,p 0xeaeaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1658 : Forces 15 137 9 [1,6,8,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(788,p 0x75d7572d282a9a268c41852082902),(121,p 0x75d5d72d28269a268a41842082102),(182,p 0x75d5d529282689a58841842082102),(303,p 0x75755525282279a2108),(61,p 0x75755325282269a2108)] ?_
  decide +kernel

theorem step1659 : Forces 15 137 9 [1,6,0,8,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(15717,p 0x75d75d35282aaa6414834618830c2),(1965,p 0x75d7592d282aaa2414834518828c2),(19646,p 0x75d7572d282a9a2394834518828c2),(31434,p 0x75d7572d282a9a239482c518828c2),(27505,p 0x75d5d529282689a314824418820c2),(23576,p 0x75b5d529282689a314824418820c2),(5894,p 0x398c2a992940f34529418c6)] ?_
  decide +kernel

end Pure15L137
