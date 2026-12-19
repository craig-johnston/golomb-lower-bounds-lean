import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2788 : Forces 15 137 10 [1,4,0,0,0,0,7,0,3,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step2789 : Forces 15 137 10 [1,4,9,0,0,0,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0x3aeba72925cb41caa678e41862083102),(371,p 0x3aeae5a9254941c89e58a41842082102),(370,p 0x3aeae5a9254941c79e58a41842082102),(370,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step2790 : Forces 15 137 10 [1,4,0,9,0,0,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x3aeb6629254a41c99e39482c518828c2),(1,p 0x3aeb25a9254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step6762 : Forces 15 137 11 [1,4,0,0,9,0,7,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15499 : Forces 15 137 12 [1,4,10,0,9,0,7,0,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15500 : Forces 15 137 12 [1,4,10,11,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step15501 : Forces 15 137 12 [1,4,10,0,9,11,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 9999 [(175,p 0xebae9ca4972d0714830941488e41872083902),(410,p 0xebae9ca497290712830941478e41862083102),(58,p 0x75d5cb524a92838941868a41842082102),(877,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step15502 : Forces 15 137 12 [1,4,10,0,9,0,7,11,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step15503 : Forces 15 137 12 [1,4,10,0,9,0,7,0,3,11,0,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step15504 : Forces 15 137 12 [1,4,10,0,9,0,7,0,3,0,11,0,6,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d39492e5a0e54931478e41862083102),(1,p 0xe9cc59d35492e5a0e4c931478c41852082902),(1,p 0xe9cc5972d492a4a0e44731458a41842082102),(2,p 0xe9cc5972d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step15505 : Forces 15 137 12 [1,4,10,0,9,0,7,0,3,0,0,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d492a4a0e3c731458a41842082102),(1428,p 0x1754a5244a103c63142108)] ?_
  decide +kernel

theorem step6763 : Forces 15 137 11 [1,4,10,0,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step15499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15500⟩, True.intro⟩, step15501⟩, True.intro⟩, step15502⟩, True.intro⟩, step15503⟩, step15504⟩, step15505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6764 : Forces 15 137 11 [1,4,0,10,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 50 [(1,p 0x1d75d31492e520e4c9314398834518828c2),(3,p 0x1d75d31492e520e4c8314398834518828c2),(1,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step6765 : Forces 15 137 11 [1,4,0,0,9,10,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(128,p 0x1d75d3949325a0e29061482933c718838c2),(513,p 0x1d75d39492e520e250612828f34618830c2),(449,p 0x75954a524992838b1c318818c2),(128,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step6766 : Forces 15 137 11 [1,4,0,0,9,0,7,10,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1d75d314916a40a51c992628f2c518828c2),(476,p 0x1d7592d4916a40a51c990628d2c518828c2),(477,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step6767 : Forces 15 137 11 [1,4,0,0,9,0,7,0,3,10,0,0,6,2] [] Required := by
  refine priced 9996 [(105,p 0x1d74e5a872d25cb41ca92628f34618830c2),(380,p 0x1d74e5a872d25ca41ca92628f34618830c2),(106,p 0x1d74e5a872d25ca41ca92628f34518828c2),(105,p 0x1d74e5a872d25ca41c992628f34518828c2),(63,p 0x1d74c5a85ad254a41c88e628d2c518828c2),(401,p 0xe96b59321070c630b1c318818c2)] ?_
  decide +kernel

theorem step6768 : Forces 15 137 11 [1,4,0,0,9,0,7,0,3,0,10,0,6,2] [] Required := by
  refine priced 10003 [(169,p 0x1d398b3a72925ca41c992628f34618830c2),(449,p 0x1d398b3a6a925ca41c992628f34518828c2),(56,p 0x1d398b2e5a9254941c98e628d2c518828c2),(337,p 0x1d398b2e5a9254941c98e628b2c418820c2),(113,p 0x1d398b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step15506 : Forces 15 137 12 [1,4,0,0,9,0,7,0,3,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15507 : Forces 15 137 12 [1,4,11,0,9,0,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step15508 : Forces 15 137 12 [1,4,0,11,9,0,7,0,3,0,0,10,6,2] [] Required := by
  refine priced 4999 [(86,p 0x75d31492e520e4c9314398834518828c2),(259,p 0x75d31492e520e4c8314398834518828c2),(86,p 0x7592d492a520e4c831439882c518828c2),(86,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step15509 : Forces 15 137 12 [1,4,0,0,9,11,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step15510 : Forces 15 137 12 [1,4,0,0,9,0,7,11,3,0,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step15511 : Forces 15 137 12 [1,4,0,0,9,0,7,0,3,11,0,10,6,2] [] Required := by
  refine priced 303 [(6,p 0x74e5a872d25ca41ca92628f3c618830c2),(14,p 0x74e5a872d25ca41c992628f2c518828c2),(3,p 0x74c5a862d254a41c98e628f2c518828c2),(15,p 0x5ad64c841c78c628b24318818c2),(4,p 0x5ad625080c63091c318818c2)] ?_
  decide +kernel

theorem step15512 : Forces 15 137 12 [1,4,0,0,9,0,7,0,3,0,11,10,6,2] [] Required := by
  refine priced 9997 [(412,p 0x3a72925ca41c992628f34518828c2),(722,p 0x2e5a9254941c88e628d24418820c2),(206,p 0x2e5a924c941c78e628b24418820c2),(103,p 0x2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6769 : Forces 15 137 11 [1,4,0,0,9,0,7,0,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step15506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15507⟩, step15508⟩, True.intro⟩, step15509⟩, True.intro⟩, step15510⟩, True.intro⟩, step15511⟩, step15512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2791 : Forces 15 137 10 [1,4,0,0,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step6762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6763⟩, step6764⟩, True.intro⟩, step6765⟩, True.intro⟩, step6766⟩, True.intro⟩, step6767⟩, step6768⟩, step6769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2792 : Forces 15 137 10 [1,4,0,0,0,9,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 9996 [(444,p 0x3aeba72925ca41c520c4cf34618830c2),(667,p 0x3aeae5a9254941c420c3cd24418820c2),(222,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step2793 : Forces 15 137 10 [1,4,0,0,0,0,7,9,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(485,p 0x3aeba62922d4814a3934cf2c518828c2),(98,p 0x3aeb25a922d4814a39344d2c518828c2),(388,p 0x3aeae5a92294814a3933cd2c418820c2),(194,p 0x1d7572d4914a4113cb24418820c2),(97,p 0xeb2a94a48f34b1c318818c2),(194,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step2794 : Forces 15 137 10 [1,4,0,0,0,0,7,0,3,9,0,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x3ae9cb50e5a4b9683954cf3c718838c2),(562,p 0x3ae9cb50e5a4b9483954cf34518828c2),(203,p 0x3ae98b50c5a4a9483933cf2c518828c2),(218,p 0x1d5cb5a8a92838f34b24418820c2),(47,p 0x74b5ac990838f3491c318818c2),(156,p 0xe96b58f2c91c318818c2)] ?_
  decide +kernel

theorem step2795 : Forces 15 137 10 [1,4,0,0,0,0,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x3a731674e524b9683934cf3c618830c2),(1,p 0x3a731674e524b9483934cf34518828c2),(1,p 0x3a73165cb524a9283933cd2c418820c2),(2,p 0x3a73165cb524a9283913cb24418820c2)] ?_
  decide +kernel

theorem step6770 : Forces 15 137 11 [1,4,0,0,0,0,7,0,3,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step6771 : Forces 15 137 11 [1,4,10,0,0,0,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step6772 : Forces 15 137 11 [1,4,0,10,0,0,7,0,3,0,0,9,6,2] [] Required := by
  refine priced 10002 [(237,p 0xeba72925ca41caa6394834518828c2),(591,p 0xeb2629254a41c99e39482c518828c2),(60,p 0xeae5a9254a41c99e314824418820c2),(295,p 0xeae5a9254941c89e314824418820c2),(60,p 0x2ea94a49321071e294a1c318818c2)] ?_
  decide +kernel

theorem step15513 : Forces 15 137 12 [1,4,0,0,10,0,7,0,3,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15514 : Forces 15 137 12 [1,4,11,0,10,0,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15515 : Forces 15 137 12 [1,4,0,11,10,0,7,0,3,0,0,9,6,2] [] Required := by
  refine priced 10000 [(270,p 0x75d39492e520e4c9314398834518828c2),(271,p 0x75931492a520e4c931439882c518828c2),(540,p 0x75931492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step15516 : Forces 15 137 12 [1,4,0,0,10,11,7,0,3,0,0,9,6,2] [] Required := by
  refine priced 10003 [(444,p 0x75d39492e520e250612828f3c618830c2),(223,p 0x75d39492e520e250612828f34518828c2),(666,p 0x1954a524992838b1c318818c2)] ?_
  decide +kernel

theorem step15517 : Forces 15 137 12 [1,4,0,0,10,0,7,11,3,0,0,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x75d314916a40a51c990628f34518828c2),(1,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step15518 : Forces 15 137 12 [1,4,0,0,10,0,7,0,3,11,0,9,6,2] [] Required := by
  refine priced 303 [(6,p 0x74e5a872d25ca41ca92628f3c618830c2),(14,p 0x74e5a872d25ca41c992628f2c518828c2),(3,p 0x74c5a862d254a41c98e628f2c518828c2),(15,p 0x5ad64c841c78c628b24318818c2),(4,p 0x5ad625080c63091c318818c2)] ?_
  decide +kernel

theorem step15519 : Forces 15 137 12 [1,4,0,0,10,0,7,0,3,0,11,9,6,2] [] Required := by
  refine priced 9997 [(412,p 0x3a72925ca41c992628f34518828c2),(722,p 0x2e5a9254941c88e628d24418820c2),(206,p 0x2e5a924c941c78e628b24418820c2),(103,p 0x2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6773 : Forces 15 137 11 [1,4,0,0,10,0,7,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step15513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15514⟩, step15515⟩, True.intro⟩, step15516⟩, True.intro⟩, step15517⟩, True.intro⟩, step15518⟩, step15519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6774 : Forces 15 137 11 [1,4,0,0,0,10,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step6775 : Forces 15 137 11 [1,4,0,0,0,0,7,10,3,0,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step6776 : Forces 15 137 11 [1,4,0,0,0,0,7,0,3,10,0,9,6,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a4b94839544f34518828c2),(385,p 0x10840d2c91c318818c2),(1154,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step6777 : Forces 15 137 11 [1,4,0,0,0,0,7,0,3,0,10,9,6,2] [] Required := by
  refine priced 1000001 [(11905,p 0x74e524b9483954cf34618830c2),(23809,p 0x74e524b9483954cf34518828c2),(11905,p 0x74e524b9483934cf34518828c2),(47619,p 0x5cb524a9283913cd2c418820c2),(11905,p 0x5cb524a9283913cb2c418820c2),(11905,p 0x54a524992838f34b24318818c2),(11904,p 0x54a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step2796 : Forces 15 137 10 [1,4,0,0,0,0,7,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step6770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6771⟩, step6772⟩, step6773⟩, step6774⟩, True.intro⟩, step6775⟩, True.intro⟩, step6776⟩, step6777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1591 : Forces 15 137 9 [1,4,0,0,0,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step2788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2789⟩, step2790⟩, step2791⟩, step2792⟩, True.intro⟩, step2793⟩, True.intro⟩, step2794⟩, step2795⟩, step2796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1004 : Forces 15 137 8 [1,4,0,0,0,0,7,0,3,0,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1591
  decide +kernel

theorem step1005 : Forces 15 137 8 [1,4,0,0,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 10001 [(223,p 0x75d74e52472905d54d134618830c2),(168,p 0x75d74d5245a905534cd34518828c2),(56,p 0x75d64b5245a905534cd2c518828c2),(559,p 0x75d5cb52452904d33cd2c418820c2),(55,p 0x75954a52452904cd34b24318818c2),(168,p 0x3abaa529244d34b24318818c2),(112,p 0x3abaa529244d2c91c318818c2),(112,p 0x294a)] ?_
  decide +kernel

theorem step1006 : Forces 15 137 8 [1,4,0,0,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 10000 [(130,p 0x75d396a1cb4975d54cf34618830c2),(649,p 0x75d396a1ab49755544f34518828c2),(130,p 0x3ab96b51544f34b24418820c2),(130,p 0xe96b59344f34b1c318818c2),(260,p 0x1ac6113cd2c91c318818c2),(130,p 0x39ce)] ?_
  decide +kernel

theorem step1007 : Forces 15 137 8 [1,4,0,0,0,0,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x74e62ce9ca4975d34cf34618830c2),(416,p 0x74e62cb96a4954d13cd24418820c2),(417,p 0x74e62cb96a4954d13cb24418820c2),(417,p 0x294a)] ?_
  decide +kernel

theorem step2797 : Forces 15 137 10 [1,4,0,0,0,0,0,0,3,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0x3ae98a49755344f34518828c2),(2,p 0x3ab96a4954d13cd24418820c2),(2,p 0x2ea94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step2798 : Forces 15 137 10 [1,4,9,0,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step6778 : Forces 15 137 11 [1,4,0,9,0,0,0,0,3,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step6779 : Forces 15 137 11 [1,4,10,9,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step6780 : Forces 15 137 11 [1,4,0,9,10,0,0,0,3,0,0,7,6,2] [] Required := by
  refine priced 10001 [(227,p 0xeba7292655549314418834618830c2),(228,p 0xeba72925d54c9314398834518828c2),(227,p 0xeb262925554c731439882c518828c2),(227,p 0xeb25a925534c731431882c518828c2),(227,p 0x65529492699e318a24318818c2)] ?_
  decide +kernel

theorem step6781 : Forces 15 137 11 [1,4,0,9,0,10,0,0,3,0,0,7,6,2] [] Required := by
  refine priced 5000 [(233,p 0xeba72925d528e626394834618830c2),(26,p 0xeb25a9255524e61e31482c418820c2),(26,p 0xeae5a9255324e61e314824418820c2),(233,p 0xeae5a9255320e61e314824418820c2),(26,p 0xeae529255320e61e314824418820c2),(52,p 0xcaa52925531ce61a294824418820c2)] ?_
  decide +kernel

theorem step15520 : Forces 15 137 12 [1,4,0,9,0,0,10,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step15521 : Forces 15 137 12 [1,4,11,9,0,0,10,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step15522 : Forces 15 137 12 [1,4,0,9,11,0,10,0,3,0,0,7,6,2] [] Required := by
  refine priced 10000 [(270,p 0x75d39492e520e4c9314398834518828c2),(271,p 0x75931492a520e4c931439882c518828c2),(540,p 0x75931492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step27334 : Forces 15 137 13 [1,4,0,9,0,11,10,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step27335 : Forces 15 137 13 [1,4,12,9,0,11,10,0,3,0,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step27336 : Forces 15 137 13 [1,4,0,9,12,11,10,0,3,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step27337 : Forces 15 137 13 [1,4,0,9,0,11,10,12,3,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step27338 : Forces 15 137 13 [1,4,0,9,0,11,10,0,3,12,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step27339 : Forces 15 137 13 [1,4,0,9,0,11,10,0,3,0,12,7,6,2] [] Required := by
  refine priced 1000000 [(11905,p 0x1d39492e520e290626394834618830c2),(23809,p 0x1d39492e520e290626394834518828c2),(11905,p 0x1d39492e520e250626394834518828c2),(47619,p 0x172d492a4a0e21061e31482c418820c2),(11905,p 0x172d492a4a0e21061e29482c418820c2),(11905,p 0xa94a49325071a294824318818c2),(11904,p 0x2a52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step15523 : Forces 15 137 12 [1,4,0,9,0,11,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27335⟩, True.intro⟩, step27336⟩, True.intro⟩, True.intro⟩, step27337⟩, True.intro⟩, step27338⟩, step27339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15524 : Forces 15 137 12 [1,4,0,9,0,0,10,11,3,0,0,7,6,2] [] Required := by
  refine priced 10003 [(385,p 0x75d39491aa40b51caa6494834618830c2),(384,p 0x3ab96a48a52089e314824418820c2),(769,p 0x1954a524796294824318818c2)] ?_
  decide +kernel

theorem step15525 : Forces 15 137 12 [1,4,0,9,0,0,10,0,3,11,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a862d254a41c99e39482c518828c2),(1,p 0x421034529418c6),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step15526 : Forces 15 137 12 [1,4,0,9,0,0,10,0,3,0,11,7,6,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925ca41caa6394834618830c2),(23809,p 0x3a72925ca41caa6394834518828c2),(11905,p 0x3a72925ca41c9a6394834518828c2),(47619,p 0x2e5a9254941c89e31482c418820c2),(11905,p 0x2e5a9254941c89e29482c418820c2),(11905,p 0x2a52924c941c79a294824318818c2),(11904,p 0xa94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6782 : Forces 15 137 11 [1,4,0,9,0,0,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step15520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15521⟩, True.intro⟩, step15522⟩, step15523⟩, True.intro⟩, step15524⟩, True.intro⟩, step15525⟩, step15526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6783 : Forces 15 137 11 [1,4,0,9,0,0,0,10,3,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 13 13 ?_
  decide +kernel

theorem step6784 : Forces 15 137 11 [1,4,0,9,0,0,0,0,3,10,0,7,6,2] [] Required := by
  refine collision 8 10 11 13 13 ?_
  decide +kernel

theorem step6785 : Forces 15 137 11 [1,4,0,9,0,0,0,0,3,0,10,7,6,2] [] Required := by
  refine priced 10000 [(435,p 0x74e524ba69a2394834518828c2),(869,p 0x5cb524aa689e314824418820c2),(435,p 0x14a5133cd2c529018c6)] ?_
  decide +kernel

theorem step2799 : Forces 15 137 10 [1,4,0,9,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step6778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6779⟩, True.intro⟩, step6780⟩, step6781⟩, step6782⟩, step6783⟩, True.intro⟩, step6784⟩, step6785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2800 : Forces 15 137 10 [1,4,0,0,9,0,0,0,3,0,0,7,6,2] [] Required := by
  refine priced 10003 [(333,p 0x1d74e524baa992628f34618830c2),(334,p 0x1d74e524baa992628f34518828c2),(666,p 0x1954a5249a678c628b24318818c2)] ?_
  decide +kernel

theorem step2801 : Forces 15 137 10 [1,4,0,0,0,9,0,0,3,0,0,7,6,2] [] Required := by
  refine priced 10003 [(256,p 0x1d74e524baa51cc4cf34618830c2),(257,p 0x1d74e524baa49cc4cf34618830c2),(513,p 0x1d5cb524aa649cc3cd24418820c2),(256,p 0x1754a52499e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step6786 : Forces 15 137 11 [1,4,0,0,0,0,9,0,3,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step6787 : Forces 15 137 11 [1,4,10,0,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step15527 : Forces 15 137 12 [1,4,0,10,0,0,9,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step15528 : Forces 15 137 12 [1,4,11,10,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step15529 : Forces 15 137 12 [1,4,0,10,11,0,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 10000 [(270,p 0x75d39492e520e4c9314398834518828c2),(271,p 0x75931492a520e4c931439882c518828c2),(540,p 0x75931492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step27340 : Forces 15 137 13 [1,4,0,10,0,11,9,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step27341 : Forces 15 137 13 [1,4,12,10,0,11,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 25 [(3,p 0x7572d492a4a0e21061e3148),(1,p 0x32a94a49321071a2948),(1,p 0xcaa529225081a2948),(1,p 0x2ea94a489420314a),(2,p 0x1754a524294a)] ?_
  decide +kernel

theorem step27342 : Forces 15 137 13 [1,4,0,10,12,11,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 28 [(1,p 0x3ae9ca4972907148309414420834618830c2),(1,p 0xeb2629254a41c4a0c2c518828c2),(1,p 0xeb25a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step27343 : Forces 15 137 13 [1,4,0,10,0,11,9,12,3,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step27344 : Forces 15 137 13 [1,4,0,10,0,11,9,0,3,12,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step27345 : Forces 15 137 13 [1,4,0,10,0,11,9,0,3,0,12,7,6,2] [] Required := by
  refine priced 1000000 [(11905,p 0x1d39492e520e290626394834618830c2),(23809,p 0x1d39492e520e290626394834518828c2),(11905,p 0x1d39492e520e250626394834518828c2),(47619,p 0x172d492a4a0e21061e31482c418820c2),(11905,p 0x172d492a4a0e21061e29482c418820c2),(11905,p 0xa94a49325071a294824318818c2),(11904,p 0x2a52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step15530 : Forces 15 137 12 [1,4,0,10,0,11,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27341⟩, True.intro⟩, step27342⟩, True.intro⟩, True.intro⟩, step27343⟩, True.intro⟩, step27344⟩, step27345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15531 : Forces 15 137 12 [1,4,0,10,0,0,9,11,3,0,0,7,6,2] [] Required := by
  refine priced 10003 [(385,p 0x75d39491aa40b51caa6494834618830c2),(384,p 0x3ab96a48a52089e314824418820c2),(769,p 0x1954a524796294824318818c2)] ?_
  decide +kernel

theorem step15532 : Forces 15 137 12 [1,4,0,10,0,0,9,0,3,11,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a862d254a41c99e39482c518828c2),(1,p 0x421034529418c6),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step15533 : Forces 15 137 12 [1,4,0,10,0,0,9,0,3,0,11,7,6,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925ca41caa6394834618830c2),(23809,p 0x3a72925ca41caa6394834518828c2),(11905,p 0x3a72925ca41c9a6394834518828c2),(47619,p 0x2e5a9254941c89e31482c418820c2),(11905,p 0x2e5a9254941c89e29482c418820c2),(11905,p 0x2a52924c941c79a294824318818c2),(11904,p 0xa94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6788 : Forces 15 137 11 [1,4,0,10,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step15527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15528⟩, True.intro⟩, step15529⟩, step15530⟩, True.intro⟩, step15531⟩, True.intro⟩, step15532⟩, step15533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6789 : Forces 15 137 11 [1,4,0,0,10,0,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 10003 [(333,p 0xeba72925ca41c992628f34618830c2),(334,p 0xeba72925ca41c992628f34518828c2),(666,p 0xcaa52924c941c78c628b24318818c2)] ?_
  decide +kernel

theorem step6790 : Forces 15 137 11 [1,4,0,0,0,10,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 10004 [(472,p 0xeba72925ca41c520c4cf34618830c2),(283,p 0xeae5a9254941c4a0c3cd24418820c2),(283,p 0xeae5a9254941c420c3cd24418820c2),(94,p 0x655294926420e34b24318818c2),(94,p 0x1954a5244a103491c318818c2),(95,p 0x1754a5244a102c91c318818c2)] ?_
  decide +kernel

theorem step6791 : Forces 15 137 11 [1,4,0,0,0,0,9,10,3,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 13 13 ?_
  decide +kernel

theorem step6792 : Forces 15 137 11 [1,4,0,0,0,0,9,0,3,10,0,7,6,2] [] Required := by
  refine collision 8 10 11 13 13 ?_
  decide +kernel

theorem step6793 : Forces 15 137 11 [1,4,0,0,0,0,9,0,3,0,10,7,6,2] [] Required := by
  refine priced 1000001 [(11905,p 0x74e524b9483954cf34618830c2),(23809,p 0x74e524b9483954cf34518828c2),(11905,p 0x74e524b9483934cf34518828c2),(47619,p 0x5cb524a9283913cd2c418820c2),(11905,p 0x5cb524a9283913cb2c418820c2),(11905,p 0x54a524992838f34b24318818c2),(11904,p 0x54a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step2802 : Forces 15 137 10 [1,4,0,0,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step6786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6787⟩, step6788⟩, step6789⟩, step6790⟩, True.intro⟩, step6791⟩, True.intro⟩, step6792⟩, step6793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2803 : Forces 15 137 10 [1,4,0,0,0,0,0,9,3,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca52879a59218c6)] ?_
  decide +kernel

theorem step2804 : Forces 15 137 10 [1,4,0,0,0,0,0,0,3,9,0,7,6,2] [] Required := by
  refine priced 10004 [(619,p 0x1d396a1cb49755544f34518828c2),(103,p 0x1d396a1cb4975553cf2c518828c2),(103,p 0xc96b5133cf34b24418820c2),(309,p 0x16b5933cf2c91c318818c2),(1340,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step2805 : Forces 15 137 10 [1,4,0,0,0,0,0,0,3,0,9,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xe98a49755344f34518828c2),(2,p 0xb96a4954d13cd24418820c2),(2,p 0xa94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step1592 : Forces 15 137 9 [1,4,0,0,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step2797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2798⟩, step2799⟩, step2800⟩, step2801⟩, step2802⟩, step2803⟩, True.intro⟩, step2804⟩, step2805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1008 : Forces 15 137 8 [1,4,0,0,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step1592
  decide +kernel

theorem step153 : Forces 15 137 5 [1,0,4,0,0,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(17,p 0x3aebae9ca4975d74cf1c831a3082),(156,p 0x3aebae9ca4975d54cf18831a3082),(69,p 0x3aebae9ca4975554cf18831a3082),(156,p 0x3aebae9ca4975534cf1883162882),(138,p 0x3aebac96a4955533cd1483162882),(156,p 0x3aebac96a4954d13cd1483122082),(208,p 0x3aebab96a4954d13cd1483122082),(155,p 0x3aebab96a4954d13cb1483122082),(18,p 0x3aebab96a4954cf34b1483122082),(294,p 0xebabaa52924d13cd10840e1882),(398,p 0x39ad0a1082)] ?_
  decide +kernel

theorem step154 : Forces 15 137 5 [1,0,0,4,0,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(164,p 0x3aebae9ca4975554c829069a3082),(164,p 0x3aebae98a4975534472906962882),(164,p 0x3aebae98a4975533c72906962882),(164,p 0x3aebae96a4955533c72905962882),(109,p 0x3aebac96a4955533c72905962882),(55,p 0x3aebac96a4955533c72904922082),(328,p 0x3aebab94a4954d13462904922082),(163,p 0x74c630529444f18c60a1082),(465,p 0x39ad0a1082)] ?_
  decide +kernel

theorem step155 : Forces 15 137 5 [1,0,0,0,4,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 9998 [(189,p 0x3aebae9ca49755324c51e69a3082),(377,p 0x3aebae9ca49755324c51e6962882),(377,p 0x3aebac96a49555324c51a5962882),(566,p 0x74c63038a1082),(472,p 0x39ad0a1082)] ?_
  decide +kernel

theorem step156 : Forces 15 137 5 [1,0,0,0,0,4,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(14,p 0x3aebae9ca4995cb3989a279e3882),(94,p 0x3aebae9ca49954a3989a279e3882),(89,p 0x3aebae9ca49954a3989a269a3082),(71,p 0x3aebae9ca49954a39899e69a3082),(108,p 0x3aebae9ca49754a39899e69a3082),(56,p 0x3aebae9aa49754a39879a69a3082),(606,p 0x3aebab96a4954c839879a4922082),(56,p 0x3aeb6b96a49344739869238e1882),(174,p 0x3aeaea94a49344739869238e1882),(56,p 0x3aeaea94a4933c739869238e1882),(343,p 0x39ad0a1082)] ?_
  decide +kernel

theorem step157 : Forces 15 137 5 [1,0,0,0,0,0,4,0,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(227,p 0x3aebae9ca4972d072a99e79a3082),(228,p 0x3aebae9ca4972d072a99e7962882),(113,p 0x3aebad98a49529072679e5962882),(114,p 0x3aebac96a49529072679a5922082),(227,p 0x3aebab94a49325071e7964922082),(341,p 0x3aeb2a94a49325071e69648e1882),(455,p 0x39ad0a1082),(340,p 0x35ad0a1082)] ?_
  decide +kernel

theorem step158 : Forces 15 137 5 [1,0,0,0,0,0,0,4,3,0,0,0,0,2] [] Required := by
  refine priced 10001 [(129,p 0x3aebae9ca48e520baaaa669a3082),(38,p 0x3aebae9ca48e520aaaaa669a3082),(77,p 0x3aebae9ca48e520aaa99e69a3082),(52,p 0x3aebae9ca48e520aaa99a69a3082),(77,p 0x3aebae98a48c520aa699a69a3082),(201,p 0x3aebab96a48a520aa699a5962882),(127,p 0x3aebab96a48a5209a279a5922082),(147,p 0x3aebab96a48a5209a26965922082),(73,p 0x3aebab94a48a5209a26965922082),(128,p 0x3aebab94a48a5209a26964922082),(69,p 0x3aebaa94a48a5209a269648e1882),(81,p 0x1d75754a52489e69238e1882),(519,p 0x39ad0a1082)] ?_
  decide +kernel

theorem step159 : Forces 15 137 5 [1,0,0,0,0,0,0,0,3,4,0,0,0,2] [] Required := by
  refine priced 10001 [(121,p 0x3aeba72d435692eaaa89e6962882),(242,p 0x3aeba72d431692eaaa89e6962882),(322,p 0x3aeba72d431692eaa689e6962882),(121,p 0x3aeba72d431692aaa689e6962882),(41,p 0x3aeba72d42d692a9a279a4922082),(121,p 0x1d759316a2a8a26964922082),(282,p 0x75d2d6b2689e69238e1882),(726,p 0x39ad0a1082)] ?_
  decide +kernel

theorem step160 : Forces 15 137 5 [1,0,0,0,0,0,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0x3ae9cc59d39492ebaa99e69a3082),(91,p 0x3ae9cc59d31492eba699e69a3082),(91,p 0x3ae9cc59d31492eaa689e6962882),(363,p 0x3ae9cc59d2d492e9a689a5962882),(91,p 0x3ae9cc5972d492a9a279a4922082),(273,p 0x3ae9cc5972d49269a27964922082),(91,p 0x3ae9cc5972d49269a279648e1882),(91,p 0x735a18c60a1082),(454,p 0x39ad0a1082)] ?_
  decide +kernel

theorem step161 : Forces 15 137 5 [1,0,0,0,0,0,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 10002 [(78,p 0x3a735875d394932aaa99e69a3082),(362,p 0x3a735875d39492aaa699e6962882),(52,p 0x3a735875d39492aaa689e5962882),(415,p 0x3a73587592d492a9a679a5922082),(13,p 0x3a735875529492a99e69a4922082),(298,p 0x3a735865529492a99e69648e1882),(194,p 0x3a735865529492679e69648e1882),(26,p 0xe9cd61529492679a59238a1082),(440,p 0x35ad0a1082)] ?_
  decide +kernel

theorem step263 : Forces 15 137 6 [1,0,0,0,0,0,0,0,3,0,0,0,4,2] [5] Required := by
  refine priced 58 [(4,p 0x1d75d31492eaa689e6962882),(2,p 0x1d7572d492a9a279a4922082),(2,p 0x1d5d529492689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step264 : Forces 15 137 6 [1,5,0,0,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine collision 0 2 12 14 6 ?_
  decide +kernel

theorem step265 : Forces 15 137 6 [1,0,5,0,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10002 [(17,p 0xebae9ca4975d74cf1c831a3082),(156,p 0xebae9ca4975d54cf18831a3082),(69,p 0xebae9ca4975554cf18831a3082),(156,p 0xebae9ca4975534cf1883162882),(138,p 0xebac96a4955533cd1483162882),(156,p 0xebac96a4954d13cd1483122082),(208,p 0xebab96a4954d13cd1483122082),(155,p 0xebab96a4954d13cb1483122082),(18,p 0xebab96a4954cf34b1483122082),(294,p 0x3abaa52924d13cd10840e1882),(398,p 0xa1082)] ?_
  decide +kernel

theorem step266 : Forces 15 137 6 [1,0,0,5,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(81,p 0xebae9ca4995d54c929079a3082),(163,p 0xebae9ca4975554c829079a3082),(163,p 0xebae9aa4975534472906962882),(60,p 0xebae9aa4955533c72905962882),(163,p 0xebae98a4955533c72905962882),(20,p 0xebac96a4955533c72905962882),(82,p 0xebab96a4955533c62905922082),(325,p 0xebab94a4954d13462904922082),(81,p 0xeb2a94a4954cf3452904922082),(691,p 0xa1082)] ?_
  decide +kernel

theorem step267 : Forces 15 137 6 [1,0,0,0,5,0,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 9998 [(189,p 0xebae9ca49755324c51e69a3082),(377,p 0xebae9ca49755324c51e6962882),(377,p 0xebac96a49555324c51a5962882),(566,p 0xc63038a1082),(472,p 0xa1082)] ?_
  decide +kernel

theorem step268 : Forces 15 137 6 [1,0,0,0,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(8,p 0xebae9ca4995cb398b9e79e3882),(25,p 0xebae9ca49954a39899e79a3082),(178,p 0xebae9ca49954a39899e69a3082),(33,p 0xebae9ca49754a39899e69a3082),(179,p 0xebae9ca49754939899e69a3082),(24,p 0xebae9ca49554939879e69a3082),(82,p 0xebab96a49554939879a5922082),(475,p 0xebab96a4954c839879a4922082),(82,p 0xeb6b96a4954c839879a4922082),(223,p 0xeaea94a49344739869238e1882),(393,p 0xa1082)] ?_
  decide +kernel

theorem step269 : Forces 15 137 6 [1,0,0,0,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 10003 [(494,p 0xebae9ca49729072a99e7962882),(123,p 0xebac96a49529072679e5962882),(247,p 0xebab96a4952507227965922082),(124,p 0xebab96a4932507227964922082),(247,p 0xeb2a94a49325071e69648e1882),(925,p 0xa1082)] ?_
  decide +kernel

theorem step270 : Forces 15 137 6 [1,0,0,0,0,0,0,5,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(129,p 0xebae9ca48e520baaaa669a3082),(38,p 0xebae9ca48e520aaaaa669a3082),(77,p 0xebae9ca48e520aaa99e69a3082),(52,p 0xebae9ca48e520aaa99a69a3082),(77,p 0xebae98a48c520aa699a69a3082),(201,p 0xebab96a48a520aa699a5962882),(127,p 0xebab96a48a5209a279a5922082),(147,p 0xebab96a48a5209a26965922082),(73,p 0xebab94a48a5209a26965922082),(128,p 0xebab94a48a5209a26964922082),(69,p 0xebaa94a48a5209a269648e1882),(81,p 0x75754a52489e69238e1882),(519,p 0xa1082)] ?_
  decide +kernel

theorem step271 : Forces 15 137 6 [1,0,0,0,0,0,0,0,3,5,0,0,4,2] [] Required := by
  refine priced 10000 [(114,p 0xeba72d435692eaaa89e69a3082),(284,p 0xeba72d435692eaaa89e6962882),(284,p 0xeba72d42d692eaaa89e6962882),(113,p 0xeba72d42d692aaa289a5962882),(114,p 0xeba72d42d692aaa279a5922082),(114,p 0x7572d6a2689e69248e1882),(113,p 0x1d2d6b2689e69238e1882),(114,p 0x398c2279a59238e1882),(682,p 0xa1082)] ?_
  decide +kernel

theorem step272 : Forces 15 137 6 [1,0,0,0,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(182,p 0xe9cc59d39492ebaa99e69a3082),(91,p 0xe9cc59d31492eba699e69a3082),(91,p 0xe9cc59d31492eaa689e6962882),(363,p 0xe9cc59d2d492e9a689a5962882),(91,p 0xe9cc5972d492a9a279a4922082),(273,p 0xe9cc5972d49269a27964922082),(91,p 0xe9cc5972d49269a279648e1882),(91,p 0x18c60a1082),(454,p 0xa1082)] ?_
  decide +kernel

theorem step273 : Forces 15 137 6 [1,0,0,0,0,0,0,0,3,0,0,5,4,2] [] Required := by
  refine priced 10002 [(78,p 0x75d394932aaa99e69a3082),(362,p 0x75d39492aaa699e6962882),(52,p 0x75d39492aaa689e5962882),(415,p 0x7592d492a9a679a5922082),(13,p 0x75529492a99e69a4922082),(298,p 0x65529492a99e69648e1882),(194,p 0x65529492679e69648e1882),(26,p 0x1529492679a59238a1082),(440,p 0xa1082)] ?_
  decide +kernel

theorem step162 : Forces 15 137 5 [1,0,0,0,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step264⟩, step265⟩, step266⟩, step267⟩, step268⟩, step269⟩, step270⟩, True.intro⟩, step271⟩, step272⟩, step273⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
