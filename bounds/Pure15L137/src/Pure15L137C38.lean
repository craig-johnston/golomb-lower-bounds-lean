import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3981 : Forces 15 137 11 [1,3,0,0,7,0,9,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8894 : Forces 15 137 12 [1,3,10,0,7,0,9,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8895 : Forces 15 137 12 [1,3,10,11,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8896 : Forces 15 137 12 [1,3,10,0,7,11,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 99 [(3,p 0xebae9ca4972d0714830941478e41862083102),(4,p 0xebae98a497290712830941478c41862083102),(5,p 0x3abaa52924c841c2108),(1,p 0x64b5ac4210),(7,p 0x325ad6)] ?_
  decide +kernel

theorem step8897 : Forces 15 137 12 [1,3,10,0,7,0,9,11,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(1071,p 0xebac96a48a520528e4c831468a41852082902),(358,p 0x3abaa52923c63142108),(357,p 0x65754a524318c),(1071,p 0xcae5294)] ?_
  decide +kernel

theorem step8898 : Forces 15 137 12 [1,3,10,0,7,0,9,0,5,11,0,0,6,2] [] Required := by
  refine priced 9998 [(482,p 0xeba72d439692e5a0e54931478c41862083102),(80,p 0xeba72d439692e520e4c931478c41862083102),(241,p 0xeba62d42d692a520e44731468a41852082902),(121,p 0x1d2d6b26420e3c63142108),(401,p 0x1d2d6b1284063182108)] ?_
  decide +kernel

theorem step17801 : Forces 15 137 13 [1,3,10,0,7,0,9,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17802 : Forces 15 137 13 [1,3,10,12,7,0,9,0,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step17803 : Forces 15 137 13 [1,3,10,0,7,12,9,0,5,0,11,0,6,2] [] Required := by
  refine priced 10004 [(291,p 0x74e62ce9ca4972d0714830941478e41862083102),(389,p 0x74e62ce9ca497290712830941478c41862083102),(97,p 0x74e62cc96a495250712830841468a41852082902),(1165,p 0xc6304210)] ?_
  decide +kernel

theorem step17804 : Forces 15 137 13 [1,3,10,0,7,0,9,12,5,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x74e62ce98a48b520528e4c931468a41852082902),(555,p 0x74e62cc96a48a520528e4c831468a41852082902),(556,p 0xc630318c)] ?_
  decide +kernel

theorem step17805 : Forces 15 137 13 [1,3,10,0,7,0,9,0,5,12,11,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17806 : Forces 15 137 13 [1,3,10,0,7,0,9,0,5,0,11,12,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step8899 : Forces 15 137 12 [1,3,10,0,7,0,9,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step17801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17802⟩, True.intro⟩, step17803⟩, True.intro⟩, step17804⟩, True.intro⟩, step17805⟩, True.intro⟩, step17806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17807 : Forces 15 137 13 [1,3,10,0,7,0,9,0,5,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c831478c41852082902),(2,p 0x7572d492a4a0e44731468841842082102),(2,p 0x5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step17808 : Forces 15 137 13 [1,3,10,12,7,0,9,0,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step17809 : Forces 15 137 13 [1,3,10,0,7,12,9,0,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step17810 : Forces 15 137 13 [1,3,10,0,7,0,9,12,5,0,0,11,6,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step17811 : Forces 15 137 13 [1,3,10,0,7,0,9,0,5,12,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step17812 : Forces 15 137 13 [1,3,10,0,7,0,9,0,5,0,12,11,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step8900 : Forces 15 137 12 [1,3,10,0,7,0,9,0,5,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step17807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17808⟩, True.intro⟩, step17809⟩, True.intro⟩, step17810⟩, True.intro⟩, step17811⟩, step17812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3982 : Forces 15 137 11 [1,3,10,0,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8895⟩, True.intro⟩, step8896⟩, True.intro⟩, step8897⟩, True.intro⟩, step8898⟩, step8899⟩, step8900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3983 : Forces 15 137 11 [1,3,0,10,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0x1d75d31492e520e4c8314398834518828c2),(257,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step3984 : Forces 15 137 11 [1,3,0,0,7,10,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(175,p 0x1d75d39492e5a0e290612828f34618830c2),(527,p 0x1d75d35492e520e250612828f34618830c2),(351,p 0x75954a524992838b1c318818c2),(175,p 0x75954a52499083891c318818c2)] ?_
  decide +kernel

theorem step3985 : Forces 15 137 11 [1,3,0,0,7,0,9,10,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1d75b314916a40a51c992628f2c518828c2),(455,p 0x75954a52468c628b1c318818c2)] ?_
  decide +kernel

theorem step3986 : Forces 15 137 11 [1,3,0,0,7,0,9,0,5,10,0,0,6,2] [] Required := by
  refine priced 10000 [(312,p 0x1d74e5a872d25cb41ca92628f34618830c2),(157,p 0x1d74e5a872d25ca41ca92628f34618830c2),(156,p 0x1d74e5a872d25ca41c992628f34518828c2),(156,p 0x1d74c5a85ad254a41c88e628d2c518828c2),(313,p 0x3a5ad64c841c68c628b1c318818c2),(156,p 0x3a5ad625080c63091c318818c2)] ?_
  decide +kernel

theorem step8901 : Forces 15 137 12 [1,3,0,0,7,0,9,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17813 : Forces 15 137 13 [1,3,11,0,7,0,9,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17814 : Forces 15 137 13 [1,3,11,12,7,0,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28750 : Forces 15 137 14 [1,3,11,0,7,12,9,0,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step28751 : Forces 15 137 14 [1,3,11,13,7,12,9,0,5,0,10,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step28752 : Forces 15 137 14 [1,3,11,0,7,12,9,13,5,0,10,0,6,2] [] Required := by
  refine priced 10005 [(323,p 0x1d398b3a72922d4816a38a51878c41862083102),(645,p 0xe9cc5992d4916a40a51c68a41852082902),(1613,p 0x6318)] ?_
  decide +kernel

theorem step28753 : Forces 15 137 14 [1,3,11,0,7,12,9,0,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step28754 : Forces 15 137 14 [1,3,11,0,7,12,9,0,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step17815 : Forces 15 137 13 [1,3,11,0,7,12,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step28750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28752⟩, True.intro⟩, step28753⟩, True.intro⟩, step28754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17816 : Forces 15 137 13 [1,3,11,0,7,0,9,12,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c931468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step17817 : Forces 15 137 13 [1,3,11,0,7,0,9,0,5,12,10,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17818 : Forces 15 137 13 [1,3,11,0,7,0,9,0,5,0,10,12,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step8902 : Forces 15 137 12 [1,3,11,0,7,0,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17814⟩, True.intro⟩, step17815⟩, True.intro⟩, step17816⟩, True.intro⟩, step17817⟩, True.intro⟩, step17818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8903 : Forces 15 137 12 [1,3,0,11,7,0,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17819 : Forces 15 137 13 [1,3,0,0,7,11,9,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step28755 : Forces 15 137 14 [1,3,12,0,7,11,9,0,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step28756 : Forces 15 137 14 [1,3,12,13,7,11,9,0,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step28757 : Forces 15 137 14 [1,3,12,0,7,11,9,13,5,0,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step28758 : Forces 15 137 14 [1,3,12,0,7,11,9,0,5,13,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step28759 : Forces 15 137 14 [1,3,12,0,7,11,9,0,5,0,10,13,6,2] [] Required := by
  refine priced 9998 [(526,p 0xe9ca497290712830941478c41862083102),(1053,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step17820 : Forces 15 137 13 [1,3,12,0,7,11,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step28755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28757⟩, True.intro⟩, step28758⟩, True.intro⟩, step28759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17821 : Forces 15 137 13 [1,3,0,12,7,11,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 9997 [(189,p 0x3a731674e524b9483894184a0a34618830c2),(377,p 0x3a731674e524b9483894184a0a34518828c2),(377,p 0x3a731664b524a9483894184a0a2c518828c2),(566,p 0xc63018c6)] ?_
  decide +kernel

theorem step17822 : Forces 15 137 13 [1,3,0,0,7,11,9,12,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step17823 : Forces 15 137 13 [1,3,0,0,7,11,9,0,5,12,10,0,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step17824 : Forces 15 137 13 [1,3,0,0,7,11,9,0,5,0,10,12,6,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step8904 : Forces 15 137 12 [1,3,0,0,7,11,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17820⟩, step17821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17822⟩, True.intro⟩, step17823⟩, True.intro⟩, step17824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8905 : Forces 15 137 12 [1,3,0,0,7,0,9,11,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(492,p 0xe9cc59d314916a40a51c992628f2c518828c2),(328,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(164,p 0x74e62cb96a48a52088e628b2c418820c2),(164,p 0x74e62cb96a48a52088e628b24418820c2),(163,p 0x3a6b1654a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step8906 : Forces 15 137 12 [1,3,0,0,7,0,9,0,5,11,10,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8907 : Forces 15 137 12 [1,3,0,0,7,0,9,0,5,0,10,11,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step3987 : Forces 15 137 11 [1,3,0,0,7,0,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8902⟩, step8903⟩, True.intro⟩, step8904⟩, True.intro⟩, step8905⟩, True.intro⟩, step8906⟩, True.intro⟩, step8907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8908 : Forces 15 137 12 [1,3,0,0,7,0,9,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17825 : Forces 15 137 13 [1,3,11,0,7,0,9,0,5,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c831478c41852082902),(2,p 0x7572d492a4a0e44731468841842082102),(2,p 0x5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step17826 : Forces 15 137 13 [1,3,11,12,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c99062873103186),(2,p 0x7572d492a4a0e4473143188),(2,p 0x2ea94a49321071e318a)] ?_
  decide +kernel

theorem step17827 : Forces 15 137 13 [1,3,11,0,7,12,9,0,5,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step17828 : Forces 15 137 13 [1,3,11,0,7,0,9,12,5,0,0,10,6,2] [] Required := by
  refine priced 10000 [(769,p 0x3ac96a48a520528e3c731458a41852082102),(2308,p 0xcaa52923c63142908)] ?_
  decide +kernel

theorem step17829 : Forces 15 137 13 [1,3,11,0,7,0,9,0,5,12,0,10,6,2] [] Required := by
  refine priced 9999 [(513,p 0x3a72d431692a520e44831468a41852082902),(256,p 0x3a62d42d692a4a0e44731468a41852082902),(1282,p 0xb5ac4a103463142108),(513,p 0xb5ac42103463142108),(1282,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step17830 : Forces 15 137 13 [1,3,11,0,7,0,9,0,5,0,12,10,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step8909 : Forces 15 137 12 [1,3,11,0,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step17825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17826⟩, True.intro⟩, step17827⟩, True.intro⟩, step17828⟩, True.intro⟩, step17829⟩, step17830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8910 : Forces 15 137 12 [1,3,0,11,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step8911 : Forces 15 137 12 [1,3,0,0,7,11,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step8912 : Forces 15 137 12 [1,3,0,0,7,0,9,11,5,0,0,10,6,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step8913 : Forces 15 137 12 [1,3,0,0,7,0,9,0,5,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step8914 : Forces 15 137 12 [1,3,0,0,7,0,9,0,5,0,11,10,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step3988 : Forces 15 137 11 [1,3,0,0,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8909⟩, step8910⟩, True.intro⟩, step8911⟩, True.intro⟩, step8912⟩, True.intro⟩, step8913⟩, step8914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2002 : Forces 15 137 10 [1,3,0,0,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3982⟩, step3983⟩, True.intro⟩, step3984⟩, True.intro⟩, step3985⟩, True.intro⟩, step3986⟩, step3987⟩, step3988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3989 : Forces 15 137 11 [1,3,0,0,7,0,0,9,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step3990 : Forces 15 137 11 [1,3,10,0,7,0,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step3991 : Forces 15 137 11 [1,3,0,10,7,0,0,9,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(120,p 0x1d75d394918a417549314498834618830c2),(603,p 0x1d75d314916a4154c8314398834518828c2),(241,p 0x1d7572d4914a4134c731431882c518828c2),(120,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step3992 : Forces 15 137 11 [1,3,0,0,7,10,0,9,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(199,p 0x1d75d394918a41728e612729134618830c2),(398,p 0x1d75d354916a41524e612728f34618830c2),(149,p 0x1d7592d4916a41324e612728d2c518828c2),(199,p 0x75954a52488e730b1c318818c2),(299,p 0x75954a52488e73091c318818c2)] ?_
  decide +kernel

theorem step3993 : Forces 15 137 11 [1,3,0,0,7,0,10,9,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1d75b314916a40a51c992628f2c518828c2),(455,p 0x75954a52468c628b1c318818c2)] ?_
  decide +kernel

theorem step3994 : Forces 15 137 11 [1,3,0,0,7,0,0,9,5,10,0,0,6,2] [] Required := by
  refine priced 10002 [(164,p 0x1d74e5a872d235682ea94629134618830c2),(164,p 0x1d74e5a872d231682aa92629134618830c2),(218,p 0x1d74e5a862d22d682a990628d2c518828c2),(274,p 0x1d74c5a85ad22d682a990628d2c518828c2),(491,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8915 : Forces 15 137 12 [1,3,0,0,7,0,0,9,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step8916 : Forces 15 137 12 [1,3,11,0,7,0,0,9,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step8917 : Forces 15 137 12 [1,3,0,11,7,0,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0xe9cc59d314916a4154c8314398834518828c2),(333,p 0xe9cc5992d4916a4154c8314398834518828c2)] ?_
  decide +kernel

theorem step17831 : Forces 15 137 13 [1,3,0,0,7,11,0,9,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step17832 : Forces 15 137 13 [1,3,12,0,7,11,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 9997 [(192,p 0x74e62ce9ca48c520b94730939478c41862083102),(577,p 0x74e62ce9aa48b520a92730939478c41862083102),(1154,p 0xc63039ce)] ?_
  decide +kernel

theorem step17833 : Forces 15 137 13 [1,3,0,12,7,11,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x74e62ce98a48b520a92730939439c834618830c2),(454,p 0x74e62ce98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step17834 : Forces 15 137 13 [1,3,0,0,7,11,12,9,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step17835 : Forces 15 137 13 [1,3,0,0,7,11,0,9,5,12,10,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x3a7316398a1cc49528e612728f34618830c2),(370,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step17836 : Forces 15 137 13 [1,3,0,0,7,11,0,9,5,0,10,12,6,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step8918 : Forces 15 137 12 [1,3,0,0,7,11,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17832⟩, step17833⟩, True.intro⟩, True.intro⟩, step17834⟩, True.intro⟩, True.intro⟩, step17835⟩, True.intro⟩, step17836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8919 : Forces 15 137 12 [1,3,0,0,7,0,11,9,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(492,p 0xe9cc59d314916a40a51c992628f2c518828c2),(328,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(164,p 0x74e62cb96a48a52088e628b2c418820c2),(164,p 0x74e62cb96a48a52088e628b24418820c2),(163,p 0x3a6b1654a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step8920 : Forces 15 137 12 [1,3,0,0,7,0,0,9,5,11,10,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x74e62c731431892a990628f34518828c2),(434,p 0x398c2278c62891c318818c2)] ?_
  decide +kernel

theorem step8921 : Forces 15 137 12 [1,3,0,0,7,0,0,9,5,0,10,11,6,2] [] Required := by
  refine priced 9999 [(351,p 0x3a729231482a992628f34618830c2),(175,p 0x3a62922d482a992628f2c518828c2),(263,p 0x325a922d4826990628d2c518828c2),(264,p 0x1729492678c628b24318818c2),(263,p 0x1529492678c628b1c318818c2)] ?_
  decide +kernel

theorem step3995 : Forces 15 137 11 [1,3,0,0,7,0,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8916⟩, step8917⟩, True.intro⟩, step8918⟩, step8919⟩, True.intro⟩, True.intro⟩, step8920⟩, True.intro⟩, step8921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8922 : Forces 15 137 12 [1,3,0,0,7,0,0,9,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step8923 : Forces 15 137 12 [1,3,11,0,7,0,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step8924 : Forces 15 137 12 [1,3,0,11,7,0,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step8925 : Forces 15 137 12 [1,3,0,0,7,11,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step8926 : Forces 15 137 12 [1,3,0,0,7,0,11,9,5,0,0,10,6,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step8927 : Forces 15 137 12 [1,3,0,0,7,0,0,9,5,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step8928 : Forces 15 137 12 [1,3,0,0,7,0,0,9,5,0,11,10,6,2] [] Required := by
  refine priced 9999 [(351,p 0x3a729231482a992628f34618830c2),(175,p 0x3a62922d482a992628f2c518828c2),(263,p 0x325a922d4826990628d2c518828c2),(264,p 0x1729492678c628b24318818c2),(263,p 0x1529492678c628b1c318818c2)] ?_
  decide +kernel

theorem step3996 : Forces 15 137 11 [1,3,0,0,7,0,0,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8923⟩, step8924⟩, True.intro⟩, step8925⟩, step8926⟩, True.intro⟩, True.intro⟩, step8927⟩, step8928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2003 : Forces 15 137 10 [1,3,0,0,7,0,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3990⟩, step3991⟩, True.intro⟩, step3992⟩, step3993⟩, True.intro⟩, True.intro⟩, step3994⟩, step3995⟩, step3996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2004 : Forces 15 137 10 [1,3,0,0,7,0,0,0,5,9,0,0,6,2] [] Required := by
  refine priced 5001 [(220,p 0x3ae9cb50e5a4baaa92628f34618830c2),(126,p 0x3ae9cb50c5a4baa990628d2c518828c2),(63,p 0x3ae98b50b5a4aaa88e628d2c518828c2),(94,p 0x1d5cb5a89a278c628b1c318818c2),(126,p 0x74b5ac9a268c628b1c318818c2)] ?_
  decide +kernel

end Pure15L137
