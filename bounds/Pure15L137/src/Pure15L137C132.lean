import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5250 : Forces 15 137 11 [1,3,0,8,0,0,6,0,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7595ca41c9a2394834518828c2),(2,p 0x1d5d754941c89e314824418820c2),(2,p 0x5d555321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5251 : Forces 15 137 11 [1,3,10,8,0,0,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step5252 : Forces 15 137 11 [1,3,0,8,10,0,6,0,0,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0xebabaa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step5253 : Forces 15 137 11 [1,3,0,8,0,10,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step5254 : Forces 15 137 11 [1,3,0,8,0,0,6,10,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step11940 : Forces 15 137 12 [1,3,0,8,0,0,6,0,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step11941 : Forces 15 137 12 [1,3,11,8,0,0,6,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step11942 : Forces 15 137 12 [1,3,0,8,11,0,6,0,10,0,0,9,5,2] [] Required := by
  refine priced 10003 [(526,p 0x75d31492e520e4c8314398834518828c2),(527,p 0x75b2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step11943 : Forces 15 137 12 [1,3,0,8,0,11,6,0,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x75d31492a520e25062239482c518828c2),(666,p 0x75729492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11944 : Forces 15 137 12 [1,3,0,8,0,0,6,11,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x75d314914a40a51c9a239482c518828c2),(666,p 0x3ab94a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step22073 : Forces 15 137 13 [1,3,0,8,0,0,6,0,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22074 : Forces 15 137 13 [1,3,12,8,0,0,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22075 : Forces 15 137 13 [1,3,0,8,12,0,6,0,10,11,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31142 : Forces 15 137 14 [1,3,0,8,0,12,6,0,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31143 : Forces 15 137 14 [1,3,13,8,0,12,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31144 : Forces 15 137 14 [1,3,0,8,13,12,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step39176 : Forces 15 137 16 [1,3,0,8,0,12,6,13,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39177 : Forces 15 137 16 [1,3,15,8,0,12,6,13,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step39178 : Forces 15 137 16 [1,3,0,8,15,12,6,13,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39179 : Forces 15 137 16 [1,3,0,8,0,12,6,13,10,11,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36536 : Forces 15 137 15 [1,3,0,8,0,12,6,13,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39177⟩, True.intro⟩, step39178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31145 : Forces 15 137 14 [1,3,0,8,0,12,6,13,10,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36536
  decide +kernel

theorem step31146 : Forces 15 137 14 [1,3,0,8,0,12,6,0,10,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22076 : Forces 15 137 13 [1,3,0,8,0,12,6,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step31142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31143⟩, True.intro⟩, step31144⟩, True.intro⟩, True.intro⟩, step31145⟩, True.intro⟩, True.intro⟩, step31146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22077 : Forces 15 137 13 [1,3,0,8,0,0,6,12,10,11,0,9,5,2] [] Required := by
  refine priced 10000 [(769,p 0xe9cb50b5a49a239482c518828c2),(257,p 0xe98b50b5a499e314824418820c2),(256,p 0x74b5a889e294824418820c2)] ?_
  decide +kernel

theorem step22078 : Forces 15 137 13 [1,3,0,8,0,0,6,0,10,11,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step11945 : Forces 15 137 12 [1,3,0,8,0,0,6,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22074⟩, True.intro⟩, step22075⟩, step22076⟩, True.intro⟩, step22077⟩, True.intro⟩, True.intro⟩, step22078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11946 : Forces 15 137 12 [1,3,0,8,0,0,6,0,10,0,11,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a6a925ca41c9a239482c518828c2),(833,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step5255 : Forces 15 137 11 [1,3,0,8,0,0,6,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11941⟩, True.intro⟩, step11942⟩, step11943⟩, True.intro⟩, step11944⟩, True.intro⟩, step11945⟩, step11946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11947 : Forces 15 137 12 [1,3,0,8,0,0,6,0,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c9a2394834518828c2),(2,p 0xe96b51754941c89e314824418820c2),(2,p 0x5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step11948 : Forces 15 137 12 [1,3,11,8,0,0,6,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step11949 : Forces 15 137 12 [1,3,0,8,11,0,6,0,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8cae520e4c8314398834518828c2),(527,p 0x74d5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step11950 : Forces 15 137 12 [1,3,0,8,0,11,6,0,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x74e5a8baa520e25062239482c518828c2),(666,p 0x74c5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11951 : Forces 15 137 12 [1,3,0,8,0,0,6,11,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x74e5a8b94940a49c9a239482c518828c2),(666,p 0x74c5a8a94940a49c89e314824418820c2)] ?_
  decide +kernel

theorem step22079 : Forces 15 137 13 [1,3,0,8,0,0,6,0,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22080 : Forces 15 137 13 [1,3,12,8,0,0,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22081 : Forces 15 137 13 [1,3,0,8,12,0,6,0,11,10,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31147 : Forces 15 137 14 [1,3,0,8,0,12,6,0,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31148 : Forces 15 137 14 [1,3,13,8,0,12,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31149 : Forces 15 137 14 [1,3,0,8,13,12,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step39180 : Forces 15 137 16 [1,3,0,8,0,12,6,13,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39181 : Forces 15 137 16 [1,3,15,8,0,12,6,13,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step39182 : Forces 15 137 16 [1,3,0,8,15,12,6,13,11,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad22c518828c2)] ?_
  decide +kernel

theorem step39183 : Forces 15 137 16 [1,3,0,8,0,12,6,13,11,10,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36537 : Forces 15 137 15 [1,3,0,8,0,12,6,13,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39181⟩, True.intro⟩, step39182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31150 : Forces 15 137 14 [1,3,0,8,0,12,6,13,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36537
  decide +kernel

theorem step31151 : Forces 15 137 14 [1,3,0,8,0,12,6,0,11,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22082 : Forces 15 137 13 [1,3,0,8,0,12,6,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31148⟩, True.intro⟩, step31149⟩, True.intro⟩, True.intro⟩, step31150⟩, True.intro⟩, True.intro⟩, step31151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22083 : Forces 15 137 13 [1,3,0,8,0,0,6,12,11,10,0,9,5,2] [] Required := by
  refine priced 10000 [(769,p 0xe9cb50b5a49a239482c518828c2),(257,p 0xe98b50b5a499e314824418820c2),(256,p 0x74b5a889e294824418820c2)] ?_
  decide +kernel

theorem step22084 : Forces 15 137 13 [1,3,0,8,0,0,6,0,11,10,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step11952 : Forces 15 137 12 [1,3,0,8,0,0,6,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22080⟩, True.intro⟩, step22081⟩, step22082⟩, True.intro⟩, step22083⟩, True.intro⟩, True.intro⟩, step22084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11953 : Forces 15 137 12 [1,3,0,8,0,0,6,0,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c9a2394834518828c2),(2,p 0x1754941c89e314824418820c2),(2,p 0x55321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5256 : Forces 15 137 11 [1,3,0,8,0,0,6,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step11947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11948⟩, True.intro⟩, step11949⟩, step11950⟩, True.intro⟩, step11951⟩, step11952⟩, True.intro⟩, step11953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5257 : Forces 15 137 11 [1,3,0,8,0,0,6,0,0,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x7595ca41c9a2394834518828c2),(1,p 0x5d754941c89e314824418820c2)] ?_
  decide +kernel

theorem step2381 : Forces 15 137 10 [1,3,0,8,0,0,6,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5251⟩, True.intro⟩, step5252⟩, step5253⟩, True.intro⟩, step5254⟩, step5255⟩, step5256⟩, step5257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2382 : Forces 15 137 10 [1,3,0,0,8,0,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c990628f34518828c2),(2,p 0x75d5d754941c88e628d24418820c2),(2,p 0x7575554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step5258 : Forces 15 137 11 [1,3,9,0,8,0,6,0,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4c831478c41852082902),(2,p 0x3aeaebaa4a0e44731468841842082102),(2,p 0x3abaaaa6420e3c63142108)] ?_
  decide +kernel

theorem step5259 : Forces 15 137 11 [1,3,9,10,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c99062873103186),(2,p 0x3aeaebaa4a0e4473143188),(2,p 0x1d5d555321071e318a)] ?_
  decide +kernel

theorem step5260 : Forces 15 137 11 [1,3,9,0,8,10,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10007 [(455,p 0x1d75d755290712830941478e41872083902),(2727,p 0x65755344841c2108),(1818,p 0x32baa4a52)] ?_
  decide +kernel

theorem step5261 : Forces 15 137 11 [1,3,9,0,8,0,6,10,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x1d7595ca4a0524e4c831468a41852082902),(588,p 0x1d7595ca4a04a4e44831458a41852082902),(1765,p 0x6575494a4318c)] ?_
  decide +kernel

theorem step11954 : Forces 15 137 12 [1,3,9,0,8,0,6,0,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step11955 : Forces 15 137 12 [1,3,9,11,8,0,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step11956 : Forces 15 137 12 [1,3,9,0,8,11,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xebae98a495290712830941478e41862083102),(2,p 0x3ab94a5084202108),(4,p 0x5ca5284210)] ?_
  decide +kernel

theorem step11957 : Forces 15 137 12 [1,3,9,0,8,0,6,11,10,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48a520528e4c831468a41852082902),(1,p 0x195ca528318c)] ?_
  decide +kernel

theorem step36538 : Forces 15 137 15 [1,3,9,0,8,0,6,0,10,11,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step36539 : Forces 15 137 15 [1,3,9,14,8,0,6,0,10,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step39184 : Forces 15 137 16 [1,3,9,0,8,14,6,0,10,11,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x75d396a18b497290712830841478c41852082902),(2,p 0x3ae96b50b5a4a92838841868841842082102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39185 : Forces 15 137 16 [1,3,9,15,8,14,6,0,10,11,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step39186 : Forces 15 137 16 [1,3,9,0,8,14,6,15,10,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39187 : Forces 15 137 16 [1,3,9,0,8,14,6,0,10,11,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a1cc4972d0714830941478e41872083902),(3,p 0xc6304210)] ?_
  decide +kernel

theorem step39188 : Forces 15 137 16 [1,3,9,0,8,14,6,0,10,11,0,15,5,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step36540 : Forces 15 137 15 [1,3,9,0,8,14,6,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step39184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39186⟩, True.intro⟩, True.intro⟩, step39187⟩, step39188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36541 : Forces 15 137 15 [1,3,9,0,8,0,6,14,10,11,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d74c5a85ad244831468a41852082902),(2,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step39189 : Forces 15 137 16 [1,3,9,0,8,0,6,0,10,11,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39190 : Forces 15 137 16 [1,3,9,15,8,0,6,0,10,11,14,0,5,2] [] Required := by
  refine collision 1 5 8 11 35 ?_
  decide +kernel

theorem step39191 : Forces 15 137 16 [1,3,9,0,8,15,6,0,10,11,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step39192 : Forces 15 137 16 [1,3,9,0,8,0,6,15,10,11,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step40992 : Forces 15 137 17 [1,3,9,0,8,0,6,0,10,11,14,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step40993 : Forces 15 137 17 [1,3,9,16,8,0,6,0,10,11,14,15,5,2] [] Required := by
  refine collision 1 5 10 14 36 ?_
  decide +kernel

theorem step40994 : Forces 15 137 17 [1,3,9,0,8,16,6,0,10,11,14,15,5,2] [] Required := by
  refine collision 5 7 11 14 22 ?_
  decide +kernel

theorem step40995 : Forces 15 137 17 [1,3,9,0,8,0,6,16,10,11,14,15,5,2] [] Required := by
  refine collision 6 8 11 14 22 ?_
  decide +kernel

theorem step39193 : Forces 15 137 16 [1,3,9,0,8,0,6,0,10,11,14,15,5,2] [] Required := by
  refine splitGap ?_ step40992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40993⟩, True.intro⟩, step40994⟩, True.intro⟩, step40995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36542 : Forces 15 137 15 [1,3,9,0,8,0,6,0,10,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step39189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39190⟩, True.intro⟩, step39191⟩, True.intro⟩, step39192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36543 : Forces 15 137 15 [1,3,9,0,8,0,6,0,10,11,0,14,5,2] [] Required := by
  refine collision 8 10 11 14 21 ?_
  decide +kernel

theorem step31152 : Forces 15 137 14 [1,3,9,0,8,0,6,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step36538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36539⟩, True.intro⟩, step36540⟩, True.intro⟩, step36541⟩, True.intro⟩, True.intro⟩, step36542⟩, step36543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22085 : Forces 15 137 13 [1,3,9,0,8,0,6,0,10,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step31152
  decide +kernel

theorem step11958 : Forces 15 137 12 [1,3,9,0,8,0,6,0,10,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step22085
  decide +kernel

theorem step11959 : Forces 15 137 12 [1,3,9,0,8,0,6,0,10,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc5992d492a4a0e44731468a41852082902),(2,p 0x318c14a508420318c),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11960 : Forces 15 137 12 [1,3,9,0,8,0,6,0,10,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1084063182108)] ?_
  decide +kernel

theorem step5262 : Forces 15 137 11 [1,3,9,0,8,0,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11955⟩, True.intro⟩, step11956⟩, True.intro⟩, step11957⟩, True.intro⟩, step11958⟩, step11959⟩, step11960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11961 : Forces 15 137 12 [1,3,9,0,8,0,6,0,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step11962 : Forces 15 137 12 [1,3,9,11,8,0,6,0,0,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step11963 : Forces 15 137 12 [1,3,9,0,8,11,6,0,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0xeba72d4657290712830941478c41862083102),(715,p 0x3ab96b51544841c2108),(714,p 0x192d6b264210)] ?_
  decide +kernel

theorem step11964 : Forces 15 137 12 [1,3,9,0,8,0,6,11,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(217,p 0xeba72d45ca4a0524e4c831478e41862083102),(870,p 0xeba62d45ca4a0524e44831458a41852082902),(1956,p 0xc96b5894a4318c)] ?_
  decide +kernel

theorem step36544 : Forces 15 137 15 [1,3,9,0,8,0,6,0,11,10,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step36545 : Forces 15 137 15 [1,3,9,14,8,0,6,0,11,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step39194 : Forces 15 137 16 [1,3,9,0,8,14,6,0,11,10,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x75d396a18b497290712830841478c41852082902),(2,p 0x3ae96b50b5a4a92838841868841842082102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39195 : Forces 15 137 16 [1,3,9,15,8,14,6,0,11,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step39196 : Forces 15 137 16 [1,3,9,0,8,14,6,15,11,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39197 : Forces 15 137 16 [1,3,9,0,8,14,6,0,11,10,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a1cc4972d0714830941478e41872083902),(3,p 0xc6304210)] ?_
  decide +kernel

theorem step39198 : Forces 15 137 16 [1,3,9,0,8,14,6,0,11,10,0,15,5,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step36546 : Forces 15 137 15 [1,3,9,0,8,14,6,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step39194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39196⟩, True.intro⟩, True.intro⟩, step39197⟩, step39198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36547 : Forces 15 137 15 [1,3,9,0,8,0,6,14,11,10,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d74c5a85ad244831468a41852082902),(2,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step39199 : Forces 15 137 16 [1,3,9,0,8,0,6,0,11,10,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39200 : Forces 15 137 16 [1,3,9,15,8,0,6,0,11,10,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step39201 : Forces 15 137 16 [1,3,9,0,8,15,6,0,11,10,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step39202 : Forces 15 137 16 [1,3,9,0,8,0,6,15,11,10,14,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39203 : Forces 15 137 16 [1,3,9,0,8,0,6,0,11,10,14,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step36548 : Forces 15 137 15 [1,3,9,0,8,0,6,0,11,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step39199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39200⟩, True.intro⟩, step39201⟩, True.intro⟩, step39202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36549 : Forces 15 137 15 [1,3,9,0,8,0,6,0,11,10,0,14,5,2] [] Required := by
  refine collision 8 10 11 14 21 ?_
  decide +kernel

theorem step31153 : Forces 15 137 14 [1,3,9,0,8,0,6,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step36544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36545⟩, True.intro⟩, step36546⟩, True.intro⟩, step36547⟩, True.intro⟩, True.intro⟩, step36548⟩, step36549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22086 : Forces 15 137 13 [1,3,9,0,8,0,6,0,11,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step31153
  decide +kernel

theorem step11965 : Forces 15 137 12 [1,3,9,0,8,0,6,0,11,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step22086
  decide +kernel

theorem step11966 : Forces 15 137 12 [1,3,9,0,8,0,6,0,0,10,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0xe9cc58e628baa520e44831468a41852082902),(1,p 0x63184c8420318c),(1,p 0x4c8420318c),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step11967 : Forces 15 137 12 [1,3,9,0,8,0,6,0,0,10,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8baa520e44831468a41852082902),(477,p 0xb5acaa2420e3c63142108),(476,p 0xb5acaa2420e3463142108),(476,p 0x2d6b2a42103463142108)] ?_
  decide +kernel

theorem step5263 : Forces 15 137 11 [1,3,9,0,8,0,6,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11962⟩, True.intro⟩, step11963⟩, True.intro⟩, step11964⟩, step11965⟩, True.intro⟩, step11966⟩, step11967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5264 : Forces 15 137 11 [1,3,9,0,8,0,6,0,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b32baa4a0e44731468a41852082902),(2,p 0x18c6154c8420318c),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step5265 : Forces 15 137 11 [1,3,9,0,8,0,6,0,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xbaa99084063182108)] ?_
  decide +kernel

theorem step2383 : Forces 15 137 10 [1,3,9,0,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5259⟩, True.intro⟩, step5260⟩, True.intro⟩, step5261⟩, step5262⟩, step5263⟩, step5264⟩, step5265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2384 : Forces 15 137 10 [1,3,0,9,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(128,p 0x3aebacae520e4c8314418834518828c2),(641,p 0x3aebacae520e4c8314398834518828c2),(128,p 0x3aeb2baa520e4c831439882c518828c2),(129,p 0x3aeaeaaa4a0e44731439882c518828c2),(128,p 0x1ac6154c8420318c),(128,p 0x318c264210)] ?_
  decide +kernel

theorem step2385 : Forces 15 137 10 [1,3,0,0,8,9,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(192,p 0x3aebaeae5a0e29061282913c718838c2),(193,p 0x3aebacae520e250612829134618830c2),(192,p 0x3aebacae520e250612828f34518828c2),(961,p 0xeb2baa990838b1c318818c2)] ?_
  decide +kernel

theorem step5266 : Forces 15 137 11 [1,3,0,0,8,0,6,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96940a49c990628f34518828c2),(2,p 0x3aeaeb94940949c88e628d24418820c2),(2,p 0x1d5d55494a078c62891c318818c2)] ?_
  decide +kernel

theorem step5267 : Forces 15 137 11 [1,3,10,0,8,0,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x1d7595ca4a0524e4c831468a41852082902),(588,p 0x1d7595ca4a04a4e44831458a41852082902),(1765,p 0x6575494a4318c)] ?_
  decide +kernel

theorem step5268 : Forces 15 137 11 [1,3,0,10,8,0,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 98 [(1,p 0x1d75d64b4a0524e4c9314418834518828c2),(6,p 0x1d75d64b4a0524e4c8314398834518828c2),(1,p 0x1d7595ca4a0524e4c8314398834518828c2),(2,p 0x1d7595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step5269 : Forces 15 137 11 [1,3,0,0,8,10,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step5270 : Forces 15 137 11 [1,3,0,0,8,0,6,9,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d75d314916a40a51c992628f2c518828c2),(476,p 0x1d7592d4914a40a51c990628d2c518828c2),(477,p 0x7595ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step5271 : Forces 15 137 11 [1,3,0,0,8,0,6,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step5272 : Forces 15 137 11 [1,3,0,0,8,0,6,9,0,0,10,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1d398b3ab96940a49c992628f2c518828c2),(1,p 0x1d398b3ab96940a49c990628d2c518828c2),(1,p 0x1d398b36b94940a49c990628d2c518828c2),(1,p 0x1d398b2ea92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step5273 : Forces 15 137 11 [1,3,0,0,8,0,6,9,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 13 15 ?_
  decide +kernel

theorem step2386 : Forces 15 137 10 [1,3,0,0,8,0,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5267⟩, step5268⟩, True.intro⟩, step5269⟩, True.intro⟩, True.intro⟩, step5270⟩, step5271⟩, step5272⟩, step5273⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
