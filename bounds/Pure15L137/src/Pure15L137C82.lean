import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4666 : Forces 15 137 11 [1,3,0,0,6,0,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96940a49c990628f34518828c2),(2,p 0x3aeaeb94940949c88e628d24418820c2),(2,p 0x1d5d55494a078c62891c318818c2)] ?_
  decide +kernel

theorem step4667 : Forces 15 137 11 [1,3,10,0,6,0,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x1d7595ca4a0524e4c831468a41852082902),(588,p 0x1d7595ca4a04a4e44831458a41852082902),(1765,p 0x6575494a4318c)] ?_
  decide +kernel

theorem step4668 : Forces 15 137 11 [1,3,0,10,6,0,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 98 [(1,p 0x1d75d64b4a0524e4c9314418834518828c2),(6,p 0x1d75d64b4a0524e4c8314398834518828c2),(1,p 0x1d7595ca4a0524e4c8314398834518828c2),(2,p 0x1d7595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step4669 : Forces 15 137 11 [1,3,0,0,6,10,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step10288 : Forces 15 137 12 [1,3,0,0,6,0,9,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step10289 : Forces 15 137 12 [1,3,11,0,6,0,9,8,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebad96a48b520528e4c931468a41852082902),(526,p 0x3ab94a5063182108)] ?_
  decide +kernel

theorem step10290 : Forces 15 137 12 [1,3,0,11,6,0,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step10291 : Forces 15 137 12 [1,3,0,0,6,11,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step10292 : Forces 15 137 12 [1,3,0,0,6,0,9,8,10,11,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x75d396a18b48b5a0992628f2c518828c2),(247,p 0x75d396a16b48b5a0990628d2c518828c2),(247,p 0x3ae98b50b5a4990628d2c518828c2),(247,p 0x74b5ac78c628b1c318818c2),(123,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step10293 : Forces 15 137 12 [1,3,0,0,6,0,9,8,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(645,p 0xe9cc59b2d4916a40a51c990628d2c518828c2),(322,p 0x3a73165ca52488e628b24318818c2)] ?_
  decide +kernel

theorem step10294 : Forces 15 137 12 [1,3,0,0,6,0,9,8,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4670 : Forces 15 137 11 [1,3,0,0,6,0,9,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10289⟩, step10290⟩, True.intro⟩, step10291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10292⟩, step10293⟩, step10294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4671 : Forces 15 137 11 [1,3,0,0,6,0,9,8,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step4672 : Forces 15 137 11 [1,3,0,0,6,0,9,8,0,0,10,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1d398b3ab96940a49c992628f2c518828c2),(1,p 0x1d398b3ab96940a49c990628d2c518828c2),(1,p 0x1d398b36b94940a49c990628d2c518828c2),(1,p 0x1d398b2ea92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step4673 : Forces 15 137 11 [1,3,0,0,6,0,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step2260 : Forces 15 137 10 [1,3,0,0,6,0,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4667⟩, step4668⟩, True.intro⟩, step4669⟩, True.intro⟩, True.intro⟩, step4670⟩, step4671⟩, step4672⟩, step4673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4674 : Forces 15 137 11 [1,3,0,0,6,0,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step10295 : Forces 15 137 12 [1,3,10,0,6,0,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c831478c41852082902),(2,p 0x1d7572d4914a41344731468841842082102),(2,p 0xeaea94a4913c63142108)] ?_
  decide +kernel

theorem step10296 : Forces 15 137 12 [1,3,10,11,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10297 : Forces 15 137 12 [1,3,10,0,6,11,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step10298 : Forces 15 137 12 [1,3,10,0,6,0,11,8,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebac96a48a520528e4c831468a41852082902),(1,p 0x195ca528318c),(1,p 0xcae5294)] ?_
  decide +kernel

theorem step10299 : Forces 15 137 12 [1,3,10,0,6,0,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xeba6ad42d6916b4154c831468a41852082902),(1,p 0xd96b58f3463142108)] ?_
  decide +kernel

theorem step10300 : Forces 15 137 12 [1,3,10,0,6,0,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc5992d4916a41344831468a41852082902),(2,p 0x6318294a1e318c)] ?_
  decide +kernel

theorem step10301 : Forces 15 137 12 [1,3,10,0,6,0,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 10003 [(667,p 0x7592d4914a41344731468a41852082902),(2000,p 0x2ea94a4913463142108),(2000,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step4675 : Forces 15 137 11 [1,3,10,0,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10296⟩, True.intro⟩, step10297⟩, step10298⟩, True.intro⟩, True.intro⟩, step10299⟩, step10300⟩, step10301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4676 : Forces 15 137 11 [1,3,0,10,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x1d75d314916a4154c9314418834618830c2),(137,p 0x1d75d314916a4154c8314418834518828c2),(574,p 0x1d75d314916a4154c8314398834518828c2),(137,p 0x1d7592d4914a4154c831439882c518828c2),(92,p 0x1d757294914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step10302 : Forces 15 137 12 [1,3,0,0,6,10,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step10303 : Forces 15 137 12 [1,3,11,0,6,10,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a48b520a92730939478c41862083102),(370,p 0x3ab94a50739c2108),(1482,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step10304 : Forces 15 137 12 [1,3,0,11,6,10,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10305 : Forces 15 137 12 [1,3,0,0,6,10,11,8,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step10306 : Forces 15 137 12 [1,3,0,0,6,10,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step19564 : Forces 15 137 13 [1,3,0,0,6,10,0,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19565 : Forces 15 137 13 [1,3,12,0,6,10,0,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step19566 : Forces 15 137 13 [1,3,0,12,6,10,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x74e62ce98a48b520a92730939439c834618830c2),(454,p 0x74e62ce98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step19567 : Forces 15 137 13 [1,3,0,0,6,10,12,8,9,0,11,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d398b3a62922d4814a38f34518828c2),(454,p 0x1d398b325a922d4814a38d2c518828c2),(455,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19568 : Forces 15 137 13 [1,3,0,0,6,10,0,8,9,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19569 : Forces 15 137 13 [1,3,0,0,6,10,0,8,9,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step10307 : Forces 15 137 12 [1,3,0,0,6,10,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19565⟩, step19566⟩, True.intro⟩, True.intro⟩, step19567⟩, True.intro⟩, True.intro⟩, step19568⟩, True.intro⟩, step19569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10308 : Forces 15 137 12 [1,3,0,0,6,10,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4677 : Forces 15 137 11 [1,3,0,0,6,10,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10303⟩, step10304⟩, True.intro⟩, True.intro⟩, step10305⟩, True.intro⟩, True.intro⟩, step10306⟩, step10307⟩, step10308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10309 : Forces 15 137 12 [1,3,0,0,6,0,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step10310 : Forces 15 137 12 [1,3,11,0,6,0,10,8,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebad96a48b520528e4c931468a41852082902),(526,p 0x3ab94a5063182108)] ?_
  decide +kernel

theorem step10311 : Forces 15 137 12 [1,3,0,11,6,0,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10312 : Forces 15 137 12 [1,3,0,0,6,11,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step10313 : Forces 15 137 12 [1,3,0,0,6,0,10,8,9,11,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x75d396a18b48b5a0992628f2c518828c2),(247,p 0x75d396a16b48b5a0990628d2c518828c2),(247,p 0x3ae98b50b5a4990628d2c518828c2),(247,p 0x74b5ac78c628b1c318818c2),(123,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step19570 : Forces 15 137 13 [1,3,0,0,6,0,10,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19571 : Forces 15 137 13 [1,3,12,0,6,0,10,8,9,0,11,0,5,2] [] Required := by
  refine priced 10002 [(229,p 0x74e62ce98a48b520528e4c931468a41852082902),(458,p 0x74e62cd96a48b520528e4c931468a41852082902),(229,p 0x74e62cd96a48b520528e4c831468a41852082902),(153,p 0x3a731664b52452904c831468a41852082902),(381,p 0xe63052943463142108)] ?_
  decide +kernel

theorem step19572 : Forces 15 137 13 [1,3,0,12,6,0,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19573 : Forces 15 137 13 [1,3,0,0,6,12,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19574 : Forces 15 137 13 [1,3,0,0,6,0,10,8,9,12,11,0,5,2] [] Required := by
  refine priced 9997 [(189,p 0x1d398b1cc50e624992628f34618830c2),(377,p 0x1d398b1cc50e624992628f34518828c2),(377,p 0xe9cc58c628992628d2c518828c2),(566,p 0xc63018c6)] ?_
  decide +kernel

theorem step19575 : Forces 15 137 13 [1,3,0,0,6,0,10,8,9,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step10314 : Forces 15 137 12 [1,3,0,0,6,0,10,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19571⟩, step19572⟩, True.intro⟩, step19573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19574⟩, True.intro⟩, step19575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10315 : Forces 15 137 12 [1,3,0,0,6,0,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4678 : Forces 15 137 11 [1,3,0,0,6,0,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10310⟩, step10311⟩, True.intro⟩, step10312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10313⟩, step10314⟩, step10315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4679 : Forces 15 137 11 [1,3,0,0,6,0,0,8,9,10,0,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0x1d74e5a872d231682ea92629134618830c2),(196,p 0x1d74e5a872d231682ea92628f34618830c2),(392,p 0x1d74d5a85ad22d682a990628d2c518828c2),(589,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10316 : Forces 15 137 12 [1,3,0,0,6,0,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step19576 : Forces 15 137 13 [1,3,11,0,6,0,0,8,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step19577 : Forces 15 137 13 [1,3,11,12,6,0,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step29840 : Forces 15 137 14 [1,3,11,0,6,12,0,8,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step29841 : Forces 15 137 14 [1,3,11,13,6,12,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step29842 : Forces 15 137 14 [1,3,11,0,6,12,13,8,9,0,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc59d314916a40a51c78c41852082902),(1,p 0x74e62cc96a48a52068a41852082902),(3,p 0xc6305294)] ?_
  decide +kernel

theorem step29843 : Forces 15 137 14 [1,3,11,0,6,12,0,8,9,13,10,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step29844 : Forces 15 137 14 [1,3,11,0,6,12,0,8,9,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step19578 : Forces 15 137 13 [1,3,11,0,6,12,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29841⟩, True.intro⟩, True.intro⟩, step29842⟩, True.intro⟩, True.intro⟩, step29843⟩, True.intro⟩, step29844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19579 : Forces 15 137 13 [1,3,11,0,6,0,12,8,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce96a48b520528e4c931468a41852082902),(357,p 0x3a731664b5245a904c831468a41852082902),(358,p 0xe63052943463142108)] ?_
  decide +kernel

theorem step19580 : Forces 15 137 13 [1,3,11,0,6,0,0,8,9,12,10,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step19581 : Forces 15 137 13 [1,3,11,0,6,0,0,8,9,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step10317 : Forces 15 137 12 [1,3,11,0,6,0,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19577⟩, True.intro⟩, step19578⟩, step19579⟩, True.intro⟩, True.intro⟩, step19580⟩, True.intro⟩, step19581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10318 : Forces 15 137 12 [1,3,0,11,6,0,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10319 : Forces 15 137 12 [1,3,0,0,6,11,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step19582 : Forces 15 137 13 [1,3,0,0,6,0,11,8,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19583 : Forces 15 137 13 [1,3,12,0,6,0,11,8,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce96a48b520528e4c931468a41852082902),(357,p 0x3a731664b5245a904c831468a41852082902),(358,p 0xe63052943463142108)] ?_
  decide +kernel

theorem step19584 : Forces 15 137 13 [1,3,0,12,6,0,11,8,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step19585 : Forces 15 137 13 [1,3,0,0,6,12,11,8,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d398b3a62922d4814a38f34518828c2),(454,p 0x1d398b325a922d4814a38d2c518828c2),(455,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19586 : Forces 15 137 13 [1,3,0,0,6,0,11,8,9,12,10,0,5,2] [] Required := by
  refine priced 9997 [(189,p 0x1d398b1cc50e624992628f34618830c2),(377,p 0x1d398b1cc50e624992628f34518828c2),(377,p 0xe9cc58c628992628d2c518828c2),(566,p 0xc63018c6)] ?_
  decide +kernel

theorem step19587 : Forces 15 137 13 [1,3,0,0,6,0,11,8,9,0,10,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10320 : Forces 15 137 12 [1,3,0,0,6,0,11,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19583⟩, step19584⟩, True.intro⟩, step19585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19586⟩, True.intro⟩, step19587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10321 : Forces 15 137 12 [1,3,0,0,6,0,0,8,9,11,10,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0xe9cc58e628731239882ea94628f34618830c2),(571,p 0x74e62c731431892a990628f34518828c2)] ?_
  decide +kernel

theorem step19588 : Forces 15 137 13 [1,3,0,0,6,0,0,8,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3a62922d482a990628f34518828c2),(2,p 0x2e5a9229482688e628d24418820c2),(2,p 0x1529492278c62891c318818c2)] ?_
  decide +kernel

theorem step19589 : Forces 15 137 13 [1,3,12,0,6,0,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19590 : Forces 15 137 13 [1,3,0,12,6,0,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19591 : Forces 15 137 13 [1,3,0,0,6,12,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step19592 : Forces 15 137 13 [1,3,0,0,6,0,12,8,9,0,10,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d314916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step19593 : Forces 15 137 13 [1,3,0,0,6,0,0,8,9,12,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step10322 : Forces 15 137 12 [1,3,0,0,6,0,0,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step19588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19589⟩, step19590⟩, True.intro⟩, step19591⟩, step19592⟩, True.intro⟩, True.intro⟩, step19593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4680 : Forces 15 137 11 [1,3,0,0,6,0,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10317⟩, step10318⟩, True.intro⟩, step10319⟩, step10320⟩, True.intro⟩, True.intro⟩, step10321⟩, True.intro⟩, step10322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4681 : Forces 15 137 11 [1,3,0,0,6,0,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2261 : Forces 15 137 10 [1,3,0,0,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4675⟩, step4676⟩, True.intro⟩, step4677⟩, step4678⟩, True.intro⟩, True.intro⟩, step4679⟩, step4680⟩, step4681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4682 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10323 : Forces 15 137 12 [1,3,10,0,6,0,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c9694154c831478c41852082902),(2,p 0x1d74b5a8b94941344731468841842082102),(2,p 0x74b5aca9294113c63142108)] ?_
  decide +kernel

theorem step10324 : Forces 15 137 12 [1,3,10,11,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a99062873103186),(2,p 0x1d74b5a8b9494134473143188),(2,p 0x3a5ad65494a089e318a)] ?_
  decide +kernel

theorem step10325 : Forces 15 137 12 [1,3,10,0,6,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d45cb4a0a92730839478c41862083102),(370,p 0x74b5aca92940739c2108),(2222,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step19594 : Forces 15 137 13 [1,3,10,0,6,0,11,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19595 : Forces 15 137 13 [1,3,10,12,6,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step19596 : Forces 15 137 13 [1,3,10,0,6,12,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x75d396a2e5a50292712930949478c41862083102),(715,p 0xd96b5894a42108),(2142,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step19597 : Forces 15 137 13 [1,3,10,0,6,0,11,8,12,9,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x3ae9ab50b5a45ad04c831468a41852082902),(526,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step19598 : Forces 15 137 13 [1,3,10,0,6,0,11,8,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step19599 : Forces 15 137 13 [1,3,10,0,6,0,11,8,0,9,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10326 : Forces 15 137 12 [1,3,10,0,6,0,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19595⟩, True.intro⟩, step19596⟩, True.intro⟩, True.intro⟩, step19597⟩, True.intro⟩, step19598⟩, step19599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10327 : Forces 15 137 12 [1,3,10,0,6,0,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xeba72d42d6916b4154c831468c41852082902),(477,p 0xe96b5913463142108),(476,p 0x1e318c)] ?_
  decide +kernel

theorem step10328 : Forces 15 137 12 [1,3,10,0,6,0,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b9694154c831468a41852082902)] ?_
  decide +kernel

theorem step10329 : Forces 15 137 12 [1,3,10,0,6,0,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a8b94941544831468a41852082902),(834,p 0x5cb5a8a9294113c63142908),(833,p 0x2d6b14948f3463142108)] ?_
  decide +kernel

theorem step4683 : Forces 15 137 11 [1,3,10,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10324⟩, True.intro⟩, step10325⟩, step10326⟩, True.intro⟩, step10327⟩, True.intro⟩, step10328⟩, step10329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4684 : Forces 15 137 11 [1,3,0,10,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(69,p 0x1d74e5a8c9694154c8314418834618830c2),(105,p 0x1d74e5a8c9694154c8314418834518828c2),(555,p 0x1d74e5a8c9694154c8314398834518828c2),(70,p 0x1d74e5a8b9694154c8314398834518828c2),(173,p 0x1d74c5a8b9494154c831439882c518828c2),(35,p 0x1d5cb5a8a9494113c631431882c518828c2)] ?_
  decide +kernel

theorem step10330 : Forces 15 137 12 [1,3,0,0,6,10,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10331 : Forces 15 137 12 [1,3,11,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xeba72d464b4a0a92730939478c41862083102),(769,p 0xd96b5894a439ce),(770,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step10332 : Forces 15 137 12 [1,3,0,11,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step10333 : Forces 15 137 12 [1,3,0,0,6,10,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xeba72d45cb4a0524e252612928f34518828c2),(1,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10334 : Forces 15 137 12 [1,3,0,0,6,10,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step10335 : Forces 15 137 12 [1,3,0,0,6,10,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step10336 : Forces 15 137 12 [1,3,0,0,6,10,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4685 : Forces 15 137 11 [1,3,0,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10331⟩, step10332⟩, True.intro⟩, True.intro⟩, step10333⟩, True.intro⟩, step10334⟩, True.intro⟩, step10335⟩, step10336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10337 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19600 : Forces 15 137 13 [1,3,11,0,6,0,10,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19601 : Forces 15 137 13 [1,3,11,12,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19602 : Forces 15 137 13 [1,3,11,0,6,12,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19603 : Forces 15 137 13 [1,3,11,0,6,0,10,8,12,9,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x3ae9cb50b5a45ad04c931468a41852082902),(357,p 0x1d74c5a85ad24c831468a41852082902),(179,p 0x3a5ad63c63142108),(179,p 0xe96b5863182108)] ?_
  decide +kernel

theorem step19604 : Forces 15 137 13 [1,3,11,0,6,0,10,8,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step19605 : Forces 15 137 13 [1,3,11,0,6,0,10,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step10338 : Forces 15 137 12 [1,3,11,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19601⟩, True.intro⟩, step19602⟩, True.intro⟩, True.intro⟩, step19603⟩, True.intro⟩, step19604⟩, step19605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10339 : Forces 15 137 12 [1,3,0,11,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0524e4c8314398834518828c2),(434,p 0xe96b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step10340 : Forces 15 137 12 [1,3,0,0,6,11,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a2e5a50292712930f2c518828c2),(834,p 0x1d5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10341 : Forces 15 137 12 [1,3,0,0,6,0,10,8,11,9,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x75d396a16b48b5a0992628f2c518828c2),(476,p 0x75d396a16b48b5a0990628d2c518828c2),(477,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step10342 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,9,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cc58e628b96940a49c990628f2c518828c2),(477,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10343 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4686 : Forces 15 137 11 [1,3,0,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10338⟩, step10339⟩, True.intro⟩, step10340⟩, True.intro⟩, True.intro⟩, step10341⟩, True.intro⟩, step10342⟩, step10343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4687 : Forces 15 137 11 [1,3,0,0,6,0,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x1d74e5a872d231682ea94629134618830c2),(166,p 0x1d74e5a86ad22d682aa92628f34618830c2),(500,p 0x1d74e5a85ad22d682a990628d2c518828c2),(500,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4688 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a990628d2c518828c2)] ?_
  decide +kernel

theorem step10344 : Forces 15 137 12 [1,3,0,0,6,0,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10345 : Forces 15 137 12 [1,3,11,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10346 : Forces 15 137 12 [1,3,0,11,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step10347 : Forces 15 137 12 [1,3,0,0,6,11,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step19606 : Forces 15 137 13 [1,3,0,0,6,0,11,8,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19607 : Forces 15 137 13 [1,3,12,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19608 : Forces 15 137 13 [1,3,0,12,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29845 : Forces 15 137 14 [1,3,0,0,6,12,11,8,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step29846 : Forces 15 137 14 [1,3,13,0,6,12,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29847 : Forces 15 137 14 [1,3,0,13,6,12,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step29848 : Forces 15 137 14 [1,3,0,0,6,12,11,8,13,9,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d2316816b39134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step29849 : Forces 15 137 14 [1,3,0,0,6,12,11,8,0,9,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step19609 : Forces 15 137 13 [1,3,0,0,6,12,11,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29846⟩, step29847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29848⟩, True.intro⟩, step29849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19610 : Forces 15 137 13 [1,3,0,0,6,0,11,8,12,9,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19611 : Forces 15 137 13 [1,3,0,0,6,0,11,8,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10348 : Forces 15 137 12 [1,3,0,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step19606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19607⟩, step19608⟩, True.intro⟩, step19609⟩, True.intro⟩, True.intro⟩, step19610⟩, True.intro⟩, step19611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10349 : Forces 15 137 12 [1,3,0,0,6,0,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 10002 [(242,p 0x74e5a872d235682ea94629134618830c2),(323,p 0x74e5a862d22d682a990628f34518828c2),(161,p 0x74e5a862d22d682a990628d2c518828c2),(806,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10350 : Forces 15 137 12 [1,3,0,0,6,0,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4689 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step10344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10345⟩, step10346⟩, True.intro⟩, step10347⟩, step10348⟩, True.intro⟩, step10349⟩, True.intro⟩, step10350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2262 : Forces 15 137 10 [1,3,0,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4683⟩, step4684⟩, True.intro⟩, step4685⟩, step4686⟩, True.intro⟩, step4687⟩, True.intro⟩, step4688⟩, step4689⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
