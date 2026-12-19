import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4722 : Forces 15 137 11 [1,3,0,0,6,0,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step10449 : Forces 15 137 12 [1,3,10,0,6,0,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c831478c41852082902),(2,p 0x1d7572d4914a41344731468841842082102),(2,p 0xeaea94a4913c63142108)] ?_
  decide +kernel

theorem step10450 : Forces 15 137 12 [1,3,10,11,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10451 : Forces 15 137 12 [1,3,10,0,6,11,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step10452 : Forces 15 137 12 [1,3,10,0,6,0,11,9,8,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebac96a48a520528e4c831468a41852082902),(1,p 0x195ca528318c),(1,p 0xcae5294)] ?_
  decide +kernel

theorem step10453 : Forces 15 137 12 [1,3,10,0,6,0,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xeba6ad42d6916b4154c831468a41852082902),(1,p 0xd96b58f3463142108)] ?_
  decide +kernel

theorem step10454 : Forces 15 137 12 [1,3,10,0,6,0,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc5992d4916a41344831468a41852082902),(2,p 0x6318294a1e318c)] ?_
  decide +kernel

theorem step10455 : Forces 15 137 12 [1,3,10,0,6,0,0,9,8,0,0,11,5,2] [] Required := by
  refine priced 10003 [(667,p 0x7592d4914a41344731468a41852082902),(2000,p 0x2ea94a4913463142108),(2000,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step4723 : Forces 15 137 11 [1,3,10,0,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10450⟩, True.intro⟩, step10451⟩, step10452⟩, True.intro⟩, True.intro⟩, step10453⟩, step10454⟩, step10455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4724 : Forces 15 137 11 [1,3,0,10,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x1d75d314916a4154c9314418834618830c2),(137,p 0x1d75d314916a4154c8314418834518828c2),(574,p 0x1d75d314916a4154c8314398834518828c2),(137,p 0x1d7592d4914a4154c831439882c518828c2),(92,p 0x1d757294914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step10456 : Forces 15 137 12 [1,3,0,0,6,10,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step10457 : Forces 15 137 12 [1,3,11,0,6,10,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a48b520a92730939478c41862083102),(370,p 0x3ab94a50739c2108),(1482,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step10458 : Forces 15 137 12 [1,3,0,11,6,10,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10459 : Forces 15 137 12 [1,3,0,0,6,10,11,9,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step10460 : Forces 15 137 12 [1,3,0,0,6,10,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step19774 : Forces 15 137 13 [1,3,0,0,6,10,0,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19775 : Forces 15 137 13 [1,3,12,0,6,10,0,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step19776 : Forces 15 137 13 [1,3,0,12,6,10,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step29934 : Forces 15 137 14 [1,3,0,0,6,10,12,9,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step29935 : Forces 15 137 14 [1,3,13,0,6,10,12,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step29936 : Forces 15 137 14 [1,3,0,13,6,10,12,9,8,0,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step29937 : Forces 15 137 14 [1,3,0,0,6,10,12,9,8,13,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29938 : Forces 15 137 14 [1,3,0,0,6,10,12,9,8,0,11,13,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step19777 : Forces 15 137 13 [1,3,0,0,6,10,12,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step29934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29935⟩, step29936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29937⟩, True.intro⟩, step29938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19778 : Forces 15 137 13 [1,3,0,0,6,10,0,9,8,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19779 : Forces 15 137 13 [1,3,0,0,6,10,0,9,8,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step10461 : Forces 15 137 12 [1,3,0,0,6,10,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19775⟩, step19776⟩, True.intro⟩, True.intro⟩, step19777⟩, True.intro⟩, True.intro⟩, step19778⟩, True.intro⟩, step19779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10462 : Forces 15 137 12 [1,3,0,0,6,10,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4725 : Forces 15 137 11 [1,3,0,0,6,10,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10457⟩, step10458⟩, True.intro⟩, True.intro⟩, step10459⟩, True.intro⟩, True.intro⟩, step10460⟩, step10461⟩, step10462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10463 : Forces 15 137 12 [1,3,0,0,6,0,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step10464 : Forces 15 137 12 [1,3,11,0,6,0,10,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebad96a48b520528e4c931468a41852082902),(526,p 0x3ab94a5063182108)] ?_
  decide +kernel

theorem step10465 : Forces 15 137 12 [1,3,0,11,6,0,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10466 : Forces 15 137 12 [1,3,0,0,6,11,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step10467 : Forces 15 137 12 [1,3,0,0,6,0,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step19780 : Forces 15 137 13 [1,3,0,0,6,0,10,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29939 : Forces 15 137 14 [1,3,12,0,6,0,10,9,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29940 : Forces 15 137 14 [1,3,12,13,6,0,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step29941 : Forces 15 137 14 [1,3,12,0,6,13,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step29942 : Forces 15 137 14 [1,3,12,0,6,0,10,9,8,13,11,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73144c831478a41852082902),(702,p 0x74e62c73144c831468a41852082902),(175,p 0x73183c63142108),(702,p 0x318c)] ?_
  decide +kernel

theorem step29943 : Forces 15 137 14 [1,3,12,0,6,0,10,9,8,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step19781 : Forces 15 137 13 [1,3,12,0,6,0,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step29939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29940⟩, True.intro⟩, step29941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29942⟩, True.intro⟩, step29943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19782 : Forces 15 137 13 [1,3,0,12,6,0,10,9,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step19783 : Forces 15 137 13 [1,3,0,0,6,12,10,9,8,0,11,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d398b3a62922d4814a38f34518828c2),(454,p 0x1d398b325a922d4814a38d2c518828c2),(455,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19784 : Forces 15 137 13 [1,3,0,0,6,0,10,9,8,12,11,0,5,2] [] Required := by
  refine priced 9997 [(189,p 0x1d398b1cc50e624992628f34618830c2),(377,p 0x1d398b1cc50e624992628f34518828c2),(377,p 0xe9cc58c628992628d2c518828c2),(566,p 0xc63018c6)] ?_
  decide +kernel

theorem step19785 : Forces 15 137 13 [1,3,0,0,6,0,10,9,8,0,11,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10468 : Forces 15 137 12 [1,3,0,0,6,0,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19781⟩, step19782⟩, True.intro⟩, step19783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19784⟩, True.intro⟩, step19785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19786 : Forces 15 137 13 [1,3,0,0,6,0,10,9,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19787 : Forces 15 137 13 [1,3,12,0,6,0,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19788 : Forces 15 137 13 [1,3,0,12,6,0,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19789 : Forces 15 137 13 [1,3,0,0,6,12,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step19790 : Forces 15 137 13 [1,3,0,0,6,0,10,9,8,12,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19791 : Forces 15 137 13 [1,3,0,0,6,0,10,9,8,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d314916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step10469 : Forces 15 137 12 [1,3,0,0,6,0,10,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step19786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19787⟩, step19788⟩, True.intro⟩, step19789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19790⟩, step19791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4726 : Forces 15 137 11 [1,3,0,0,6,0,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10464⟩, step10465⟩, True.intro⟩, step10466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10467⟩, step10468⟩, step10469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4727 : Forces 15 137 11 [1,3,0,0,6,0,0,9,8,10,0,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0x1d74e5a872d231682ea92629134618830c2),(196,p 0x1d74e5a872d231682ea92628f34618830c2),(392,p 0x1d74d5a85ad22d682a990628d2c518828c2),(589,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10470 : Forces 15 137 12 [1,3,0,0,6,0,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step19792 : Forces 15 137 13 [1,3,11,0,6,0,0,9,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step19793 : Forces 15 137 13 [1,3,11,12,6,0,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step29944 : Forces 15 137 14 [1,3,11,0,6,12,0,9,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step29945 : Forces 15 137 14 [1,3,11,13,6,12,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step29946 : Forces 15 137 14 [1,3,11,0,6,12,13,9,8,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62cc96a48b52068a41852082902),(2,p 0xc6305294)] ?_
  decide +kernel

theorem step29947 : Forces 15 137 14 [1,3,11,0,6,12,0,9,8,13,10,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step29948 : Forces 15 137 14 [1,3,11,0,6,12,0,9,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step19794 : Forces 15 137 13 [1,3,11,0,6,12,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29945⟩, True.intro⟩, True.intro⟩, step29946⟩, True.intro⟩, True.intro⟩, step29947⟩, True.intro⟩, step29948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29949 : Forces 15 137 14 [1,3,11,0,6,0,12,9,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29950 : Forces 15 137 14 [1,3,11,13,6,0,12,9,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step40654 : Forces 15 137 17 [1,3,11,0,6,13,12,9,8,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40655 : Forces 15 137 17 [1,3,11,16,6,13,12,9,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step40656 : Forces 15 137 17 [1,3,11,0,6,13,12,9,8,16,10,0,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step40657 : Forces 15 137 17 [1,3,11,0,6,13,12,9,8,0,10,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step38813 : Forces 15 137 16 [1,3,11,0,6,13,12,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step40654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40656⟩, True.intro⟩, step40657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35998 : Forces 15 137 15 [1,3,11,0,6,13,12,9,8,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38813
  decide +kernel

theorem step29951 : Forces 15 137 14 [1,3,11,0,6,13,12,9,8,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step35998
  decide +kernel

theorem step29952 : Forces 15 137 14 [1,3,11,0,6,0,12,9,8,13,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29953 : Forces 15 137 14 [1,3,11,0,6,0,12,9,8,0,10,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step19795 : Forces 15 137 13 [1,3,11,0,6,0,12,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29950⟩, True.intro⟩, step29951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29952⟩, True.intro⟩, step29953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19796 : Forces 15 137 13 [1,3,11,0,6,0,0,9,8,12,10,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step19797 : Forces 15 137 13 [1,3,11,0,6,0,0,9,8,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step10471 : Forces 15 137 12 [1,3,11,0,6,0,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19793⟩, True.intro⟩, step19794⟩, step19795⟩, True.intro⟩, True.intro⟩, step19796⟩, True.intro⟩, step19797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10472 : Forces 15 137 12 [1,3,0,11,6,0,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step10473 : Forces 15 137 12 [1,3,0,0,6,11,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step19798 : Forces 15 137 13 [1,3,0,0,6,0,11,9,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29954 : Forces 15 137 14 [1,3,12,0,6,0,11,9,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29955 : Forces 15 137 14 [1,3,12,13,6,0,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step35999 : Forces 15 137 15 [1,3,12,0,6,13,11,9,8,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36000 : Forces 15 137 15 [1,3,12,14,6,13,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36001 : Forces 15 137 15 [1,3,12,0,6,13,11,9,8,14,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step36002 : Forces 15 137 15 [1,3,12,0,6,13,11,9,8,0,10,14,5,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step29956 : Forces 15 137 14 [1,3,12,0,6,13,11,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step35999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36001⟩, True.intro⟩, step36002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29957 : Forces 15 137 14 [1,3,12,0,6,0,11,9,8,13,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29958 : Forces 15 137 14 [1,3,12,0,6,0,11,9,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19799 : Forces 15 137 13 [1,3,12,0,6,0,11,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29955⟩, True.intro⟩, step29956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29957⟩, True.intro⟩, step29958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19800 : Forces 15 137 13 [1,3,0,12,6,0,11,9,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step29959 : Forces 15 137 14 [1,3,0,0,6,12,11,9,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step29960 : Forces 15 137 14 [1,3,13,0,6,12,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step29961 : Forces 15 137 14 [1,3,0,13,6,12,11,9,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e34518828c2),(2,p 0x3a73165cb524529024418820c2),(2,p 0x398c2a52921c318818c2)] ?_
  decide +kernel

theorem step29962 : Forces 15 137 14 [1,3,0,0,6,12,11,9,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step29963 : Forces 15 137 14 [1,3,0,0,6,12,11,9,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19801 : Forces 15 137 13 [1,3,0,0,6,12,11,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29960⟩, step29961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29962⟩, True.intro⟩, step29963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19802 : Forces 15 137 13 [1,3,0,0,6,0,11,9,8,12,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19803 : Forces 15 137 13 [1,3,0,0,6,0,11,9,8,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step10474 : Forces 15 137 12 [1,3,0,0,6,0,11,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19799⟩, step19800⟩, True.intro⟩, step19801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19802⟩, True.intro⟩, step19803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10475 : Forces 15 137 12 [1,3,0,0,6,0,0,9,8,11,10,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0xe9cc58e628731239882ea94628f34618830c2),(571,p 0x74e62c731431892a990628f34518828c2)] ?_
  decide +kernel

theorem step19804 : Forces 15 137 13 [1,3,0,0,6,0,0,9,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3a62922d482a990628f34518828c2),(2,p 0x2e5a9229482688e628d24418820c2),(2,p 0x1529492278c62891c318818c2)] ?_
  decide +kernel

theorem step19805 : Forces 15 137 13 [1,3,12,0,6,0,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19806 : Forces 15 137 13 [1,3,0,12,6,0,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19807 : Forces 15 137 13 [1,3,0,0,6,12,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step19808 : Forces 15 137 13 [1,3,0,0,6,0,12,9,8,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step19809 : Forces 15 137 13 [1,3,0,0,6,0,0,9,8,12,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step10476 : Forces 15 137 12 [1,3,0,0,6,0,0,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step19804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19805⟩, step19806⟩, True.intro⟩, step19807⟩, step19808⟩, True.intro⟩, True.intro⟩, step19809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4728 : Forces 15 137 11 [1,3,0,0,6,0,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10471⟩, step10472⟩, True.intro⟩, step10473⟩, step10474⟩, True.intro⟩, True.intro⟩, step10475⟩, True.intro⟩, step10476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4729 : Forces 15 137 11 [1,3,0,0,6,0,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2270 : Forces 15 137 10 [1,3,0,0,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4723⟩, step4724⟩, True.intro⟩, step4725⟩, step4726⟩, True.intro⟩, True.intro⟩, step4727⟩, step4728⟩, step4729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4730 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa990628f34518828c2),(2,p 0x3ae96b50b5a4aa688e628d24418820c2),(2,p 0x74b5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step10477 : Forces 15 137 12 [1,3,10,0,6,0,0,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d54c831478c41852082902),(2,p 0x1d74b5a85ad255344731468841842082102),(2,p 0x3a5ad64d13c63142108)] ?_
  decide +kernel

theorem step10478 : Forces 15 137 12 [1,3,10,11,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step10479 : Forces 15 137 12 [1,3,10,0,6,11,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step19810 : Forces 15 137 13 [1,3,10,0,6,0,11,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19811 : Forces 15 137 13 [1,3,10,12,6,0,11,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19812 : Forces 15 137 13 [1,3,10,0,6,12,11,0,8,9,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d396a1cb4972d0714830a41478e41862083102),(2,p 0x75d396a1cb497290712830941478c41862083102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step38814 : Forces 15 137 16 [1,3,10,0,6,0,11,12,8,9,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step38815 : Forces 15 137 16 [1,3,10,15,6,0,11,12,8,9,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step38816 : Forces 15 137 16 [1,3,10,0,6,15,11,12,8,9,0,0,5,2] [] Required := by
  refine priced 10001 [(482,p 0xeba72d4396916b40b59c78c41862083102),(241,p 0x75d396a18b48b5a078c41862083102),(602,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step38817 : Forces 15 137 16 [1,3,10,0,6,0,11,12,8,9,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step38818 : Forces 15 137 16 [1,3,10,0,6,0,11,12,8,9,0,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36003 : Forces 15 137 15 [1,3,10,0,6,0,11,12,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step38814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38815⟩, True.intro⟩, step38816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38817⟩, step38818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29964 : Forces 15 137 14 [1,3,10,0,6,0,11,12,8,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36003
  decide +kernel

theorem step19813 : Forces 15 137 13 [1,3,10,0,6,0,11,12,8,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29964
  decide +kernel

theorem step19814 : Forces 15 137 13 [1,3,10,0,6,0,11,0,8,9,12,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19815 : Forces 15 137 13 [1,3,10,0,6,0,11,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10480 : Forces 15 137 12 [1,3,10,0,6,0,11,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19811⟩, True.intro⟩, step19812⟩, True.intro⟩, step19813⟩, True.intro⟩, True.intro⟩, step19814⟩, step19815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19816 : Forces 15 137 13 [1,3,10,0,6,0,0,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b4154c831478c41852082902),(2,p 0x75d2d6a16b49344731468841842082102),(2,p 0xe96b5913c63142108)] ?_
  decide +kernel

theorem step19817 : Forces 15 137 13 [1,3,10,12,6,0,0,11,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step19818 : Forces 15 137 13 [1,3,10,0,6,12,0,11,8,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x75d396a18b48b5a0a92730839478c41862083102),(370,p 0x3a5ad64473982108),(1482,p 0x64b5ac39ce)] ?_
  decide +kernel

theorem step19819 : Forces 15 137 13 [1,3,10,0,6,0,12,11,8,9,0,0,5,2] [] Required := by
  refine priced 10002 [(192,p 0x75d396a1cb48b5a05ace54931478c41862083102),(577,p 0x3ae9ab50b5a45ad04c831468a41852082902),(193,p 0x3ae98b50b5a45ad04c831468a41852082902),(576,p 0x3a5ad63463142108)] ?_
  decide +kernel

theorem step19820 : Forces 15 137 13 [1,3,10,0,6,0,0,11,8,9,12,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step19821 : Forces 15 137 13 [1,3,10,0,6,0,0,11,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10481 : Forces 15 137 12 [1,3,10,0,6,0,0,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19817⟩, True.intro⟩, step19818⟩, step19819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19820⟩, step19821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10482 : Forces 15 137 12 [1,3,10,0,6,0,0,0,8,9,11,0,5,2] [] Required := by
  refine priced 10000 [(517,p 0xe9cc58e62873125d754931478c41862083102),(173,p 0xe9cc58e62873125d54c831468c41852082902),(172,p 0xe9cc58e62863125d544831468a41852082902)] ?_
  decide +kernel

theorem step10483 : Forces 15 137 12 [1,3,10,0,6,0,0,0,8,9,0,11,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e5a872d25d54c831468a41852082902),(555,p 0x74c5a85ad25533c731468a41852082902),(2500,p 0x5ad644f3463142108)] ?_
  decide +kernel

theorem step4731 : Forces 15 137 11 [1,3,10,0,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10478⟩, True.intro⟩, step10479⟩, step10480⟩, step10481⟩, True.intro⟩, True.intro⟩, step10482⟩, step10483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4732 : Forces 15 137 11 [1,3,0,10,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 9996 [(121,p 0x1d74e5a86ad25d5549314418834618830c2),(727,p 0x1d74e5a862d25d54c8314398834518828c2),(182,p 0xeb25ad45533c731431882c418820c2),(243,p 0x318c2239ce)] ?_
  decide +kernel

theorem step4733 : Forces 15 137 11 [1,3,0,0,6,10,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step10484 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19822 : Forces 15 137 13 [1,3,11,0,6,0,10,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19823 : Forces 15 137 13 [1,3,11,12,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19824 : Forces 15 137 13 [1,3,11,0,6,12,10,0,8,9,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d396a1cb4972d0714830a41478e41862083102),(2,p 0x75d396a1cb497290712830941478c41862083102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step29965 : Forces 15 137 14 [1,3,11,0,6,0,10,12,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29966 : Forces 15 137 14 [1,3,11,13,6,0,10,12,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step29967 : Forces 15 137 14 [1,3,11,0,6,13,10,12,8,9,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step29968 : Forces 15 137 14 [1,3,11,0,6,0,10,12,8,9,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step29969 : Forces 15 137 14 [1,3,11,0,6,0,10,12,8,9,0,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19825 : Forces 15 137 13 [1,3,11,0,6,0,10,12,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29966⟩, True.intro⟩, step29967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29968⟩, step29969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19826 : Forces 15 137 13 [1,3,11,0,6,0,10,0,8,9,12,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19827 : Forces 15 137 13 [1,3,11,0,6,0,10,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10485 : Forces 15 137 12 [1,3,11,0,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19823⟩, True.intro⟩, step19824⟩, True.intro⟩, step19825⟩, True.intro⟩, True.intro⟩, step19826⟩, step19827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10486 : Forces 15 137 12 [1,3,0,11,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step10487 : Forces 15 137 12 [1,3,0,0,6,11,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step19828 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step29970 : Forces 15 137 14 [1,3,12,0,6,0,10,11,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29971 : Forces 15 137 14 [1,3,12,13,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step29972 : Forces 15 137 14 [1,3,12,0,6,13,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step29973 : Forces 15 137 14 [1,3,12,0,6,0,10,11,8,9,13,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0xe9cc58e628731254931478e41862083102),(209,p 0xe9cc58e628731254931478e41852082902),(416,p 0xe9cc58e62873124c831478c41852082902)] ?_
  decide +kernel

theorem step29974 : Forces 15 137 14 [1,3,12,0,6,0,10,11,8,9,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step19829 : Forces 15 137 13 [1,3,12,0,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29971⟩, True.intro⟩, step29972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29973⟩, step29974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19830 : Forces 15 137 13 [1,3,0,12,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x3ae9cb50c5a45ad04c8314398834518828c2),(172,p 0x1d74c5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step19831 : Forces 15 137 13 [1,3,0,0,6,12,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step19832 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,9,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step19833 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10488 : Forces 15 137 12 [1,3,0,0,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step19828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19829⟩, step19830⟩, True.intro⟩, step19831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19832⟩, step19833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10489 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,9,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step19834 : Forces 15 137 13 [1,3,0,0,6,0,10,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19835 : Forces 15 137 13 [1,3,12,0,6,0,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19836 : Forces 15 137 13 [1,3,0,12,6,0,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19837 : Forces 15 137 13 [1,3,0,0,6,12,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step19838 : Forces 15 137 13 [1,3,0,0,6,0,10,12,8,9,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19839 : Forces 15 137 13 [1,3,0,0,6,0,10,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10490 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step19834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19835⟩, step19836⟩, True.intro⟩, step19837⟩, True.intro⟩, step19838⟩, True.intro⟩, True.intro⟩, step19839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4734 : Forces 15 137 11 [1,3,0,0,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10485⟩, step10486⟩, True.intro⟩, step10487⟩, True.intro⟩, step10488⟩, True.intro⟩, True.intro⟩, step10489⟩, step10490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4735 : Forces 15 137 11 [1,3,0,0,6,0,0,10,8,9,0,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0x1d74e5a872d231682ea92629134618830c2),(196,p 0x1d74e5a872d231682ea92628f34618830c2),(392,p 0x1d74d5a85ad22d682a990628d2c518828c2),(589,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4736 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,9,10,0,5,2] [] Required := by
  refine priced 10000 [(253,p 0x1d398b1cc50e624baea94628f34618830c2),(127,p 0x1d398b1cc50e624baa992628f34518828c2),(190,p 0x1d398b1cc50e624baa990628f34518828c2),(189,p 0x1d398b1cc50c624baa990628f34518828c2),(127,p 0x1d398b1cc50c624baa990628d2c518828c2)] ?_
  decide +kernel

theorem step4737 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2271 : Forces 15 137 10 [1,3,0,0,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4731⟩, step4732⟩, True.intro⟩, step4733⟩, step4734⟩, step4735⟩, True.intro⟩, True.intro⟩, step4736⟩, step4737⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
