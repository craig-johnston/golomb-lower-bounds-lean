import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3087 : Forces 15 137 10 [1,6,0,0,8,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa990628f34518828c2),(2,p 0x75d5cb524aa688e628d24418820c2),(2,p 0x75754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step7570 : Forces 15 137 11 [1,6,9,0,8,0,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step7571 : Forces 15 137 11 [1,6,9,10,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524baa99062873103186),(2,p 0x3aeae5a925534473143188),(2,p 0x1d5d529492689e318a)] ?_
  decide +kernel

theorem step7572 : Forces 15 137 11 [1,6,9,0,8,10,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(111,p 0x1d75d39492eb94730939478c41862083102),(445,p 0x1d75d39492ea92730939478c41862083102),(333,p 0x1d7572d492a992730739468a41842082102),(444,p 0xeaea94a4934473982108)] ?_
  decide +kernel

theorem step16653 : Forces 15 137 12 [1,6,9,0,8,0,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16654 : Forces 15 137 12 [1,6,9,11,8,0,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step28308 : Forces 15 137 13 [1,6,9,0,8,11,10,0,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step28309 : Forces 15 137 13 [1,6,9,12,8,11,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step28310 : Forces 15 137 13 [1,6,9,0,8,11,10,12,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step28311 : Forces 15 137 13 [1,6,9,0,8,11,10,0,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step35059 : Forces 15 137 14 [1,6,9,0,8,11,10,0,4,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35060 : Forces 15 137 14 [1,6,9,13,8,11,10,0,4,0,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step35061 : Forces 15 137 14 [1,6,9,0,8,11,10,13,4,0,12,0,3,2] [] Required := by
  refine priced 10002 [(351,p 0x1d398b3a72922d4816a38a51878c41862083102),(877,p 0x74e62cb96a48a52058a41842082102),(176,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35062 : Forces 15 137 14 [1,6,9,0,8,11,10,0,4,13,12,0,3,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step35063 : Forces 15 137 14 [1,6,9,0,8,11,10,0,4,0,12,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step28312 : Forces 15 137 13 [1,6,9,0,8,11,10,0,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step35059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35061⟩, True.intro⟩, step35062⟩, True.intro⟩, step35063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28313 : Forces 15 137 13 [1,6,9,0,8,11,10,0,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16655 : Forces 15 137 12 [1,6,9,0,8,11,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step28308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28310⟩, True.intro⟩, step28311⟩, step28312⟩, step28313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16656 : Forces 15 137 12 [1,6,9,0,8,0,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step16657 : Forces 15 137 12 [1,6,9,0,8,0,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step28314 : Forces 15 137 13 [1,6,9,0,8,0,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28315 : Forces 15 137 13 [1,6,9,12,8,0,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step35064 : Forces 15 137 14 [1,6,9,0,8,12,10,0,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35065 : Forces 15 137 14 [1,6,9,13,8,12,10,0,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step35066 : Forces 15 137 14 [1,6,9,0,8,12,10,13,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(351,p 0x1d398b3a72922d4816a38a51878c41862083102),(877,p 0x74e62cb96a48a52058a41842082102),(176,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35067 : Forces 15 137 14 [1,6,9,0,8,12,10,0,4,13,11,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x3a7316398a1cc4972d0714830941478e41862083102),(666,p 0x731844841c2108)] ?_
  decide +kernel

theorem step35068 : Forces 15 137 14 [1,6,9,0,8,12,10,0,4,0,11,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step28316 : Forces 15 137 13 [1,6,9,0,8,12,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step35064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35066⟩, True.intro⟩, step35067⟩, True.intro⟩, step35068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28317 : Forces 15 137 13 [1,6,9,0,8,0,10,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step28318 : Forces 15 137 13 [1,6,9,0,8,0,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step28319 : Forces 15 137 13 [1,6,9,0,8,0,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16658 : Forces 15 137 12 [1,6,9,0,8,0,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28315⟩, True.intro⟩, step28316⟩, True.intro⟩, step28317⟩, True.intro⟩, step28318⟩, True.intro⟩, step28319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16659 : Forces 15 137 12 [1,6,9,0,8,0,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7573 : Forces 15 137 11 [1,6,9,0,8,0,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16654⟩, True.intro⟩, step16655⟩, True.intro⟩, step16656⟩, True.intro⟩, step16657⟩, step16658⟩, step16659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16660 : Forces 15 137 12 [1,6,9,0,8,0,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c831478c41852082902),(2,p 0x1d7572d4914a41344731468841842082102),(2,p 0xeaea94a4913c63142108)] ?_
  decide +kernel

theorem step16661 : Forces 15 137 12 [1,6,9,11,8,0,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a99062873103186),(2,p 0x1d7572d4914a4134473143188),(2,p 0x75754a52489e318a)] ?_
  decide +kernel

theorem step16662 : Forces 15 137 12 [1,6,9,0,8,11,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xebae9ca48b520b94730939478c41862083102),(641,p 0xebab96a48a520992730739468a41842082102),(512,p 0xeaea94a48739c2108)] ?_
  decide +kernel

theorem step16663 : Forces 15 137 12 [1,6,9,0,8,0,11,10,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(165,p 0xebae9ca48b5205a8e4c931478c41852082902),(579,p 0xebac96a48b520528e4c831468a41852082902),(413,p 0x75d5cb524529044731458a41842082102),(496,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step16664 : Forces 15 137 12 [1,6,9,0,8,0,0,10,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step28320 : Forces 15 137 13 [1,6,9,0,8,0,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step28321 : Forces 15 137 13 [1,6,9,12,8,0,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step35069 : Forces 15 137 14 [1,6,9,0,8,12,0,10,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step35070 : Forces 15 137 14 [1,6,9,13,8,12,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step35071 : Forces 15 137 14 [1,6,9,0,8,12,13,10,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(351,p 0x1d398b3a72922d4816a38a51878c41862083102),(877,p 0x74e62cb96a48a52058a41842082102),(176,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35072 : Forces 15 137 14 [1,6,9,0,8,12,0,10,4,13,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc58e628a92730839468c41852082902),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step35073 : Forces 15 137 14 [1,6,9,0,8,12,0,10,4,0,11,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step28322 : Forces 15 137 13 [1,6,9,0,8,12,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step35069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35070⟩, True.intro⟩, True.intro⟩, step35071⟩, True.intro⟩, True.intro⟩, step35072⟩, True.intro⟩, step35073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28323 : Forces 15 137 13 [1,6,9,0,8,0,12,10,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(149,p 0x74e62ce9ca48b5205a8e54931478c41862083102),(150,p 0x74e62ce9ca48b5205a8e4c931468a41852082902),(149,p 0x74e62cc96a48b520528e4c831468a41852082902),(895,p 0x3a73165cb52452904c731458a41842082102)] ?_
  decide +kernel

theorem step28324 : Forces 15 137 13 [1,6,9,0,8,0,0,10,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step28325 : Forces 15 137 13 [1,6,9,0,8,0,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16665 : Forces 15 137 12 [1,6,9,0,8,0,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28321⟩, True.intro⟩, step28322⟩, step28323⟩, True.intro⟩, True.intro⟩, step28324⟩, True.intro⟩, step28325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16666 : Forces 15 137 12 [1,6,9,0,8,0,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7574 : Forces 15 137 11 [1,6,9,0,8,0,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16661⟩, True.intro⟩, step16662⟩, step16663⟩, True.intro⟩, True.intro⟩, step16664⟩, step16665⟩, step16666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7575 : Forces 15 137 11 [1,6,9,0,8,0,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 10002 [(105,p 0x1d74e5a872d25d754931478c41862083102),(404,p 0x1d74e5a872d25d554931478c41862083102),(105,p 0x1d74e5a872d25d554931478c41852082902),(53,p 0x1d74e5a872d25d54c831478c41852082902),(140,p 0x1d74b5a85ad25553c731468a41852082902),(386,p 0xe96b5934463182108)] ?_
  decide +kernel

theorem step16667 : Forces 15 137 12 [1,6,9,0,8,0,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step16668 : Forces 15 137 12 [1,6,9,11,8,0,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step28326 : Forces 15 137 13 [1,6,9,0,8,11,0,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step28327 : Forces 15 137 13 [1,6,9,12,8,11,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step35074 : Forces 15 137 14 [1,6,9,0,8,11,12,0,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35075 : Forces 15 137 14 [1,6,9,13,8,11,12,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38335 : Forces 15 137 15 [1,6,9,0,8,11,12,13,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38336 : Forces 15 137 15 [1,6,9,14,8,11,12,13,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step38337 : Forces 15 137 15 [1,6,9,0,8,11,12,13,4,14,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step38338 : Forces 15 137 15 [1,6,9,0,8,11,12,13,4,0,10,14,3,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step35076 : Forces 15 137 14 [1,6,9,0,8,11,12,13,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step38335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38337⟩, True.intro⟩, step38338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35077 : Forces 15 137 14 [1,6,9,0,8,11,12,0,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step35078 : Forces 15 137 14 [1,6,9,0,8,11,12,0,4,0,10,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step28328 : Forces 15 137 13 [1,6,9,0,8,11,12,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step35074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35076⟩, True.intro⟩, step35077⟩, True.intro⟩, step35078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28329 : Forces 15 137 13 [1,6,9,0,8,11,0,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step28330 : Forces 15 137 13 [1,6,9,0,8,11,0,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step28331 : Forces 15 137 13 [1,6,9,0,8,11,0,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16669 : Forces 15 137 12 [1,6,9,0,8,11,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step28326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28327⟩, True.intro⟩, True.intro⟩, step28328⟩, step28329⟩, True.intro⟩, step28330⟩, True.intro⟩, step28331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28332 : Forces 15 137 13 [1,6,9,0,8,0,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28333 : Forces 15 137 13 [1,6,9,12,8,0,11,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step35079 : Forces 15 137 14 [1,6,9,0,8,12,11,0,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35080 : Forces 15 137 14 [1,6,9,13,8,12,11,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38339 : Forces 15 137 15 [1,6,9,0,8,12,11,13,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38340 : Forces 15 137 15 [1,6,9,14,8,12,11,13,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step38341 : Forces 15 137 15 [1,6,9,0,8,12,11,13,4,14,10,0,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step38342 : Forces 15 137 15 [1,6,9,0,8,12,11,13,4,0,10,14,3,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step35081 : Forces 15 137 14 [1,6,9,0,8,12,11,13,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step38339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38341⟩, True.intro⟩, step38342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35082 : Forces 15 137 14 [1,6,9,0,8,12,11,0,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step35083 : Forces 15 137 14 [1,6,9,0,8,12,11,0,4,0,10,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step28334 : Forces 15 137 13 [1,6,9,0,8,12,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step35079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35081⟩, True.intro⟩, step35082⟩, True.intro⟩, step35083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28335 : Forces 15 137 13 [1,6,9,0,8,0,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step28336 : Forces 15 137 13 [1,6,9,0,8,0,11,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step28337 : Forces 15 137 13 [1,6,9,0,8,0,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16670 : Forces 15 137 12 [1,6,9,0,8,0,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step28332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28333⟩, True.intro⟩, step28334⟩, True.intro⟩, step28335⟩, True.intro⟩, step28336⟩, True.intro⟩, step28337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16671 : Forces 15 137 12 [1,6,9,0,8,0,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step16672 : Forces 15 137 12 [1,6,9,0,8,0,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step16673 : Forces 15 137 12 [1,6,9,0,8,0,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7576 : Forces 15 137 11 [1,6,9,0,8,0,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step16667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16668⟩, True.intro⟩, step16669⟩, step16670⟩, step16671⟩, True.intro⟩, step16672⟩, True.intro⟩, step16673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7577 : Forces 15 137 11 [1,6,9,0,8,0,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step3088 : Forces 15 137 10 [1,6,9,0,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7571⟩, True.intro⟩, step7572⟩, step7573⟩, step7574⟩, True.intro⟩, step7575⟩, step7576⟩, step7577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3089 : Forces 15 137 10 [1,6,0,9,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(44,p 0x3aeba729265554931449883c618830c2),(44,p 0x3aeba7292655549314498834618830c2),(44,p 0x3aeba72925d5549314498834618830c2),(309,p 0x3aeba72925d54c9314398834518828c2),(264,p 0x3aeb25a925554c731439882c518828c2),(110,p 0x3aeae5a9255344731431882c518828c2),(242,p 0x3aeae5a9255344731431882c418820c2),(221,p 0xeaea94a4933c631818c6)] ?_
  decide +kernel

theorem step3090 : Forces 15 137 10 [1,6,0,0,8,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x3aeba72925d524e612728f34618830c2),(151,p 0x3aeba72925d524e612728f34518828c2),(303,p 0x3aeae5a9255324e610728d2c418820c2),(303,p 0x1d5d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step7578 : Forces 15 137 11 [1,6,0,0,8,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16674 : Forces 15 137 12 [1,6,10,0,8,0,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16675 : Forces 15 137 12 [1,6,10,11,8,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step28338 : Forces 15 137 13 [1,6,10,0,8,11,9,0,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step28339 : Forces 15 137 13 [1,6,10,12,8,11,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step28340 : Forces 15 137 13 [1,6,10,0,8,11,9,12,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step28341 : Forces 15 137 13 [1,6,10,0,8,11,9,0,4,12,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step35084 : Forces 15 137 14 [1,6,10,0,8,11,9,0,4,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35085 : Forces 15 137 14 [1,6,10,13,8,11,9,0,4,0,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step35086 : Forces 15 137 14 [1,6,10,0,8,11,9,13,4,0,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step35087 : Forces 15 137 14 [1,6,10,0,8,11,9,0,4,13,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step35088 : Forces 15 137 14 [1,6,10,0,8,11,9,0,4,0,12,13,3,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28342 : Forces 15 137 13 [1,6,10,0,8,11,9,0,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step35084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35086⟩, True.intro⟩, step35087⟩, True.intro⟩, step35088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28343 : Forces 15 137 13 [1,6,10,0,8,11,9,0,4,0,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16676 : Forces 15 137 12 [1,6,10,0,8,11,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step28338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28340⟩, True.intro⟩, step28341⟩, step28342⟩, step28343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16677 : Forces 15 137 12 [1,6,10,0,8,0,9,11,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(165,p 0xebae9ca48b5205a8e4c931478c41852082902),(579,p 0xebac96a48b520528e4c831468a41852082902),(413,p 0x75d5cb524529044731458a41842082102),(496,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step16678 : Forces 15 137 12 [1,6,10,0,8,0,9,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(364,p 0xeba72d439692e5a0e54931478e41862083102),(282,p 0xeba72d439692e520e4c931478c41852082902),(122,p 0xeba5ad42d692a520e44731468a41852082902),(101,p 0x74b5aca92838f18c5162106),(404,p 0x1d2d6b1284063182108)] ?_
  decide +kernel

theorem step28344 : Forces 15 137 13 [1,6,10,0,8,0,9,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28345 : Forces 15 137 13 [1,6,10,12,8,0,9,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step35089 : Forces 15 137 14 [1,6,10,0,8,12,9,0,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35090 : Forces 15 137 14 [1,6,10,13,8,12,9,0,4,0,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step35091 : Forces 15 137 14 [1,6,10,0,8,12,9,13,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step35092 : Forces 15 137 14 [1,6,10,0,8,12,9,0,4,13,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step35093 : Forces 15 137 14 [1,6,10,0,8,12,9,0,4,0,11,13,3,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28346 : Forces 15 137 13 [1,6,10,0,8,12,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step35089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35091⟩, True.intro⟩, step35092⟩, True.intro⟩, step35093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28347 : Forces 15 137 13 [1,6,10,0,8,0,9,12,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step28348 : Forces 15 137 13 [1,6,10,0,8,0,9,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step28349 : Forces 15 137 13 [1,6,10,0,8,0,9,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16679 : Forces 15 137 12 [1,6,10,0,8,0,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28345⟩, True.intro⟩, step28346⟩, True.intro⟩, step28347⟩, True.intro⟩, step28348⟩, True.intro⟩, step28349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16680 : Forces 15 137 12 [1,6,10,0,8,0,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7579 : Forces 15 137 11 [1,6,10,0,8,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16675⟩, True.intro⟩, step16676⟩, True.intro⟩, step16677⟩, True.intro⟩, step16678⟩, step16679⟩, step16680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7580 : Forces 15 137 11 [1,6,0,10,8,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d75d39492e520e4c9314418834518828c2),(263,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step7581 : Forces 15 137 11 [1,6,0,0,8,10,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(275,p 0x1d75d39492e5a0e290612828f3c618830c2),(275,p 0x1d75d39492e520e290612828f3c618830c2),(153,p 0xebab96a495250712830d2c418820c2),(214,p 0x75d5ca524992838b24318818c2),(276,p 0x75954a524992838b1c318818c2),(30,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7582 : Forces 15 137 11 [1,6,0,0,8,0,9,10,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1d75d394916a40b51c992628f34518828c2),(454,p 0x1d7572d4914a40a51c990628d2c518828c2),(455,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step7583 : Forces 15 137 11 [1,6,0,0,8,0,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 10002 [(220,p 0x1d74e5a872d25cb41ca92628f34618830c2),(221,p 0x1d74e5a872d25ca41ca92628f34618830c2),(220,p 0x1d74e5a872d25ca41ca92628f34518828c2),(88,p 0x1d74c5a85ad254a41c88e628d2c518828c2),(88,p 0xeae5ad454941c78c628b24318818c2),(396,p 0x3a5ad625080c630b1c318818c2)] ?_
  decide +kernel

theorem step7584 : Forces 15 137 11 [1,6,0,0,8,0,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x1d398b3a72925ca41c992628f34518828c2),(555,p 0x1d398b2e5a9254941c98e628d2c418820c2)] ?_
  decide +kernel

theorem step16681 : Forces 15 137 12 [1,6,0,0,8,0,9,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16682 : Forces 15 137 12 [1,6,11,0,8,0,9,0,4,0,0,10,3,2] [] Required := by
  refine priced 9999 [(588,p 0x75d39492e520e4c931478c41852082902),(1177,p 0x1954a524990838f18c5162106)] ?_
  decide +kernel

theorem step16683 : Forces 15 137 12 [1,6,0,11,8,0,9,0,4,0,0,10,3,2] [] Required := by
  refine priced 5002 [(213,p 0x75d39492e520e4c9314398834518828c2),(106,p 0x7592d492a520e4c831439882c518828c2),(213,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step16684 : Forces 15 137 12 [1,6,0,0,8,11,9,0,4,0,0,10,3,2] [] Required := by
  refine priced 10003 [(60,p 0x75d39492e520e29061282933c618830c2),(164,p 0x75d39492e520e250612828f3c618830c2),(269,p 0x75d39492e520e250612828f34518828c2),(165,p 0x75d39492a520e250612828f34518828c2),(418,p 0x1b54a524992838b24318818c2),(359,p 0x1754a524990838b1c318818c2)] ?_
  decide +kernel

theorem step16685 : Forces 15 137 12 [1,6,0,0,8,0,9,11,4,0,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step16686 : Forces 15 137 12 [1,6,0,0,8,0,9,0,4,11,0,10,3,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step16687 : Forces 15 137 12 [1,6,0,0,8,0,9,0,4,0,11,10,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41ca92628f34618830c2),(23809,p 0x3a72925ca41ca92628f34518828c2),(11905,p 0x3a72925ca41c992628f34518828c2),(47619,p 0x2e5a9254941c88e628d2c418820c2),(11905,p 0x2e5a9254941c88e628b2c418820c2),(11905,p 0x2a52924c941c78c628b24318818c2),(11904,p 0x2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7585 : Forces 15 137 11 [1,6,0,0,8,0,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16682⟩, step16683⟩, True.intro⟩, step16684⟩, True.intro⟩, step16685⟩, True.intro⟩, step16686⟩, step16687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3091 : Forces 15 137 10 [1,6,0,0,8,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7579⟩, step7580⟩, True.intro⟩, step7581⟩, True.intro⟩, step7582⟩, True.intro⟩, step7583⟩, step7584⟩, step7585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7586 : Forces 15 137 11 [1,6,0,0,8,0,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step16688 : Forces 15 137 12 [1,6,10,0,8,0,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c831478c41852082902),(2,p 0x1d7572d4914a41344731468841842082102),(2,p 0xeaea94a4913c63142108)] ?_
  decide +kernel

theorem step16689 : Forces 15 137 12 [1,6,10,11,8,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a99062873103186),(2,p 0x1d7572d4914a4134473143188),(2,p 0x75754a52489e318a)] ?_
  decide +kernel

theorem step16690 : Forces 15 137 12 [1,6,10,0,8,11,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xebae9ca48b520b94730939478c41862083102),(641,p 0xebab96a48a520992730739468a41842082102),(512,p 0xeaea94a48739c2108)] ?_
  decide +kernel

theorem step16691 : Forces 15 137 12 [1,6,10,0,8,0,11,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(165,p 0xebae9ca48b5205a8e4c931478c41852082902),(579,p 0xebac96a48b520528e4c831468a41852082902),(413,p 0x75d5cb524529044731458a41842082102),(496,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step16692 : Forces 15 137 12 [1,6,10,0,8,0,0,9,4,11,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xeba72d4396918b41754931478c41862083102),(953,p 0xeae5ad44cd18c5162106),(476,p 0xd96b58f3463142108),(476,p 0x5ad63c63182108)] ?_
  decide +kernel

theorem step28350 : Forces 15 137 13 [1,6,10,0,8,0,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step28351 : Forces 15 137 13 [1,6,10,12,8,0,0,9,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step38343 : Forces 15 137 15 [1,6,10,0,8,12,0,9,4,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step38344 : Forces 15 137 15 [1,6,10,14,8,12,0,9,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step40278 : Forces 15 137 16 [1,6,10,0,8,12,14,9,4,0,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40279 : Forces 15 137 16 [1,6,10,15,8,12,14,9,4,0,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step40280 : Forces 15 137 16 [1,6,10,0,8,12,14,9,4,15,11,0,3,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step40281 : Forces 15 137 16 [1,6,10,0,8,12,14,9,4,0,11,15,3,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step38345 : Forces 15 137 15 [1,6,10,0,8,12,14,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step40278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40280⟩, True.intro⟩, step40281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38346 : Forces 15 137 15 [1,6,10,0,8,12,0,9,4,14,11,0,3,2] [] Required := by
  refine priced 10000 [(286,p 0x3a7316398a1cc48e620b94730939478c41862083102),(571,p 0x1d398b1cc50c624a92730839478c41852082902)] ?_
  decide +kernel

theorem step38347 : Forces 15 137 15 [1,6,10,0,8,12,0,9,4,0,11,14,3,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step35094 : Forces 15 137 14 [1,6,10,0,8,12,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step38343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38344⟩, True.intro⟩, True.intro⟩, step38345⟩, True.intro⟩, True.intro⟩, step38346⟩, True.intro⟩, step38347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28352 : Forces 15 137 13 [1,6,10,0,8,12,0,9,4,0,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step35094
  decide +kernel

theorem step28353 : Forces 15 137 13 [1,6,10,0,8,0,12,9,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(149,p 0x74e62ce9ca48b5205a8e54931478c41862083102),(150,p 0x74e62ce9ca48b5205a8e4c931468a41852082902),(149,p 0x74e62cc96a48b520528e4c831468a41852082902),(895,p 0x3a73165cb52452904c731458a41842082102)] ?_
  decide +kernel

theorem step28354 : Forces 15 137 13 [1,6,10,0,8,0,0,9,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step28355 : Forces 15 137 13 [1,6,10,0,8,0,0,9,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16693 : Forces 15 137 12 [1,6,10,0,8,0,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28351⟩, True.intro⟩, step28352⟩, step28353⟩, True.intro⟩, True.intro⟩, step28354⟩, True.intro⟩, step28355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16694 : Forces 15 137 12 [1,6,10,0,8,0,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7587 : Forces 15 137 11 [1,6,10,0,8,0,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16689⟩, True.intro⟩, step16690⟩, step16691⟩, True.intro⟩, True.intro⟩, step16692⟩, step16693⟩, step16694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7588 : Forces 15 137 11 [1,6,0,10,8,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x1d75d39491ca417549314498834618830c2),(345,p 0x1d7572d4914a4154c731431882c518828c2),(172,p 0x1d7572d4914a41344731431882c518828c2),(172,p 0x1d7572d4914a41344731431882c418820c2)] ?_
  decide +kernel

theorem step7589 : Forces 15 137 11 [1,6,0,0,8,10,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(307,p 0x1d75d394916a41528e612728f34618830c2),(229,p 0x1d75d394916a41524e612728f34518828c2),(460,p 0x1d7572d4914a41324e60e728d2c418820c2),(153,p 0x75754a52488e73091c318818c2),(115,p 0x757294a0e73891c318818c2)] ?_
  decide +kernel

theorem step7590 : Forces 15 137 11 [1,6,0,0,8,0,10,9,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1d75d394916a40b51c992628f34518828c2),(454,p 0x1d7572d4914a40a51c990628d2c518828c2),(455,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step7591 : Forces 15 137 11 [1,6,0,0,8,0,0,9,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(339,p 0x1d74e5a872d239682ea94629334618830c2),(339,p 0x1d74e5a862d22d682a990628f34518828c2),(169,p 0x1d2d6b2668c628b24318818c2),(170,p 0x1d2d6b2268c628b1c318818c2),(169,p 0x74b5ac88c630b1c318818c2)] ?_
  decide +kernel

theorem step7592 : Forces 15 137 11 [1,6,0,0,8,0,0,9,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x1d398b3a72922d482a992628f34518828c2),(555,p 0x1d398b2e5a9229482698e628d2c418820c2)] ?_
  decide +kernel

theorem step7593 : Forces 15 137 11 [1,6,0,0,8,0,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 7 9 11 13 13 ?_
  decide +kernel

theorem step3092 : Forces 15 137 10 [1,6,0,0,8,0,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7587⟩, step7588⟩, True.intro⟩, step7589⟩, step7590⟩, True.intro⟩, True.intro⟩, step7591⟩, step7592⟩, step7593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3093 : Forces 15 137 10 [1,6,0,0,8,0,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(111,p 0x3ae9cb50e5a4baea94628f3c618830c2),(111,p 0x3ae9cb50e5a4baaa92628f34618830c2),(222,p 0x3ae9cb50e5a4baa992628f34518828c2),(334,p 0x3ae9cb50c5a4baa990628f34518828c2),(444,p 0x74b5ac9a268c628b1c318818c2),(334,p 0x739c18c6)] ?_
  decide +kernel

theorem step3094 : Forces 15 137 10 [1,6,0,0,8,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x3a731674e524baa992628f34518828c2),(555,p 0x3a73165cb524aa698e628d2c418820c2)] ?_
  decide +kernel

theorem step7594 : Forces 15 137 11 [1,6,0,0,8,0,0,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step7595 : Forces 15 137 11 [1,6,10,0,8,0,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 10005 [(556,p 0xeba72925534c831478c41852082902),(555,p 0x2ea94a4933cf18c5162106),(2222,p 0xb94a5133c63182108),(556,p 0x17294a1e318c)] ?_
  decide +kernel

theorem step7596 : Forces 15 137 11 [1,6,0,10,8,0,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 73 [(1,p 0xeba72925d5549314418834618830c2),(1,p 0xeba72925d54c9314398834618830c2),(1,p 0xeba72925d54c9314398834518828c2),(5,p 0xeae5a9255344731431882c418820c2),(4,p 0x2ea94a4933c631818c6)] ?_
  decide +kernel

theorem step7597 : Forces 15 137 11 [1,6,0,0,8,10,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(667,p 0xeba72925d524e612728f34618830c2),(666,p 0x65529492698e730b1c318818c2)] ?_
  decide +kernel

theorem step16695 : Forces 15 137 12 [1,6,0,0,8,0,10,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16696 : Forces 15 137 12 [1,6,11,0,8,0,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 9999 [(588,p 0x75d39492e520e4c931478c41852082902),(1177,p 0x1954a524990838f18c5162106)] ?_
  decide +kernel

theorem step16697 : Forces 15 137 12 [1,6,0,11,8,0,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(571,p 0x75d39492e520e4c9314398834518828c2),(286,p 0x75729492a4a0e44731431882c418820c2),(143,p 0x75729492a4a0e3c731431882c418820c2),(429,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step16698 : Forces 15 137 12 [1,6,0,0,8,11,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(60,p 0x75d39492e520e29061282933c618830c2),(164,p 0x75d39492e520e250612828f3c618830c2),(269,p 0x75d39492e520e250612828f34518828c2),(165,p 0x75d39492a520e250612828f34518828c2),(418,p 0x1b54a524992838b24318818c2),(359,p 0x1754a524990838b1c318818c2)] ?_
  decide +kernel

theorem step16699 : Forces 15 137 12 [1,6,0,0,8,0,10,11,4,0,0,9,3,2] [] Required := by
  refine priced 9999 [(476,p 0x75d394916a40a51c990628f2c518828c2),(1905,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step16700 : Forces 15 137 12 [1,6,0,0,8,0,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 10003 [(370,p 0x74e5a872d25ca41ca92628f34518828c2),(371,p 0x74e5a872d25ca41c990628d2c518828c2),(370,p 0x5ad64c841c68c628b1c318818c2),(370,p 0x4a1018c61218c6),(1482,p 0x18c61218c6)] ?_
  decide +kernel

theorem step16701 : Forces 15 137 12 [1,6,0,0,8,0,10,0,4,0,11,9,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41ca92628f34618830c2),(23809,p 0x3a72925ca41ca92628f34518828c2),(11905,p 0x3a72925ca41c992628f34518828c2),(47619,p 0x2e5a9254941c88e628d2c418820c2),(11905,p 0x2e5a9254941c88e628b2c418820c2),(11905,p 0x2a52924c941c78c628b24318818c2),(11904,p 0x2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7598 : Forces 15 137 11 [1,6,0,0,8,0,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step16695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16696⟩, step16697⟩, True.intro⟩, step16698⟩, True.intro⟩, step16699⟩, True.intro⟩, step16700⟩, step16701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7599 : Forces 15 137 11 [1,6,0,0,8,0,0,10,4,0,0,9,3,2] [] Required := by
  refine collision 7 9 11 14 14 ?_
  decide +kernel

theorem step7600 : Forces 15 137 11 [1,6,0,0,8,0,0,0,4,10,0,9,3,2] [] Required := by
  refine collision 8 10 11 14 14 ?_
  decide +kernel

theorem step7601 : Forces 15 137 11 [1,6,0,0,8,0,0,0,4,0,10,9,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x74e524baaa92628f34618830c2),(23809,p 0x74e524baaa92628f34518828c2),(11905,p 0x74e524baa992628f34518828c2),(47619,p 0x5cb524aa688e628d2c418820c2),(11905,p 0x5cb524aa688e628b2c418820c2),(11905,p 0x54a5249a678c628b24318818c2),(11904,p 0x54a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step3095 : Forces 15 137 10 [1,6,0,0,8,0,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7595⟩, step7596⟩, True.intro⟩, step7597⟩, step7598⟩, step7599⟩, True.intro⟩, step7600⟩, step7601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1671 : Forces 15 137 9 [1,6,0,0,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step3087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3088⟩, step3089⟩, True.intro⟩, step3090⟩, step3091⟩, step3092⟩, True.intro⟩, step3093⟩, step3094⟩, step3095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1672 : Forces 15 137 9 [1,6,0,0,0,8,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9997 [(444,p 0x75d74e524baa51cc4cf34618830c2),(223,p 0x75d5cb524aa649cc3cd24418820c2),(444,p 0x75d5cb524aa641cc3cd24418820c2),(222,p 0x75754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step3096 : Forces 15 137 10 [1,6,0,0,0,0,8,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
