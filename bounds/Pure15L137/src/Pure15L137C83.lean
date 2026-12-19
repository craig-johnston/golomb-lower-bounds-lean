import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4690 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a990628f34518828c2),(2,p 0x3a73165d729282688e628d24418820c2),(2,p 0x731855525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4691 : Forces 15 137 11 [1,3,10,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3ab9694134c831468a41852082902),(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step4692 : Forces 15 137 11 [1,3,0,10,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 3334 [(285,p 0x1d398b3ac9694154c8314398834518828c2),(11,p 0x1d398b2ea92941344831439882c518828c2),(44,p 0x1d398b2ea92941344831439882c418820c2),(11,p 0x1d398b2ea9294133c631431882c418820c2)] ?_
  decide +kernel

theorem step10351 : Forces 15 137 12 [1,3,0,0,6,10,0,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10352 : Forces 15 137 12 [1,3,11,0,6,10,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(612,p 0xe9cc59d64b4a0a92730939478c41862083102),(204,p 0xe9cc59b5ca4a0992730839468a41852082902),(204,p 0x1d318b2e992940739c2108),(1429,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step10353 : Forces 15 137 12 [1,3,0,11,6,10,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10354 : Forces 15 137 12 [1,3,0,0,6,10,11,8,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step19612 : Forces 15 137 13 [1,3,0,0,6,10,0,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19613 : Forces 15 137 13 [1,3,12,0,6,10,0,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step19614 : Forces 15 137 13 [1,3,0,12,6,10,0,8,11,0,9,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step19615 : Forces 15 137 13 [1,3,0,0,6,10,12,8,11,0,9,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1d398b3a5a922d4814a38f34518828c2),(1,p 0x1d398b3a5a922d4814a38d2c518828c2),(1,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19616 : Forces 15 137 13 [1,3,0,0,6,10,0,8,11,12,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19617 : Forces 15 137 13 [1,3,0,0,6,10,0,8,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10355 : Forces 15 137 12 [1,3,0,0,6,10,0,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19613⟩, step19614⟩, True.intro⟩, True.intro⟩, step19615⟩, True.intro⟩, True.intro⟩, step19616⟩, True.intro⟩, step19617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10356 : Forces 15 137 12 [1,3,0,0,6,10,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0xe9cc58e628b96941524e612728d2c518828c2),(370,p 0xe9cc58e628b96941320e610728d2c518828c2)] ?_
  decide +kernel

theorem step10357 : Forces 15 137 12 [1,3,0,0,6,10,0,8,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4693 : Forces 15 137 11 [1,3,0,0,6,10,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10352⟩, step10353⟩, True.intro⟩, True.intro⟩, step10354⟩, True.intro⟩, step10355⟩, step10356⟩, True.intro⟩, step10357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10358 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c990628f34518828c2),(2,p 0x1d398b2eb94940949c88e628d24418820c2),(2,p 0x1cc6155494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19618 : Forces 15 137 13 [1,3,11,0,6,0,10,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e4c831478c41852082902),(2,p 0xe9cc5975ca4a04a4e44731468841842082102),(2,p 0xe630aaa4a503c63142108)] ?_
  decide +kernel

theorem step19619 : Forces 15 137 13 [1,3,11,12,6,0,10,8,0,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19620 : Forces 15 137 13 [1,3,11,0,6,12,10,8,0,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19621 : Forces 15 137 13 [1,3,11,0,6,0,10,8,12,0,9,0,5,2] [] Required := by
  refine priced 73 [(6,p 0x74e62ce96a48b520528e4c931468a41852082902),(2,p 0x3a731664b52452904c831468a41852082902),(1,p 0x74c62c52943c63142108)] ?_
  decide +kernel

theorem step19622 : Forces 15 137 13 [1,3,11,0,6,0,10,8,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step19623 : Forces 15 137 13 [1,3,11,0,6,0,10,8,0,0,9,12,5,2] [] Required := by
  refine priced 50 [(1,p 0x1d64b4a0524e4c831468a41852082902),(3,p 0x195ca4a04a4e44831468a41852082902),(1,p 0x175494a04a4e3c63142908),(6,p 0xbaa4a503c63142908)] ?_
  decide +kernel

theorem step10359 : Forces 15 137 12 [1,3,11,0,6,0,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19619⟩, True.intro⟩, step19620⟩, True.intro⟩, True.intro⟩, step19621⟩, step19622⟩, True.intro⟩, step19623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10360 : Forces 15 137 12 [1,3,0,11,6,0,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d64b4a0524e4c8314398834518828c2),(257,p 0xe9cc5995ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10361 : Forces 15 137 12 [1,3,0,0,6,11,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step10362 : Forces 15 137 12 [1,3,0,0,6,0,10,8,11,0,9,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(645,p 0xe9cc59b2d4916a40a51c990628d2c518828c2),(322,p 0x3a73165ca52488e628b24318818c2)] ?_
  decide +kernel

theorem step10363 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,11,9,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cc58e628b96940a49c990628f2c518828c2),(477,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10364 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,0,9,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4694 : Forces 15 137 11 [1,3,0,0,6,0,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10359⟩, step10360⟩, True.intro⟩, step10361⟩, True.intro⟩, True.intro⟩, step10362⟩, step10363⟩, True.intro⟩, step10364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10365 : Forces 15 137 12 [1,3,0,0,6,0,0,8,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step19624 : Forces 15 137 13 [1,3,11,0,6,0,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step19625 : Forces 15 137 13 [1,3,11,12,6,0,0,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19626 : Forces 15 137 13 [1,3,11,0,6,12,0,8,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step29850 : Forces 15 137 14 [1,3,11,0,6,0,12,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29851 : Forces 15 137 14 [1,3,11,13,6,0,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step29852 : Forces 15 137 14 [1,3,11,0,6,13,12,8,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0xe9cc59d2d4916a40a51c68a41852082902),(370,p 0x74e62cc96a48b52068a41852082902),(741,p 0x6318)] ?_
  decide +kernel

theorem step29853 : Forces 15 137 14 [1,3,11,0,6,0,12,8,10,13,9,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73144c831478a41852082902),(702,p 0x74e62c73144c831468a41852082902),(175,p 0x73183c63142108),(702,p 0x318c)] ?_
  decide +kernel

theorem step29854 : Forces 15 137 14 [1,3,11,0,6,0,12,8,10,0,9,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19627 : Forces 15 137 13 [1,3,11,0,6,0,12,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29851⟩, True.intro⟩, step29852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29853⟩, True.intro⟩, step29854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19628 : Forces 15 137 13 [1,3,11,0,6,0,0,8,10,12,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e62c7314398918c41754931478c41862083102),(1,p 0x3a7316398a18c4954c931478c41852082902),(1,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step19629 : Forces 15 137 13 [1,3,11,0,6,0,0,8,10,0,9,12,5,2] [] Required := by
  refine priced 9999 [(588,p 0x192d4914a41344831468a41852082902),(1765,p 0xb94a4913463142908),(1176,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step10366 : Forces 15 137 12 [1,3,11,0,6,0,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19625⟩, True.intro⟩, step19626⟩, step19627⟩, True.intro⟩, True.intro⟩, step19628⟩, True.intro⟩, step19629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10367 : Forces 15 137 12 [1,3,0,11,6,0,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d314916a4154c8314398834518828c2),(257,p 0xe9cc5992d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step19630 : Forces 15 137 13 [1,3,0,0,6,11,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step29855 : Forces 15 137 14 [1,3,12,0,6,11,0,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step29856 : Forces 15 137 14 [1,3,12,13,6,11,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step35973 : Forces 15 137 15 [1,3,12,0,6,11,13,8,10,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35974 : Forces 15 137 15 [1,3,12,14,6,11,13,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step35975 : Forces 15 137 15 [1,3,12,0,6,11,13,8,10,14,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step35976 : Forces 15 137 15 [1,3,12,0,6,11,13,8,10,0,9,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step29857 : Forces 15 137 14 [1,3,12,0,6,11,13,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step35973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35975⟩, True.intro⟩, step35976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29858 : Forces 15 137 14 [1,3,12,0,6,11,0,8,10,13,9,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x3a7316398a1cc48c620b94730939488c41862083102),(1,p 0x1d398b1cc50c624a92730839468a41852082902)] ?_
  decide +kernel

theorem step29859 : Forces 15 137 14 [1,3,12,0,6,11,0,8,10,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19631 : Forces 15 137 13 [1,3,12,0,6,11,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29856⟩, True.intro⟩, True.intro⟩, step29857⟩, True.intro⟩, True.intro⟩, step29858⟩, True.intro⟩, step29859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19632 : Forces 15 137 13 [1,3,0,12,6,11,0,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step29860 : Forces 15 137 14 [1,3,0,0,6,11,12,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step29861 : Forces 15 137 14 [1,3,13,0,6,11,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step29862 : Forces 15 137 14 [1,3,0,13,6,11,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step29863 : Forces 15 137 14 [1,3,0,0,6,11,12,8,10,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step29864 : Forces 15 137 14 [1,3,0,0,6,11,12,8,10,0,9,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19633 : Forces 15 137 13 [1,3,0,0,6,11,12,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29861⟩, step29862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29863⟩, True.intro⟩, step29864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19634 : Forces 15 137 13 [1,3,0,0,6,11,0,8,10,12,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19635 : Forces 15 137 13 [1,3,0,0,6,11,0,8,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step10368 : Forces 15 137 12 [1,3,0,0,6,11,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19631⟩, step19632⟩, True.intro⟩, True.intro⟩, step19633⟩, True.intro⟩, True.intro⟩, step19634⟩, True.intro⟩, step19635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19636 : Forces 15 137 13 [1,3,0,0,6,0,11,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19637 : Forces 15 137 13 [1,3,12,0,6,0,11,8,10,0,9,0,5,2] [] Required := by
  refine priced 10001 [(818,p 0x74e62ce96a48b520528e4c931468a41852082902),(273,p 0x3a731664b52452904c831468a41852082902),(91,p 0x74c62c52943c63142108),(91,p 0x74c62c52943463142108)] ?_
  decide +kernel

theorem step19638 : Forces 15 137 13 [1,3,0,12,6,0,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19639 : Forces 15 137 13 [1,3,0,0,6,12,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step19640 : Forces 15 137 13 [1,3,0,0,6,0,11,8,10,12,9,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x1d398b1cc50e624992628f34618830c2),(454,p 0x1d398b1cc50c624992628f34518828c2),(182,p 0x1d398b1cc50c624990628d2c518828c2),(182,p 0xe9cc58c628890628d2c518828c2),(182,p 0x74c62c78e628b1c318818c2),(182,p 0xe63068c62891c318818c2)] ?_
  decide +kernel

theorem step19641 : Forces 15 137 13 [1,3,0,0,6,0,11,8,10,0,9,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10369 : Forces 15 137 12 [1,3,0,0,6,0,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19637⟩, step19638⟩, True.intro⟩, step19639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19640⟩, True.intro⟩, step19641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10370 : Forces 15 137 12 [1,3,0,0,6,0,0,8,10,11,9,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0xe9cc58e628731239882ea94628f34618830c2),(571,p 0x74e62c731431892a990628f34518828c2)] ?_
  decide +kernel

theorem step10371 : Forces 15 137 12 [1,3,0,0,6,0,0,8,10,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4695 : Forces 15 137 11 [1,3,0,0,6,0,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10366⟩, step10367⟩, True.intro⟩, step10368⟩, step10369⟩, True.intro⟩, True.intro⟩, step10370⟩, True.intro⟩, step10371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4696 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a990628d2c518828c2)] ?_
  decide +kernel

theorem step4697 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,0,9,10,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2263 : Forces 15 137 10 [1,3,0,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step4690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4691⟩, step4692⟩, True.intro⟩, step4693⟩, step4694⟩, True.intro⟩, step4695⟩, step4696⟩, True.intro⟩, step4697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4698 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4699 : Forces 15 137 11 [1,3,10,0,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step4700 : Forces 15 137 11 [1,3,0,10,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 11 14 16 ?_
  decide +kernel

theorem step4701 : Forces 15 137 11 [1,3,0,0,6,10,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step10372 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96940a49c990628f34518828c2),(2,p 0xeaeb94940949c88e628d24418820c2),(2,p 0x5d55494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10373 : Forces 15 137 12 [1,3,11,0,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10374 : Forces 15 137 12 [1,3,0,11,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(526,p 0x75d64b4a0524e4c8314398834518828c2),(527,p 0x75b5ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10375 : Forces 15 137 12 [1,3,0,0,6,11,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(213,p 0x75d64b4a0524e292612929134618830c2),(425,p 0x75d5ca4a0524e252612928f34518828c2),(213,p 0x1d655292812938d1c318818c2),(851,p 0xcaea92940b1c318818c2)] ?_
  decide +kernel

theorem step19642 : Forces 15 137 13 [1,3,0,0,6,0,10,8,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19643 : Forces 15 137 13 [1,3,12,0,6,0,10,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19644 : Forces 15 137 13 [1,3,0,12,6,0,10,8,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19645 : Forces 15 137 13 [1,3,0,0,6,12,10,8,11,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19646 : Forces 15 137 13 [1,3,0,0,6,0,10,8,11,12,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19647 : Forces 15 137 13 [1,3,0,0,6,0,10,8,11,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d314916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step10376 : Forces 15 137 12 [1,3,0,0,6,0,10,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19643⟩, step19644⟩, True.intro⟩, step19645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19646⟩, step19647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19648 : Forces 15 137 13 [1,3,0,0,6,0,10,8,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19649 : Forces 15 137 13 [1,3,12,0,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19650 : Forces 15 137 13 [1,3,0,12,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19651 : Forces 15 137 13 [1,3,0,0,6,12,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19652 : Forces 15 137 13 [1,3,0,0,6,0,10,8,12,11,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19653 : Forces 15 137 13 [1,3,0,0,6,0,10,8,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10377 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step19648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19649⟩, step19650⟩, True.intro⟩, step19651⟩, True.intro⟩, True.intro⟩, step19652⟩, True.intro⟩, step19653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10378 : Forces 15 137 12 [1,3,0,0,6,0,10,8,0,0,11,9,5,2] [] Required := by
  refine priced 10004 [(235,p 0x3ad96940a49c992628f34518828c2),(236,p 0x3ac96940a49c990628f34518828c2),(235,p 0x3ac96940a49c990628f2c518828c2),(118,p 0x3ac96940a49c890628d2c518828c2),(705,p 0x154c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step4702 : Forces 15 137 11 [1,3,0,0,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step10372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10373⟩, step10374⟩, True.intro⟩, step10375⟩, True.intro⟩, True.intro⟩, step10376⟩, step10377⟩, step10378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10379 : Forces 15 137 12 [1,3,0,0,6,0,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step10380 : Forces 15 137 12 [1,3,11,0,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step19654 : Forces 15 137 13 [1,3,0,11,6,0,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step19655 : Forces 15 137 13 [1,3,12,11,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19656 : Forces 15 137 13 [1,3,0,11,6,12,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step19657 : Forces 15 137 13 [1,3,0,11,6,0,12,8,10,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19658 : Forces 15 137 13 [1,3,0,11,6,0,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 10002 [(127,p 0x3a72d4396918b415549314418834618830c2),(506,p 0x3a72d4316916b4154c8314398834518828c2),(253,p 0x1d396a16b4954c831439882c518828c2),(380,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step19659 : Forces 15 137 13 [1,3,0,11,6,0,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1d314916a4154c8314398834518828c2),(172,p 0x1b2d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step10381 : Forces 15 137 12 [1,3,0,11,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19655⟩, True.intro⟩, True.intro⟩, step19656⟩, step19657⟩, True.intro⟩, True.intro⟩, step19658⟩, step19659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10382 : Forces 15 137 12 [1,3,0,0,6,11,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41524e612729134618830c2),(1111,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step19660 : Forces 15 137 13 [1,3,0,0,6,0,11,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19661 : Forces 15 137 13 [1,3,12,0,6,0,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19662 : Forces 15 137 13 [1,3,0,12,6,0,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19663 : Forces 15 137 13 [1,3,0,0,6,12,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step19664 : Forces 15 137 13 [1,3,0,0,6,0,11,8,10,12,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19665 : Forces 15 137 13 [1,3,0,0,6,0,11,8,10,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d314916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step10383 : Forces 15 137 12 [1,3,0,0,6,0,11,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19661⟩, step19662⟩, True.intro⟩, step19663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19664⟩, step19665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10384 : Forces 15 137 12 [1,3,0,0,6,0,0,8,10,11,0,9,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10385 : Forces 15 137 12 [1,3,0,0,6,0,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 9998 [(156,p 0x3a62922d482a992628f34518828c2),(469,p 0x3a62922d482a990628f34518828c2),(156,p 0x3a62922d482a990628f2c518828c2),(313,p 0x1729492278c628b1c318818c2),(156,p 0x294a2278c628b1c318818c2),(312,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4703 : Forces 15 137 11 [1,3,0,0,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step10379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10380⟩, step10381⟩, True.intro⟩, step10382⟩, step10383⟩, True.intro⟩, True.intro⟩, step10384⟩, step10385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10386 : Forces 15 137 12 [1,3,0,0,6,0,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10387 : Forces 15 137 12 [1,3,11,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10388 : Forces 15 137 12 [1,3,0,11,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c9694154c8314398834518828c2),(1,p 0x74e5a8b9494154c8314398834518828c2)] ?_
  decide +kernel

theorem step19666 : Forces 15 137 13 [1,3,0,0,6,11,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step19667 : Forces 15 137 13 [1,3,12,0,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19668 : Forces 15 137 13 [1,3,0,12,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step29865 : Forces 15 137 14 [1,3,0,0,6,11,12,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step29866 : Forces 15 137 14 [1,3,13,0,6,11,12,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29867 : Forces 15 137 14 [1,3,0,13,6,11,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e5a8c96940a49c4a4c2c518828c2),(2,p 0x74e5a8b94940a49c4a4c2c518828c2),(2,p 0x316b2a4a501c318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step29868 : Forces 15 137 14 [1,3,0,0,6,11,12,8,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step29869 : Forces 15 137 14 [1,3,0,0,6,11,12,8,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step19669 : Forces 15 137 13 [1,3,0,0,6,11,12,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29866⟩, step29867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29868⟩, True.intro⟩, step29869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19670 : Forces 15 137 13 [1,3,0,0,6,11,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(666,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step19671 : Forces 15 137 13 [1,3,0,0,6,11,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10389 : Forces 15 137 12 [1,3,0,0,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step19666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19667⟩, step19668⟩, True.intro⟩, True.intro⟩, step19669⟩, True.intro⟩, step19670⟩, True.intro⟩, step19671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19672 : Forces 15 137 13 [1,3,0,0,6,0,11,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19673 : Forces 15 137 13 [1,3,12,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19674 : Forces 15 137 13 [1,3,0,12,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29870 : Forces 15 137 14 [1,3,0,0,6,12,11,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step29871 : Forces 15 137 14 [1,3,13,0,6,12,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29872 : Forces 15 137 14 [1,3,0,13,6,12,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step29873 : Forces 15 137 14 [1,3,0,0,6,12,11,8,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step29874 : Forces 15 137 14 [1,3,0,0,6,12,11,8,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step19675 : Forces 15 137 13 [1,3,0,0,6,12,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29871⟩, step29872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29873⟩, True.intro⟩, step29874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19676 : Forces 15 137 13 [1,3,0,0,6,0,11,8,12,10,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19677 : Forces 15 137 13 [1,3,0,0,6,0,11,8,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10390 : Forces 15 137 12 [1,3,0,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step19672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19673⟩, step19674⟩, True.intro⟩, step19675⟩, True.intro⟩, True.intro⟩, step19676⟩, True.intro⟩, step19677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10391 : Forces 15 137 12 [1,3,0,0,6,0,0,8,11,10,0,9,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10392 : Forces 15 137 12 [1,3,0,0,6,0,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4704 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step10386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10387⟩, step10388⟩, True.intro⟩, step10389⟩, step10390⟩, True.intro⟩, step10391⟩, True.intro⟩, step10392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4705 : Forces 15 137 11 [1,3,0,0,6,0,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2264 : Forces 15 137 10 [1,3,0,0,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step4698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4699⟩, step4700⟩, True.intro⟩, step4701⟩, step4702⟩, True.intro⟩, step4703⟩, step4704⟩, step4705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2265 : Forces 15 137 10 [1,3,0,0,6,0,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa990628f34518828c2),(2,p 0x75d5cb524aa688e628d24418820c2),(2,p 0x75754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step2266 : Forces 15 137 10 [1,3,9,0,6,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x3aeba62925d54c931478c41862083102),(2,p 0x3aeb25a9255544731468a41852082902),(1,p 0x3aeb25a9255344731468a41852082902),(8,p 0x195ca52889e318c),(1,p 0x18c60a52889e318c)] ?_
  decide +kernel

theorem step2267 : Forces 15 137 10 [1,3,0,9,6,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(63,p 0x3aeba62925d54c9314418834618830c2),(696,p 0x3aeba62925d54c8314398834518828c2),(127,p 0x3aeb25a925554c831439882c518828c2),(127,p 0x3aeae5a9255344731439882c518828c2),(126,p 0x1ac60a52889e318c),(253,p 0xc6304210)] ?_
  decide +kernel

end Pure15L137
