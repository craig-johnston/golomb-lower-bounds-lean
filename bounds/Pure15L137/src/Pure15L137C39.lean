import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3997 : Forces 15 137 11 [1,3,0,0,7,0,0,0,5,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa990628f34518828c2),(2,p 0x3a73165cb524aa688e628d24418820c2),(2,p 0x731854a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step3998 : Forces 15 137 11 [1,3,10,0,7,0,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x1d398b3a72925d74c931478c41862083102),(527,p 0x1d398b2e5a9255344731458a41842082102),(526,p 0xc63089e318c)] ?_
  decide +kernel

theorem step3999 : Forces 15 137 11 [1,3,0,10,7,0,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d54c8314398834518828c2),(1,p 0x1d398b2e5a92553447314318824418820c2)] ?_
  decide +kernel

theorem step8929 : Forces 15 137 12 [1,3,0,0,7,10,0,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step8930 : Forces 15 137 12 [1,3,11,0,7,10,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc59d39492ea92730939478c41862083102),(1,p 0x318c2239ce)] ?_
  decide +kernel

theorem step8931 : Forces 15 137 12 [1,3,0,11,7,10,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea92730839439c834518828c2),(1,p 0x74e62cb96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step8932 : Forces 15 137 12 [1,3,0,0,7,10,11,0,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(104,p 0xe9cc59d39492e5a0e290612828f34618830c2),(521,p 0xe9cc59d39492e520e250612828f34618830c2),(208,p 0xe9cc5972d492a4a0e250610828d2c418820c2),(209,p 0x3a73165ca524992838b1c318818c2),(416,p 0x842018c6)] ?_
  decide +kernel

theorem step8933 : Forces 15 137 12 [1,3,0,0,7,10,0,11,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(367,p 0xe9cc59d394916a41524e612728f34618830c2),(366,p 0xe9cc59d314916a41524e612728f34518828c2),(134,p 0xe9cc5972d4914a41324e610728d2c418820c2),(266,p 0x3a631654a52488e73091c318818c2),(67,p 0xc63039ce1c318818c2)] ?_
  decide +kernel

theorem step8934 : Forces 15 137 12 [1,3,0,0,7,10,0,0,5,11,9,0,6,2] [] Required := by
  refine priced 10003 [(508,p 0xe9cc58e628731265728e612728f34618830c2),(255,p 0xe9cc58e62873125d524e612728f34618830c2),(84,p 0x1d318b2278e73091c318818c2)] ?_
  decide +kernel

theorem step8935 : Forces 15 137 12 [1,3,0,0,7,10,0,0,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step4000 : Forces 15 137 11 [1,3,0,0,7,10,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step8929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8930⟩, step8931⟩, True.intro⟩, True.intro⟩, step8932⟩, step8933⟩, True.intro⟩, step8934⟩, True.intro⟩, step8935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8936 : Forces 15 137 12 [1,3,0,0,7,0,10,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17837 : Forces 15 137 13 [1,3,11,0,7,0,10,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17838 : Forces 15 137 13 [1,3,11,12,7,0,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28760 : Forces 15 137 14 [1,3,11,0,7,12,10,0,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step28761 : Forces 15 137 14 [1,3,11,13,7,12,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step28762 : Forces 15 137 14 [1,3,11,0,7,12,10,13,5,0,9,0,6,2] [] Required := by
  refine priced 9998 [(625,p 0xe9cc59d394916a40b51c78c41862083102),(208,p 0x74e62cc96a48a52068a41852082902),(1042,p 0x6318)] ?_
  decide +kernel

theorem step28763 : Forces 15 137 14 [1,3,11,0,7,12,10,0,5,13,9,0,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step28764 : Forces 15 137 14 [1,3,11,0,7,12,10,0,5,0,9,13,6,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step17839 : Forces 15 137 13 [1,3,11,0,7,12,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28762⟩, True.intro⟩, step28763⟩, True.intro⟩, step28764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28765 : Forces 15 137 14 [1,3,11,0,7,0,10,12,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step28766 : Forces 15 137 14 [1,3,11,13,7,0,10,12,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step28767 : Forces 15 137 14 [1,3,11,0,7,13,10,12,5,0,9,0,6,2] [] Required := by
  refine priced 10005 [(323,p 0x1d398b3a72922d4816a38a51878c41862083102),(645,p 0xe9cc5992d4916a40a51c68a41852082902),(1613,p 0x6318)] ?_
  decide +kernel

theorem step28768 : Forces 15 137 14 [1,3,11,0,7,0,10,12,5,13,9,0,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step28769 : Forces 15 137 14 [1,3,11,0,7,0,10,12,5,0,9,13,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step17840 : Forces 15 137 13 [1,3,11,0,7,0,10,12,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28766⟩, True.intro⟩, step28767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28768⟩, True.intro⟩, step28769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17841 : Forces 15 137 13 [1,3,11,0,7,0,10,0,5,12,9,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17842 : Forces 15 137 13 [1,3,11,0,7,0,10,0,5,0,9,12,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1d35492e520e4c931478c41852082902),(909,p 0x172d49264a0e3c731458841842082102),(454,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step8937 : Forces 15 137 12 [1,3,11,0,7,0,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17838⟩, True.intro⟩, step17839⟩, True.intro⟩, step17840⟩, True.intro⟩, step17841⟩, True.intro⟩, step17842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8938 : Forces 15 137 12 [1,3,0,11,7,0,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17843 : Forces 15 137 13 [1,3,0,0,7,11,10,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step28770 : Forces 15 137 14 [1,3,12,0,7,11,10,0,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step28771 : Forces 15 137 14 [1,3,12,13,7,11,10,0,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step28772 : Forces 15 137 14 [1,3,12,0,7,11,10,13,5,0,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step28773 : Forces 15 137 14 [1,3,12,0,7,11,10,0,5,13,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step28774 : Forces 15 137 14 [1,3,12,0,7,11,10,0,5,0,9,13,6,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step17844 : Forces 15 137 13 [1,3,12,0,7,11,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28772⟩, True.intro⟩, step28773⟩, True.intro⟩, step28774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17845 : Forces 15 137 13 [1,3,0,12,7,11,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 9997 [(189,p 0x3a731674e524b9483894184a0a34618830c2),(377,p 0x3a731674e524b9483894184a0a34518828c2),(377,p 0x3a731664b524a9483894184a0a2c518828c2),(566,p 0xc63018c6)] ?_
  decide +kernel

theorem step17846 : Forces 15 137 13 [1,3,0,0,7,11,10,12,5,0,9,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x1d398b3a62922d4814a38f34518828c2),(417,p 0x74c62ca94a48b1c318818c2)] ?_
  decide +kernel

theorem step17847 : Forces 15 137 13 [1,3,0,0,7,11,10,0,5,12,9,0,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step17848 : Forces 15 137 13 [1,3,0,0,7,11,10,0,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step8939 : Forces 15 137 12 [1,3,0,0,7,11,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17844⟩, step17845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17846⟩, True.intro⟩, step17847⟩, True.intro⟩, step17848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8940 : Forces 15 137 12 [1,3,0,0,7,0,10,11,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(492,p 0xe9cc59d314916a40a51c992628f2c518828c2),(328,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(164,p 0x74e62cb96a48a52088e628b2c418820c2),(164,p 0x74e62cb96a48a52088e628b24418820c2),(163,p 0x3a6b1654a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step8941 : Forces 15 137 12 [1,3,0,0,7,0,10,0,5,11,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step8942 : Forces 15 137 12 [1,3,0,0,7,0,10,0,5,0,9,11,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4001 : Forces 15 137 11 [1,3,0,0,7,0,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step8936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8937⟩, step8938⟩, True.intro⟩, step8939⟩, True.intro⟩, step8940⟩, True.intro⟩, step8941⟩, True.intro⟩, step8942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8943 : Forces 15 137 12 [1,3,0,0,7,0,0,10,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step8944 : Forces 15 137 12 [1,3,11,0,7,0,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step8945 : Forces 15 137 12 [1,3,0,11,7,0,0,10,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0xe9cc59d314916a4154c8314398834518828c2),(333,p 0xe9cc5992d4916a4154c8314398834518828c2)] ?_
  decide +kernel

theorem step17849 : Forces 15 137 13 [1,3,0,0,7,11,0,10,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step17850 : Forces 15 137 13 [1,3,12,0,7,11,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step17851 : Forces 15 137 13 [1,3,0,12,7,11,0,10,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x74e62ce98a48b520a92730939439c834618830c2),(454,p 0x74e62ce98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step17852 : Forces 15 137 13 [1,3,0,0,7,11,12,10,5,0,9,0,6,2] [] Required := by
  refine priced 10003 [(323,p 0x3a731674e52462902d4714a30f34618830c2),(967,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step17853 : Forces 15 137 13 [1,3,0,0,7,11,0,10,5,12,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x3a7316398a1cc49528e612728f34618830c2),(370,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step17854 : Forces 15 137 13 [1,3,0,0,7,11,0,10,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step8946 : Forces 15 137 12 [1,3,0,0,7,11,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17850⟩, step17851⟩, True.intro⟩, True.intro⟩, step17852⟩, True.intro⟩, True.intro⟩, step17853⟩, True.intro⟩, step17854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8947 : Forces 15 137 12 [1,3,0,0,7,0,11,10,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(492,p 0xe9cc59d314916a40a51c992628f2c518828c2),(328,p 0xe9cc5992d4916a40a51c992628d2c518828c2),(164,p 0x74e62cb96a48a52088e628b2c418820c2),(164,p 0x74e62cb96a48a52088e628b24418820c2),(163,p 0x3a6b1654a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step8948 : Forces 15 137 12 [1,3,0,0,7,0,0,10,5,11,9,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x74e62c731431892a990628f34518828c2),(434,p 0x398c2278c62891c318818c2)] ?_
  decide +kernel

theorem step8949 : Forces 15 137 12 [1,3,0,0,7,0,0,10,5,0,9,11,6,2] [] Required := by
  refine priced 9999 [(351,p 0x3a729231482a992628f34618830c2),(175,p 0x3a62922d482a992628f2c518828c2),(263,p 0x325a922d4826990628d2c518828c2),(264,p 0x1729492678c628b24318818c2),(263,p 0x1529492678c628b1c318818c2)] ?_
  decide +kernel

theorem step4002 : Forces 15 137 11 [1,3,0,0,7,0,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step8943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8944⟩, step8945⟩, True.intro⟩, step8946⟩, step8947⟩, True.intro⟩, True.intro⟩, step8948⟩, True.intro⟩, step8949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4003 : Forces 15 137 11 [1,3,0,0,7,0,0,0,5,10,9,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624baa990628f34518828c2),(434,p 0xe6309a278c62891c318818c2)] ?_
  decide +kernel

theorem step4004 : Forces 15 137 11 [1,3,0,0,7,0,0,0,5,0,9,10,6,2] [] Required := by
  refine priced 33 [(1,p 0x74e524baa992628f34518828c2),(2,p 0x64b524aa688e628d2c418820c2),(1,p 0x5cb524aa688e628d24418820c2),(1,p 0x5ca5249a678c628b1c318818c2)] ?_
  decide +kernel

theorem step2005 : Forces 15 137 10 [1,3,0,0,7,0,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step3997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3998⟩, step3999⟩, True.intro⟩, step4000⟩, step4001⟩, step4002⟩, True.intro⟩, step4003⟩, True.intro⟩, step4004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4005 : Forces 15 137 11 [1,3,0,0,7,0,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step4006 : Forces 15 137 11 [1,3,10,0,7,0,0,0,5,0,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0xeae5a925533c731458a41852082902),(2,p 0xcaa52924cf3c63142108),(1,p 0x2ea94a4933c63182108)] ?_
  decide +kernel

theorem step4007 : Forces 15 137 11 [1,3,0,10,7,0,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step4008 : Forces 15 137 11 [1,3,0,0,7,10,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step8950 : Forces 15 137 12 [1,3,0,0,7,0,10,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8951 : Forces 15 137 12 [1,3,11,0,7,0,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8952 : Forces 15 137 12 [1,3,0,11,7,0,10,0,5,0,0,9,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d31492e520e4c9314398834518828c2),(1,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step8953 : Forces 15 137 12 [1,3,0,0,7,11,10,0,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(208,p 0x75d39492e520e290612829134618830c2),(417,p 0x75d39492e520e250612828f34618830c2),(208,p 0x1b54a524992838b1c318818c2),(625,p 0x1954a524990838b1c318818c2)] ?_
  decide +kernel

theorem step8954 : Forces 15 137 12 [1,3,0,0,7,0,10,11,5,0,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step8955 : Forces 15 137 12 [1,3,0,0,7,0,10,0,5,11,0,9,6,2] [] Required := by
  refine priced 9999 [(102,p 0x74e5a872d25ca41c992628f34618830c2),(510,p 0x74e5a872d25ca41c992628f34518828c2),(204,p 0x74c5a85ad254a41c88e628d2c518828c2),(613,p 0x5ad64c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step8956 : Forces 15 137 12 [1,3,0,0,7,0,10,0,5,0,11,9,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4009 : Forces 15 137 11 [1,3,0,0,7,0,10,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step8950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8951⟩, step8952⟩, True.intro⟩, step8953⟩, True.intro⟩, step8954⟩, True.intro⟩, step8955⟩, step8956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4010 : Forces 15 137 11 [1,3,0,0,7,0,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step4011 : Forces 15 137 11 [1,3,0,0,7,0,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step4012 : Forces 15 137 11 [1,3,0,0,7,0,0,0,5,0,10,9,6,2] [] Required := by
  refine priced 33 [(1,p 0x74e524baa992628f34518828c2),(2,p 0x64b524aa688e628d2c418820c2),(1,p 0x5cb524aa688e628d24418820c2),(1,p 0x5ca5249a678c628b1c318818c2)] ?_
  decide +kernel

theorem step2006 : Forces 15 137 10 [1,3,0,0,7,0,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step4005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4006⟩, step4007⟩, True.intro⟩, step4008⟩, step4009⟩, step4010⟩, True.intro⟩, step4011⟩, step4012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step804 : Forces 15 137 8 [1,3,0,0,0,7,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 9997 [(444,p 0x75d74e524baa51cc4cf34618830c2),(223,p 0x75d5cb524aa649cc3cd24418820c2),(444,p 0x75d5cb524aa641cc3cd24418820c2),(222,p 0x75754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step2007 : Forces 15 137 10 [1,3,0,0,0,0,7,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step4013 : Forces 15 137 11 [1,3,9,0,0,0,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step4014 : Forces 15 137 11 [1,3,9,10,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(204,p 0x1d75d35492e5a0e55320a40e51872883942),(612,p 0x1d7572d492a4a0e3cf14a40a51852882942),(1021,p 0x3acae52924c941c7962948)] ?_
  decide +kernel

theorem step8957 : Forces 15 137 12 [1,3,9,0,10,0,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8958 : Forces 15 137 12 [1,3,9,11,10,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8959 : Forces 15 137 12 [1,3,9,0,10,11,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 40 [(2,p 0xebae9ca4972d0714830941478e41872083902),(1,p 0x75d5cb524992838841858841842082102),(3,p 0x3abaa52924c841c2108),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step8960 : Forces 15 137 12 [1,3,9,0,10,0,7,11,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(1071,p 0xebac96a48a520528e4c831468a41852082902),(358,p 0x3abaa52923c63142108),(357,p 0x65754a524318c),(1071,p 0xcae5294)] ?_
  decide +kernel

theorem step8961 : Forces 15 137 12 [1,3,9,0,10,0,7,0,5,11,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step35418 : Forces 15 137 15 [1,3,9,0,10,0,7,0,5,0,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step35419 : Forces 15 137 15 [1,3,9,14,10,0,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step38533 : Forces 15 137 16 [1,3,9,0,10,14,7,0,5,0,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step38534 : Forces 15 137 16 [1,3,9,15,10,14,7,0,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step38535 : Forces 15 137 16 [1,3,9,0,10,14,7,15,5,0,11,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52058a41842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step38536 : Forces 15 137 16 [1,3,9,0,10,14,7,0,5,15,11,0,6,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step38537 : Forces 15 137 16 [1,3,9,0,10,14,7,0,5,0,11,15,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step35420 : Forces 15 137 15 [1,3,9,0,10,14,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step38533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38535⟩, True.intro⟩, step38536⟩, True.intro⟩, step38537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35421 : Forces 15 137 15 [1,3,9,0,10,0,7,14,5,0,11,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x74e62cb96a48a520528e4c731468a41852082902),(1250,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step35422 : Forces 15 137 15 [1,3,9,0,10,0,7,0,5,14,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x74e62c731439892e5a0e54931478c41862083102),(555,p 0x1d398b2a4a0e3c731458841842082102)] ?_
  decide +kernel

theorem step35423 : Forces 15 137 15 [1,3,9,0,10,0,7,0,5,0,11,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step28775 : Forces 15 137 14 [1,3,9,0,10,0,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step35418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35419⟩, True.intro⟩, step35420⟩, True.intro⟩, step35421⟩, True.intro⟩, step35422⟩, True.intro⟩, step35423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17855 : Forces 15 137 13 [1,3,9,0,10,0,7,0,5,0,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28775
  decide +kernel

theorem step8962 : Forces 15 137 12 [1,3,9,0,10,0,7,0,5,0,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17855
  decide +kernel

theorem step8963 : Forces 15 137 12 [1,3,9,0,10,0,7,0,5,0,0,11,6,2] [] Required := by
  refine priced 10000 [(345,p 0x7592d492a520e44731458a41852082902),(345,p 0x7572d49264a0e3c731458841842082102),(689,p 0x7572949264a0e3c731458841842082102),(1380,p 0x1754a52489083873182108),(689,p 0x5d529491084073182108)] ?_
  decide +kernel

theorem step4015 : Forces 15 137 11 [1,3,9,0,10,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8958⟩, True.intro⟩, step8959⟩, True.intro⟩, step8960⟩, True.intro⟩, step8961⟩, step8962⟩, step8963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4016 : Forces 15 137 11 [1,3,9,0,0,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1d75d39492e5a0e29062678e41872083902),(741,p 0x1d7572d492a4a0e21061e58841842082102),(370,p 0x3abaa529225081a2108)] ?_
  decide +kernel

theorem step4017 : Forces 15 137 11 [1,3,9,0,0,0,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1d7572d4914a40a51c99e58a41852082902),(715,p 0x1d6d72d4914a40a51c89e58841842082102),(714,p 0x75754a52479a2108)] ?_
  decide +kernel

theorem step4018 : Forces 15 137 11 [1,3,9,0,0,0,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 9999 [(294,p 0x1d74e5a872d25cb41caa678e41862083102),(294,p 0x1d74d5a862d254a41c99e68a41852082902),(588,p 0x1d64b5a85ad254941c79e58841842082102),(295,p 0xe96b5884207962108),(588,p 0x325ad621081a294a)] ?_
  decide +kernel

theorem step4019 : Forces 15 137 11 [1,3,9,0,0,0,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 9999 [(367,p 0x1d398b3a72925cb41caa678e41862083102),(92,p 0x1d398b325a9254941c89e58a41842082102),(183,p 0x1d398b2e5a9254941c89e58a41842082102),(459,p 0x1d398b2e5a9254941c89e58841842082102),(92,p 0x1d398b2e5a924c941c89e58841842082102),(91,p 0x1d398b2e5a924c941c79e58841842082102)] ?_
  decide +kernel

theorem step4020 : Forces 15 137 11 [1,3,9,0,0,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084206962108)] ?_
  decide +kernel

theorem step2008 : Forces 15 137 10 [1,3,9,0,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step4013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4014⟩, step4015⟩, step4016⟩, True.intro⟩, step4017⟩, True.intro⟩, step4018⟩, step4019⟩, step4020⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
