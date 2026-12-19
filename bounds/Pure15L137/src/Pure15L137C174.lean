import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5778 : Forces 15 137 11 [1,3,9,0,8,0,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step5779 : Forces 15 137 11 [1,3,9,10,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524baa99062873103186),(2,p 0x3aeae5a925534473143188),(2,p 0x1d5d529492689e318a)] ?_
  decide +kernel

theorem step5780 : Forces 15 137 11 [1,3,9,0,8,10,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(139,p 0x1d75d39492ea92730939478c41862083102),(417,p 0x1d75d31492ea92730939478c41862083102),(277,p 0x1d7572d492a990730739468a41852082902),(278,p 0xeaea94a4933c73982108),(1667,p 0x657294a2239ce)] ?_
  decide +kernel

theorem step13270 : Forces 15 137 12 [1,3,9,0,8,0,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step13271 : Forces 15 137 12 [1,3,9,11,8,0,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step13272 : Forces 15 137 12 [1,3,9,0,8,11,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0xebae98a497290712830941478c41862083102),(715,p 0xeaea94a4894202108),(714,p 0x195ca5284210),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step13273 : Forces 15 137 12 [1,3,9,0,8,0,10,11,6,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0xebac96a48a520528e4c831468a41852082902),(588,p 0x75d5cb524529044731458a41852082902),(2353,p 0x195ca528318c)] ?_
  decide +kernel

theorem step13274 : Forces 15 137 12 [1,3,9,0,8,0,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step13275 : Forces 15 137 12 [1,3,9,0,8,0,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc5992d492a4a0e44731468a41852082902),(2,p 0x318c14a508420318c),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step13276 : Forces 15 137 12 [1,3,9,0,8,0,10,0,6,0,0,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7572d49264a0e3c731458a41842082102),(666,p 0x7572949264a0e3c731458841842082102),(1000,p 0x5d5294926420e3c63142108),(1667,p 0x5d529491084063182108)] ?_
  decide +kernel

theorem step5781 : Forces 15 137 11 [1,3,9,0,8,0,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13271⟩, True.intro⟩, step13272⟩, True.intro⟩, step13273⟩, True.intro⟩, step13274⟩, step13275⟩, step13276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5782 : Forces 15 137 11 [1,3,9,0,8,0,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52943c63182108)] ?_
  decide +kernel

theorem step5783 : Forces 15 137 11 [1,3,9,0,8,0,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(180,p 0x1d74e5a872d25d754931478e41862083102),(180,p 0x1d74e5a872d25d554931478c41862083102),(541,p 0x1d74c5a85ad255544731468a41852082902),(90,p 0x3a5ad64d13c63142108),(180,p 0xe96b5933c63182108),(1081,p 0x64b5ac89e318c)] ?_
  decide +kernel

theorem step5784 : Forces 15 137 11 [1,3,9,0,8,0,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(333,p 0x1d398b3a72925d74c931478c41862083102),(334,p 0x1d398b325a9255344731468a41852082902),(333,p 0x1d398b2e5a9255344731458a41852082902),(1667,p 0x18c60a52889e318c),(333,p 0x89e318c)] ?_
  decide +kernel

theorem step5785 : Forces 15 137 11 [1,3,9,0,8,0,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 9999 [(769,p 0xeae52925533c731468a41852082902),(3077,p 0xb94a5133c63182108),(3077,p 0x17294a1e318c)] ?_
  decide +kernel

theorem step2509 : Forces 15 137 10 [1,3,9,0,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5779⟩, True.intro⟩, step5780⟩, step5781⟩, step5782⟩, True.intro⟩, step5783⟩, step5784⟩, step5785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5786 : Forces 15 137 11 [1,3,0,9,8,0,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c8314398834518828c2),(2,p 0x3aeae5a92553447314318824418820c2),(2,p 0x1d5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step5787 : Forces 15 137 11 [1,3,10,9,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524baa99062873103186),(2,p 0x3aeae5a925534473143188),(2,p 0x1d5d529492689e318a)] ?_
  decide +kernel

theorem step5788 : Forces 15 137 11 [1,3,0,9,8,10,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d75d39492ea92730939441c834618830c2),(277,p 0x1d75d31492aa92730939441c834618830c2)] ?_
  decide +kernel

theorem step5789 : Forces 15 137 11 [1,3,0,9,8,0,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x1d75d31492a520e4c831439882c518828c2),(370,p 0x1d7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13277 : Forces 15 137 12 [1,3,0,9,8,0,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step13278 : Forces 15 137 12 [1,3,11,9,8,0,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a99062873103186),(2,p 0x1d7572d4914a4134473143188),(2,p 0x75754a52489e318a)] ?_
  decide +kernel

theorem step13279 : Forces 15 137 12 [1,3,0,9,8,11,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13280 : Forces 15 137 12 [1,3,0,9,8,0,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13281 : Forces 15 137 12 [1,3,0,9,8,0,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step13282 : Forces 15 137 12 [1,3,0,9,8,0,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step13283 : Forces 15 137 12 [1,3,0,9,8,0,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5790 : Forces 15 137 11 [1,3,0,9,8,0,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13278⟩, True.intro⟩, True.intro⟩, step13279⟩, step13280⟩, True.intro⟩, True.intro⟩, step13281⟩, step13282⟩, step13283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5791 : Forces 15 137 11 [1,3,0,9,8,0,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 41 [(1,p 0x1d74e5a872d25d5549314418834618830c2),(2,p 0x1d74e5a862d25d54c8314398834518828c2),(1,p 0x1d74b5a85ad255544731431882c518828c2),(1,p 0x318c2239ce)] ?_
  decide +kernel

theorem step5792 : Forces 15 137 11 [1,3,0,9,8,0,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3662925d34c831439882c518828c2)] ?_
  decide +kernel

theorem step5793 : Forces 15 137 11 [1,3,0,9,8,0,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step2510 : Forces 15 137 10 [1,3,0,9,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5787⟩, True.intro⟩, True.intro⟩, step5788⟩, step5789⟩, step5790⟩, True.intro⟩, step5791⟩, step5792⟩, step5793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5794 : Forces 15 137 11 [1,3,0,0,8,9,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e610728f34518828c2),(2,p 0x3aeae5a9255320e60e728d24418820c2),(2,p 0x1d5d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step5795 : Forces 15 137 11 [1,3,10,0,8,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(139,p 0x1d75d39492ea92730939478c41862083102),(417,p 0x1d75d31492ea92730939478c41862083102),(277,p 0x1d7572d492a990730739468a41852082902),(278,p 0xeaea94a4933c73982108),(1667,p 0x657294a2239ce)] ?_
  decide +kernel

theorem step5796 : Forces 15 137 11 [1,3,0,10,8,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d75d39492ea92730939441c834618830c2),(277,p 0x1d75d31492aa92730939441c834618830c2)] ?_
  decide +kernel

theorem step13284 : Forces 15 137 12 [1,3,0,0,8,9,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step23874 : Forces 15 137 13 [1,3,11,0,8,9,10,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step23875 : Forces 15 137 13 [1,3,11,12,8,9,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step23876 : Forces 15 137 13 [1,3,11,0,8,9,10,12,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1d7592d4916a40a51c78c41852082902),(1429,p 0x75754a5242108),(714,p 0x65754a5242108)] ?_
  decide +kernel

theorem step23877 : Forces 15 137 13 [1,3,11,0,8,9,10,0,6,12,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step32173 : Forces 15 137 14 [1,3,11,0,8,9,10,0,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32174 : Forces 15 137 14 [1,3,11,13,8,9,10,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step32175 : Forces 15 137 14 [1,3,11,0,8,9,10,13,6,0,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32176 : Forces 15 137 14 [1,3,11,0,8,9,10,0,6,13,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32177 : Forces 15 137 14 [1,3,11,0,8,9,10,0,6,0,12,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step23878 : Forces 15 137 13 [1,3,11,0,8,9,10,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step32173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32175⟩, True.intro⟩, step32176⟩, True.intro⟩, step32177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23879 : Forces 15 137 13 [1,3,11,0,8,9,10,0,6,0,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13285 : Forces 15 137 12 [1,3,11,0,8,9,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step23874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23876⟩, True.intro⟩, step23877⟩, step23878⟩, step23879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13286 : Forces 15 137 12 [1,3,0,11,8,9,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step13287 : Forces 15 137 12 [1,3,0,0,8,9,10,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step13288 : Forces 15 137 12 [1,3,0,0,8,9,10,0,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step23880 : Forces 15 137 13 [1,3,0,0,8,9,10,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32178 : Forces 15 137 14 [1,3,12,0,8,9,10,0,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32179 : Forces 15 137 14 [1,3,12,13,8,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32180 : Forces 15 137 14 [1,3,12,0,8,9,10,13,6,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32181 : Forces 15 137 14 [1,3,12,0,8,9,10,0,6,13,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32182 : Forces 15 137 14 [1,3,12,0,8,9,10,0,6,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step23881 : Forces 15 137 13 [1,3,12,0,8,9,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32180⟩, True.intro⟩, step32181⟩, True.intro⟩, step32182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23882 : Forces 15 137 13 [1,3,0,12,8,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step23883 : Forces 15 137 13 [1,3,0,0,8,9,10,12,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x3a731674e5245a902d4714a30f34618830c2),(877,p 0xe9cc5972d4914a40d24418820c2),(176,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step23884 : Forces 15 137 13 [1,3,0,0,8,9,10,0,6,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x74e62c731439892e5a0e290612828f34618830c2),(277,p 0x74e62c731439892e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step23885 : Forces 15 137 13 [1,3,0,0,8,9,10,0,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13289 : Forces 15 137 12 [1,3,0,0,8,9,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23881⟩, step23882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23883⟩, True.intro⟩, step23884⟩, True.intro⟩, step23885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13290 : Forces 15 137 12 [1,3,0,0,8,9,10,0,6,0,0,11,5,2] [] Required := by
  refine priced 10003 [(221,p 0x75d39492e520e290612829134618830c2),(387,p 0x75d39492e520e250612828f34618830c2),(55,p 0x3ab94a493250710830d24318818c2),(55,p 0x3ab94a493250710830b1c318818c2),(774,p 0x1954a524990838b1c318818c2)] ?_
  decide +kernel

theorem step5797 : Forces 15 137 11 [1,3,0,0,8,9,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13285⟩, step13286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13287⟩, True.intro⟩, step13288⟩, step13289⟩, step13290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13291 : Forces 15 137 12 [1,3,0,0,8,9,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step13292 : Forces 15 137 12 [1,3,11,0,8,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(167,p 0xebae98a48b520a94730939478c41862083102),(500,p 0xebae98a48b520a92730939468c41862083102),(166,p 0xebab96a48a520992730839468a41852082902),(334,p 0x3ab94a50739c2108),(1333,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step13293 : Forces 15 137 12 [1,3,0,11,8,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13294 : Forces 15 137 12 [1,3,0,0,8,9,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step13295 : Forces 15 137 12 [1,3,0,0,8,9,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step23886 : Forces 15 137 13 [1,3,0,0,8,9,0,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23887 : Forces 15 137 13 [1,3,12,0,8,9,0,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step23888 : Forces 15 137 13 [1,3,0,12,8,9,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23889 : Forces 15 137 13 [1,3,0,0,8,9,12,10,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x3a731674e5245a902d4714a30f34618830c2),(877,p 0xe9cc5972d4914a40d24418820c2),(176,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step23890 : Forces 15 137 13 [1,3,0,0,8,9,0,10,6,12,11,0,5,2] [] Required := by
  refine priced 10000 [(210,p 0x74e62c731439891cc4192ce614729134618830c2),(70,p 0x74e62c731439891cc41528e612728f34618830c2),(559,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step23891 : Forces 15 137 13 [1,3,0,0,8,9,0,10,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step13296 : Forces 15 137 12 [1,3,0,0,8,9,0,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23887⟩, step23888⟩, True.intro⟩, True.intro⟩, step23889⟩, True.intro⟩, True.intro⟩, step23890⟩, True.intro⟩, step23891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13297 : Forces 15 137 12 [1,3,0,0,8,9,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5798 : Forces 15 137 11 [1,3,0,0,8,9,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13292⟩, step13293⟩, True.intro⟩, True.intro⟩, step13294⟩, True.intro⟩, True.intro⟩, step13295⟩, step13296⟩, step13297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5799 : Forces 15 137 11 [1,3,0,0,8,9,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step13298 : Forces 15 137 12 [1,3,0,0,8,9,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step23892 : Forces 15 137 13 [1,3,11,0,8,9,0,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step23893 : Forces 15 137 13 [1,3,11,12,8,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step32183 : Forces 15 137 14 [1,3,11,0,8,9,12,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32184 : Forces 15 137 14 [1,3,11,13,8,9,12,0,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step41315 : Forces 15 137 17 [1,3,11,0,8,9,12,13,6,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41316 : Forces 15 137 17 [1,3,11,16,8,9,12,13,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41317 : Forces 15 137 17 [1,3,11,0,8,9,12,13,6,16,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e62478c41862083102)] ?_
  decide +kernel

theorem step41318 : Forces 15 137 17 [1,3,11,0,8,9,12,13,6,0,10,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39609 : Forces 15 137 16 [1,3,11,0,8,9,12,13,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41317⟩, True.intro⟩, step41318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37080 : Forces 15 137 15 [1,3,11,0,8,9,12,13,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39609
  decide +kernel

theorem step32185 : Forces 15 137 14 [1,3,11,0,8,9,12,13,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37080
  decide +kernel

theorem step32186 : Forces 15 137 14 [1,3,11,0,8,9,12,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step32187 : Forces 15 137 14 [1,3,11,0,8,9,12,0,6,0,10,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step23894 : Forces 15 137 13 [1,3,11,0,8,9,12,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32185⟩, True.intro⟩, step32186⟩, True.intro⟩, step32187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32188 : Forces 15 137 14 [1,3,11,0,8,9,0,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32189 : Forces 15 137 14 [1,3,11,13,8,9,0,12,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41319 : Forces 15 137 17 [1,3,11,0,8,9,13,12,6,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41320 : Forces 15 137 17 [1,3,11,16,8,9,13,12,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41321 : Forces 15 137 17 [1,3,11,0,8,9,13,12,6,16,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step41322 : Forces 15 137 17 [1,3,11,0,8,9,13,12,6,0,10,16,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step39610 : Forces 15 137 16 [1,3,11,0,8,9,13,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41321⟩, True.intro⟩, step41322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37081 : Forces 15 137 15 [1,3,11,0,8,9,13,12,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39610
  decide +kernel

theorem step32190 : Forces 15 137 14 [1,3,11,0,8,9,13,12,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37081
  decide +kernel

theorem step32191 : Forces 15 137 14 [1,3,11,0,8,9,0,12,6,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32192 : Forces 15 137 14 [1,3,11,0,8,9,0,12,6,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step23895 : Forces 15 137 13 [1,3,11,0,8,9,0,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32189⟩, True.intro⟩, True.intro⟩, step32190⟩, True.intro⟩, True.intro⟩, step32191⟩, True.intro⟩, step32192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23896 : Forces 15 137 13 [1,3,11,0,8,9,0,0,6,12,10,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892ea92730939478c41862083102),(370,p 0x1cc6134473982108)] ?_
  decide +kernel

theorem step23897 : Forces 15 137 13 [1,3,11,0,8,9,0,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step13299 : Forces 15 137 12 [1,3,11,0,8,9,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23893⟩, True.intro⟩, True.intro⟩, step23894⟩, step23895⟩, True.intro⟩, step23896⟩, True.intro⟩, step23897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13300 : Forces 15 137 12 [1,3,0,11,8,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc59d39492ea92730939441c834618830c2),(222,p 0xe9cc5992d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step23898 : Forces 15 137 13 [1,3,0,0,8,9,11,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32193 : Forces 15 137 14 [1,3,12,0,8,9,11,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32194 : Forces 15 137 14 [1,3,12,13,8,9,11,0,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step37082 : Forces 15 137 15 [1,3,12,0,8,9,11,13,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37083 : Forces 15 137 15 [1,3,12,14,8,9,11,13,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step37084 : Forces 15 137 15 [1,3,12,0,8,9,11,13,6,14,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step37085 : Forces 15 137 15 [1,3,12,0,8,9,11,13,6,0,10,14,5,2] [] Required := by
  refine collision 7 9 11 13 19 ?_
  decide +kernel

theorem step32195 : Forces 15 137 14 [1,3,12,0,8,9,11,13,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step37082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37084⟩, True.intro⟩, step37085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32196 : Forces 15 137 14 [1,3,12,0,8,9,11,0,6,13,10,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32197 : Forces 15 137 14 [1,3,12,0,8,9,11,0,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step23899 : Forces 15 137 13 [1,3,12,0,8,9,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32195⟩, True.intro⟩, step32196⟩, True.intro⟩, step32197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23900 : Forces 15 137 13 [1,3,0,12,8,9,11,0,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step32198 : Forces 15 137 14 [1,3,0,0,8,9,11,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step32199 : Forces 15 137 14 [1,3,13,0,8,9,11,12,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step32200 : Forces 15 137 14 [1,3,0,13,8,9,11,12,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e34518828c2),(2,p 0x3a73165cb524529024418820c2),(2,p 0x398c2a52921c318818c2)] ?_
  decide +kernel

theorem step32201 : Forces 15 137 14 [1,3,0,0,8,9,11,12,6,13,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step32202 : Forces 15 137 14 [1,3,0,0,8,9,11,12,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step23901 : Forces 15 137 13 [1,3,0,0,8,9,11,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32199⟩, step32200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32201⟩, True.intro⟩, step32202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23902 : Forces 15 137 13 [1,3,0,0,8,9,11,0,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step23903 : Forces 15 137 13 [1,3,0,0,8,9,11,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step13301 : Forces 15 137 12 [1,3,0,0,8,9,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23899⟩, step23900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23901⟩, True.intro⟩, step23902⟩, True.intro⟩, step23903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13302 : Forces 15 137 12 [1,3,0,0,8,9,0,11,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step13303 : Forces 15 137 12 [1,3,0,0,8,9,0,0,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step13304 : Forces 15 137 12 [1,3,0,0,8,9,0,0,6,0,10,11,5,2] [] Required := by
  refine priced 9999 [(526,p 0x3a72925d524e612728f34618830c2),(351,p 0x2e5a9255320e60e728d24418820c2),(351,p 0x2e52924d31ce60e728b1c318818c2),(176,p 0x1529492678e730b1c318818c2)] ?_
  decide +kernel

theorem step5800 : Forces 15 137 11 [1,3,0,0,8,9,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13299⟩, step13300⟩, True.intro⟩, True.intro⟩, step13301⟩, step13302⟩, True.intro⟩, step13303⟩, True.intro⟩, step13304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5801 : Forces 15 137 11 [1,3,0,0,8,9,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step2511 : Forces 15 137 10 [1,3,0,0,8,9,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5795⟩, step5796⟩, True.intro⟩, True.intro⟩, step5797⟩, step5798⟩, True.intro⟩, step5799⟩, step5800⟩, step5801⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
