import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8316 : Forces 14 118 9 [1,3,0,0,7,0,0,0,6,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa990628f34518828c2),(2,p 0x366b166ca524aa688e628d24418820c2),(2,p 0xd9ac58a5289a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8317 : Forces 14 118 9 [1,3,8,0,7,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 9998 [(192,p 0x1b358b366a925d54c931478c41862083102),(673,p 0x1b358b366a925d34c831468a41852082902),(289,p 0x1b358b2e5a924d33c731458841842082102),(673,p 0xd63089e318c),(288,p 0x358c1e318c)] ?_
  decide +kernel

theorem step8318 : Forces 14 118 9 [1,3,0,8,7,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x1b358b3662925d34c831439882c518828c2)] ?_
  decide +kernel

theorem step17114 : Forces 14 118 10 [1,3,0,0,7,8,0,0,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e610728f34518828c2),(2,p 0x1b358b36529255320e60e728d24418820c2),(2,p 0x366b16294a2688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17115 : Forces 14 118 10 [1,3,9,0,7,8,0,0,6,0,5,0,2] [] Required := by
  refine priced 10004 [(172,p 0xd9ac59b354936a92730939478c41862083102),(518,p 0xd9ac59b35492ea92730939478c41862083102),(517,p 0xd9ac59729492678e73073942108),(345,p 0x1b358b14a5133c73982108),(172,p 0x6cd62c52944c739c2108)] ?_
  decide +kernel

theorem step17116 : Forces 14 118 10 [1,3,0,9,7,8,0,0,6,0,5,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step17117 : Forces 14 118 10 [1,3,0,0,7,8,9,0,6,0,5,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step17118 : Forces 14 118 10 [1,3,0,0,7,8,0,9,6,0,5,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step17119 : Forces 14 118 10 [1,3,0,0,7,8,0,0,6,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step31268 : Forces 14 118 11 [1,3,0,0,7,8,0,0,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step31269 : Forces 14 118 11 [1,3,10,0,7,8,0,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31270 : Forces 14 118 11 [1,3,0,10,7,8,0,0,6,0,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c82c518828c2),(1,p 0x44739c18c6)] ?_
  decide +kernel

theorem step31271 : Forces 14 118 11 [1,3,0,0,7,8,10,0,6,0,5,9,2] [] Required := by
  refine priced 9999 [(357,p 0x1b35492e520e250612828f34618830c2),(357,p 0x1b35492e520e250612828f34518828c2),(715,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step31272 : Forces 14 118 11 [1,3,0,0,7,8,0,10,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step31273 : Forces 14 118 11 [1,3,0,0,7,8,0,0,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17120 : Forces 14 118 10 [1,3,0,0,7,8,0,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31269⟩, step31270⟩, True.intro⟩, True.intro⟩, step31271⟩, step31272⟩, True.intro⟩, step31273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8319 : Forces 14 118 9 [1,3,0,0,7,8,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17115⟩, step17116⟩, True.intro⟩, True.intro⟩, step17117⟩, step17118⟩, True.intro⟩, step17119⟩, True.intro⟩, step17120⟩, True.intro⟩
  decide +kernel

theorem step17121 : Forces 14 118 10 [1,3,0,0,7,0,8,0,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31274 : Forces 14 118 11 [1,3,9,0,7,0,8,0,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31275 : Forces 14 118 11 [1,3,9,10,7,0,8,0,6,0,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31276 : Forces 14 118 11 [1,3,9,0,7,10,8,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x6cd62cd9aa497290712830941478e41862083102),(968,p 0x1b358b2e52924c841c2108),(484,p 0x6b18)] ?_
  decide +kernel

theorem step31277 : Forces 14 118 11 [1,3,9,0,7,0,8,10,6,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x6cd62cd9aa48b520528e4c931478c41852082902),(3,p 0x6cd62cb94a48f18c5162106)] ?_
  decide +kernel

theorem step31278 : Forces 14 118 11 [1,3,9,0,7,0,8,0,6,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31279 : Forces 14 118 11 [1,3,9,0,7,0,8,0,6,0,5,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step17122 : Forces 14 118 10 [1,3,9,0,7,0,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31275⟩, True.intro⟩, step31276⟩, True.intro⟩, step31277⟩, True.intro⟩, step31278⟩, True.intro⟩, step31279⟩, True.intro⟩
  decide +kernel

theorem step17123 : Forces 14 118 10 [1,3,0,9,7,0,8,0,6,0,5,0,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ac59b35492e520e4c831439882c518828c2),(555,p 0xd9ac59b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17124 : Forces 14 118 10 [1,3,0,0,7,9,8,0,6,0,5,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step17125 : Forces 14 118 10 [1,3,0,0,7,0,8,9,6,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step17126 : Forces 14 118 10 [1,3,0,0,7,0,8,0,6,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31280 : Forces 14 118 11 [1,3,0,0,7,0,8,0,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31281 : Forces 14 118 11 [1,3,10,0,7,0,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31282 : Forces 14 118 11 [1,3,0,10,7,0,8,0,6,0,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x1b35492e4a0e4c831439882c518828c2),(555,p 0x1b31492a4a0e4c831439882c518828c2),(556,p 0x4210)] ?_
  decide +kernel

theorem step98538 : Forces 14 118 13 [1,3,0,0,7,10,8,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98539 : Forces 14 118 13 [1,3,12,0,7,10,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98540 : Forces 14 118 13 [1,3,0,12,7,10,8,0,6,0,5,9,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd524b9483894184a0a34618830c2),(454,p 0x6cd524b9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step98541 : Forces 14 118 13 [1,3,0,0,7,10,8,12,6,0,5,9,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step98542 : Forces 14 118 13 [1,3,0,0,7,10,8,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step57546 : Forces 14 118 12 [1,3,0,0,7,10,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98539⟩, step98540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98541⟩, True.intro⟩, step98542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31283 : Forces 14 118 11 [1,3,0,0,7,10,8,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57546
  decide +kernel

theorem step31284 : Forces 14 118 11 [1,3,0,0,7,0,8,10,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step31285 : Forces 14 118 11 [1,3,0,0,7,0,8,0,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17127 : Forces 14 118 10 [1,3,0,0,7,0,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31281⟩, step31282⟩, True.intro⟩, step31283⟩, True.intro⟩, step31284⟩, True.intro⟩, step31285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8320 : Forces 14 118 9 [1,3,0,0,7,0,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17122⟩, step17123⟩, True.intro⟩, step17124⟩, True.intro⟩, step17125⟩, True.intro⟩, step17126⟩, True.intro⟩, step17127⟩, True.intro⟩
  decide +kernel

theorem step8321 : Forces 14 118 9 [1,3,0,0,7,0,0,8,6,0,5,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8322 : Forces 14 118 9 [1,3,0,0,7,0,0,0,6,8,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa990628f34518828c2),(2,p 0xd9ac58d628aa688e628d24418820c2),(2,p 0x6cd62c9a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17128 : Forces 14 118 10 [1,3,0,0,7,0,0,0,6,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step17129 : Forces 14 118 10 [1,3,9,0,7,0,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step17130 : Forces 14 118 10 [1,3,0,9,7,0,0,0,6,0,5,8,2] [] Required := by
  refine priced 10004 [(75,p 0x366a925d34c9314418834618830c2),(821,p 0x366a925d34c831439882c518828c2),(149,p 0x365a925534c731439882c518828c2),(373,p 0x133c631818c6)] ?_
  decide +kernel

theorem step57547 : Forces 14 118 12 [1,3,0,0,7,9,0,0,6,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step57548 : Forces 14 118 12 [1,3,11,0,7,9,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57549 : Forces 14 118 12 [1,3,0,11,7,9,0,0,6,0,5,8,2] [] Required := by
  refine priced 10006 [(313,p 0x1b35492ea92730939439c834618830c2),(312,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492e992730839439c834518828c2),(625,p 0x2239ce)] ?_
  decide +kernel

theorem step98543 : Forces 14 118 13 [1,3,0,0,7,9,11,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98544 : Forces 14 118 13 [1,3,12,0,7,9,11,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98545 : Forces 14 118 13 [1,3,0,12,7,9,11,0,6,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step164928 : Forces 14 118 15 [1,3,0,0,7,9,11,12,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164929 : Forces 14 118 15 [1,3,14,0,7,9,11,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step185396 : Forces 14 118 18 [1,3,0,14,7,9,11,12,6,0,5,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185397 : Forces 14 118 18 [1,3,17,14,7,9,11,12,6,0,5,8,2] [] Required := by
  refine collision 2 5 5 9 38 ?_
  decide +kernel

theorem step185398 : Forces 14 118 18 [1,3,0,14,7,9,11,12,6,17,5,8,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step181917 : Forces 14 118 17 [1,3,0,14,7,9,11,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step185396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175606 : Forces 14 118 16 [1,3,0,14,7,9,11,12,6,0,5,8,2] [] Required := by
  refine advance 4 6 ?_ step181917
  decide +kernel

theorem step164930 : Forces 14 118 15 [1,3,0,14,7,9,11,12,6,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175606
  decide +kernel

theorem step164931 : Forces 14 118 15 [1,3,0,0,7,9,11,12,6,14,5,8,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step139567 : Forces 14 118 14 [1,3,0,0,7,9,11,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164929⟩, step164930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98546 : Forces 14 118 13 [1,3,0,0,7,9,11,12,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139567
  decide +kernel

theorem step98547 : Forces 14 118 13 [1,3,0,0,7,9,11,0,6,12,5,8,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step57550 : Forces 14 118 12 [1,3,0,0,7,9,11,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98544⟩, step98545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98546⟩, True.intro⟩, step98547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98548 : Forces 14 118 13 [1,3,0,0,7,9,0,11,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step98549 : Forces 14 118 13 [1,3,12,0,7,9,0,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98550 : Forces 14 118 13 [1,3,0,12,7,9,0,11,6,0,5,8,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839441c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step164932 : Forces 14 118 15 [1,3,0,0,7,9,12,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164933 : Forces 14 118 15 [1,3,14,0,7,9,12,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164934 : Forces 14 118 15 [1,3,0,14,7,9,12,11,6,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164935 : Forces 14 118 15 [1,3,0,0,7,9,12,11,6,14,5,8,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step139568 : Forces 14 118 14 [1,3,0,0,7,9,12,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164933⟩, step164934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98551 : Forces 14 118 13 [1,3,0,0,7,9,12,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139568
  decide +kernel

theorem step98552 : Forces 14 118 13 [1,3,0,0,7,9,0,11,6,12,5,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57551 : Forces 14 118 12 [1,3,0,0,7,9,0,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98549⟩, step98550⟩, True.intro⟩, True.intro⟩, step98551⟩, True.intro⟩, True.intro⟩, step98552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57552 : Forces 14 118 12 [1,3,0,0,7,9,0,0,6,11,5,8,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step31286 : Forces 14 118 11 [1,3,0,0,7,9,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step57547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57548⟩, step57549⟩, True.intro⟩, True.intro⟩, step57550⟩, step57551⟩, True.intro⟩, step57552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17131 : Forces 14 118 10 [1,3,0,0,7,9,0,0,6,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31286
  decide +kernel

theorem step57553 : Forces 14 118 12 [1,3,0,0,7,0,9,0,6,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57554 : Forces 14 118 12 [1,3,11,0,7,0,9,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98553 : Forces 14 118 13 [1,3,0,11,7,0,9,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98554 : Forces 14 118 13 [1,3,12,11,7,0,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98555 : Forces 14 118 13 [1,3,0,11,7,12,9,0,6,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step98556 : Forces 14 118 13 [1,3,0,11,7,0,9,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step98557 : Forces 14 118 13 [1,3,0,11,7,0,9,0,6,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step57555 : Forces 14 118 12 [1,3,0,11,7,0,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98554⟩, True.intro⟩, True.intro⟩, step98555⟩, True.intro⟩, step98556⟩, True.intro⟩, step98557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98558 : Forces 14 118 13 [1,3,0,0,7,11,9,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98559 : Forces 14 118 13 [1,3,12,0,7,11,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164936 : Forces 14 118 15 [1,3,0,12,7,11,9,0,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164937 : Forces 14 118 15 [1,3,14,12,7,11,9,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step164938 : Forces 14 118 15 [1,3,0,12,7,11,9,14,6,0,5,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step164939 : Forces 14 118 15 [1,3,0,12,7,11,9,0,6,14,5,8,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step139569 : Forces 14 118 14 [1,3,0,12,7,11,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164938⟩, True.intro⟩, step164939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98560 : Forces 14 118 13 [1,3,0,12,7,11,9,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139569
  decide +kernel

theorem step98561 : Forces 14 118 13 [1,3,0,0,7,11,9,12,6,0,5,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step98562 : Forces 14 118 13 [1,3,0,0,7,11,9,0,6,12,5,8,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step57556 : Forces 14 118 12 [1,3,0,0,7,11,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98559⟩, step98560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98561⟩, True.intro⟩, step98562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98563 : Forces 14 118 13 [1,3,0,0,7,0,9,11,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98564 : Forces 14 118 13 [1,3,12,0,7,0,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164940 : Forces 14 118 15 [1,3,0,12,7,0,9,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164941 : Forces 14 118 15 [1,3,14,12,7,0,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181918 : Forces 14 118 17 [1,3,0,12,7,14,9,11,6,0,5,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181919 : Forces 14 118 17 [1,3,16,12,7,14,9,11,6,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step181920 : Forces 14 118 17 [1,3,0,12,7,14,9,11,6,16,5,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step175607 : Forces 14 118 16 [1,3,0,12,7,14,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step181918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164942 : Forces 14 118 15 [1,3,0,12,7,14,9,11,6,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175607
  decide +kernel

theorem step164943 : Forces 14 118 15 [1,3,0,12,7,0,9,11,6,14,5,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step139570 : Forces 14 118 14 [1,3,0,12,7,0,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164941⟩, True.intro⟩, True.intro⟩, step164942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98565 : Forces 14 118 13 [1,3,0,12,7,0,9,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139570
  decide +kernel

theorem step98566 : Forces 14 118 13 [1,3,0,0,7,12,9,11,6,0,5,8,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step98567 : Forces 14 118 13 [1,3,0,0,7,0,9,11,6,12,5,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57557 : Forces 14 118 12 [1,3,0,0,7,0,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98564⟩, step98565⟩, True.intro⟩, step98566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57558 : Forces 14 118 12 [1,3,0,0,7,0,9,0,6,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31287 : Forces 14 118 11 [1,3,0,0,7,0,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step57553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57554⟩, step57555⟩, True.intro⟩, step57556⟩, True.intro⟩, step57557⟩, True.intro⟩, step57558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17132 : Forces 14 118 10 [1,3,0,0,7,0,9,0,6,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31287
  decide +kernel

theorem step17133 : Forces 14 118 10 [1,3,0,0,7,0,0,9,6,0,5,8,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step17134 : Forces 14 118 10 [1,3,0,0,7,0,0,0,6,9,5,8,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step8323 : Forces 14 118 9 [1,3,0,0,7,0,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step17128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17129⟩, step17130⟩, True.intro⟩, step17131⟩, step17132⟩, step17133⟩, True.intro⟩, step17134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3456 : Forces 14 118 8 [1,3,0,0,7,0,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step8316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8317⟩, step8318⟩, True.intro⟩, step8319⟩, step8320⟩, step8321⟩, True.intro⟩, step8322⟩, True.intro⟩, step8323⟩, True.intro⟩
  decide +kernel

end Pure14L118
