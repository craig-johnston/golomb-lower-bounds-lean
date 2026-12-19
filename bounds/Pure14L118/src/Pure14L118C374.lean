import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8148 : Forces 14 118 9 [1,3,0,0,6,0,0,0,7,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa990628f34518828c2),(2,p 0x366b166ca524aa688e628d24418820c2),(2,p 0xd9ac58a5289a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8149 : Forces 14 118 9 [1,3,8,0,6,0,0,0,7,0,5,0,2] [] Required := by
  refine priced 10001 [(227,p 0x1b358b366a925d54c931478c41862083102),(455,p 0x1b358b366a925d34c831468a41852082902),(227,p 0x1b358b365a9255344731468a41852082902),(455,p 0x1b358b2e52924d13c63142908),(681,p 0xd63089e318c)] ?_
  decide +kernel

theorem step8150 : Forces 14 118 9 [1,3,0,8,6,0,0,0,7,0,5,0,2] [] Required := by
  refine priced 9998 [(155,p 0x1b358b366a925d54c9314418834618830c2),(567,p 0x1b358b366a925d54c8314398834518828c2),(154,p 0x1b358b366a925d34c8314398834518828c2),(103,p 0x1b358b325a924d344731431882c518828c2)] ?_
  decide +kernel

theorem step8151 : Forces 14 118 9 [1,3,0,0,6,8,0,0,7,0,5,0,2] [] Required := by
  refine priced 10003 [(333,p 0x1b358b366a926d524e612728f34618830c2),(334,p 0x1b358b366a925d524e612728f34618830c2),(666,p 0x1b358b2e52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step16766 : Forces 14 118 10 [1,3,0,0,6,0,8,0,7,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30898 : Forces 14 118 11 [1,3,9,0,6,0,8,0,7,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30899 : Forces 14 118 11 [1,3,9,10,6,0,8,0,7,0,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30900 : Forces 14 118 11 [1,3,9,0,6,10,8,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x6cd62cd9aa497290712830941478e41862083102),(968,p 0x1b358b2e52924c841c2108),(484,p 0x6b18)] ?_
  decide +kernel

theorem step30901 : Forces 14 118 11 [1,3,9,0,6,0,8,10,7,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x6cd62cd9aa48b520528e4c931478c41852082902),(3,p 0x6cd62cb94a48f18c5162106)] ?_
  decide +kernel

theorem step30902 : Forces 14 118 11 [1,3,9,0,6,0,8,0,7,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30903 : Forces 14 118 11 [1,3,9,0,6,0,8,0,7,0,5,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step16767 : Forces 14 118 10 [1,3,9,0,6,0,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step30898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30899⟩, True.intro⟩, step30900⟩, True.intro⟩, step30901⟩, True.intro⟩, step30902⟩, True.intro⟩, step30903⟩, True.intro⟩
  decide +kernel

theorem step16768 : Forces 14 118 10 [1,3,0,9,6,0,8,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step16769 : Forces 14 118 10 [1,3,0,0,6,9,8,0,7,0,5,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16770 : Forces 14 118 10 [1,3,0,0,6,0,8,9,7,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step16771 : Forces 14 118 10 [1,3,0,0,6,0,8,0,7,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30904 : Forces 14 118 11 [1,3,0,0,6,0,8,0,7,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30905 : Forces 14 118 11 [1,3,10,0,6,0,8,0,7,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step30906 : Forces 14 118 11 [1,3,0,10,6,0,8,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step30907 : Forces 14 118 11 [1,3,0,0,6,10,8,0,7,0,5,9,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step30908 : Forces 14 118 11 [1,3,0,0,6,0,8,10,7,0,5,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(417,p 0xa52878c628b1c318818c2),(417,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step30909 : Forces 14 118 11 [1,3,0,0,6,0,8,0,7,10,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16772 : Forces 14 118 10 [1,3,0,0,6,0,8,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step30904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30905⟩, step30906⟩, True.intro⟩, step30907⟩, True.intro⟩, step30908⟩, True.intro⟩, step30909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8152 : Forces 14 118 9 [1,3,0,0,6,0,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step16766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16767⟩, step16768⟩, True.intro⟩, step16769⟩, True.intro⟩, step16770⟩, True.intro⟩, step16771⟩, True.intro⟩, step16772⟩, True.intro⟩
  decide +kernel

theorem step8153 : Forces 14 118 9 [1,3,0,0,6,0,0,8,7,0,5,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8154 : Forces 14 118 9 [1,3,0,0,6,0,0,0,7,8,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa990628f34518828c2),(2,p 0xd9ac58d628aa688e628d24418820c2),(2,p 0x6cd62c9a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16773 : Forces 14 118 10 [1,3,0,0,6,0,0,0,7,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step16774 : Forces 14 118 10 [1,3,9,0,6,0,0,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step16775 : Forces 14 118 10 [1,3,0,9,6,0,0,0,7,0,5,8,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step16776 : Forces 14 118 10 [1,3,0,0,6,9,0,0,7,0,5,8,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step57145 : Forces 14 118 12 [1,3,0,0,6,0,9,0,7,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57146 : Forces 14 118 12 [1,3,11,0,6,0,9,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98117 : Forces 14 118 13 [1,3,0,11,6,0,9,0,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98118 : Forces 14 118 13 [1,3,12,11,6,0,9,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98119 : Forces 14 118 13 [1,3,0,11,6,12,9,0,7,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step164649 : Forces 14 118 15 [1,3,0,11,6,0,9,12,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164650 : Forces 14 118 15 [1,3,14,11,6,0,9,12,7,0,5,8,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step181791 : Forces 14 118 17 [1,3,0,11,6,14,9,12,7,0,5,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181792 : Forces 14 118 17 [1,3,16,11,6,14,9,12,7,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181793 : Forces 14 118 17 [1,3,0,11,6,14,9,12,7,16,5,8,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step175323 : Forces 14 118 16 [1,3,0,11,6,14,9,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step181791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164651 : Forces 14 118 15 [1,3,0,11,6,14,9,12,7,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175323
  decide +kernel

theorem step164652 : Forces 14 118 15 [1,3,0,11,6,0,9,12,7,14,5,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139135 : Forces 14 118 14 [1,3,0,11,6,0,9,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164650⟩, True.intro⟩, True.intro⟩, step164651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98120 : Forces 14 118 13 [1,3,0,11,6,0,9,12,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139135
  decide +kernel

theorem step98121 : Forces 14 118 13 [1,3,0,11,6,0,9,0,7,12,5,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step57147 : Forces 14 118 12 [1,3,0,11,6,0,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98118⟩, True.intro⟩, True.intro⟩, step98119⟩, True.intro⟩, step98120⟩, True.intro⟩, step98121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98122 : Forces 14 118 13 [1,3,0,0,6,11,9,0,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98123 : Forces 14 118 13 [1,3,12,0,6,11,9,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98124 : Forces 14 118 13 [1,3,0,12,6,11,9,0,7,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step164653 : Forces 14 118 15 [1,3,0,0,6,11,9,12,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164654 : Forces 14 118 15 [1,3,14,0,6,11,9,12,7,0,5,8,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step164655 : Forces 14 118 15 [1,3,0,14,6,11,9,12,7,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step164656 : Forces 14 118 15 [1,3,0,0,6,11,9,12,7,14,5,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139136 : Forces 14 118 14 [1,3,0,0,6,11,9,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164654⟩, step164655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98125 : Forces 14 118 13 [1,3,0,0,6,11,9,12,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139136
  decide +kernel

theorem step98126 : Forces 14 118 13 [1,3,0,0,6,11,9,0,7,12,5,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step57148 : Forces 14 118 12 [1,3,0,0,6,11,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98123⟩, step98124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98125⟩, True.intro⟩, step98126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98127 : Forces 14 118 13 [1,3,0,0,6,0,9,11,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98128 : Forces 14 118 13 [1,3,12,0,6,0,9,11,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98129 : Forces 14 118 13 [1,3,0,12,6,0,9,11,7,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step98130 : Forces 14 118 13 [1,3,0,0,6,12,9,11,7,0,5,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step98131 : Forces 14 118 13 [1,3,0,0,6,0,9,11,7,12,5,8,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step57149 : Forces 14 118 12 [1,3,0,0,6,0,9,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98128⟩, step98129⟩, True.intro⟩, step98130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57150 : Forces 14 118 12 [1,3,0,0,6,0,9,0,7,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30910 : Forces 14 118 11 [1,3,0,0,6,0,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step57145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57146⟩, step57147⟩, True.intro⟩, step57148⟩, True.intro⟩, step57149⟩, True.intro⟩, step57150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16777 : Forces 14 118 10 [1,3,0,0,6,0,9,0,7,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30910
  decide +kernel

theorem step57151 : Forces 14 118 12 [1,3,0,0,6,0,0,9,7,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step57152 : Forces 14 118 12 [1,3,11,0,6,0,0,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57153 : Forces 14 118 12 [1,3,0,11,6,0,0,9,7,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x1b354916a4134c831439882c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step98132 : Forces 14 118 13 [1,3,0,0,6,11,0,9,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step98133 : Forces 14 118 13 [1,3,12,0,6,11,0,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98134 : Forces 14 118 13 [1,3,0,12,6,11,0,9,7,0,5,8,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839441c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step98135 : Forces 14 118 13 [1,3,0,0,6,11,12,9,7,0,5,8,2] [] Required := by
  refine priced 10006 [(556,p 0x366a92354816a39134618830c2),(1111,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step98136 : Forces 14 118 13 [1,3,0,0,6,11,0,9,7,12,5,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step57154 : Forces 14 118 12 [1,3,0,0,6,11,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98133⟩, step98134⟩, True.intro⟩, True.intro⟩, step98135⟩, True.intro⟩, True.intro⟩, step98136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98137 : Forces 14 118 13 [1,3,0,0,6,0,11,9,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98138 : Forces 14 118 13 [1,3,12,0,6,0,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164657 : Forces 14 118 15 [1,3,0,12,6,0,11,9,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164658 : Forces 14 118 15 [1,3,14,12,6,0,11,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step164659 : Forces 14 118 15 [1,3,0,12,6,14,11,9,7,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step164660 : Forces 14 118 15 [1,3,0,12,6,0,11,9,7,14,5,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step139137 : Forces 14 118 14 [1,3,0,12,6,0,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164658⟩, True.intro⟩, True.intro⟩, step164659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98139 : Forces 14 118 13 [1,3,0,12,6,0,11,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139137
  decide +kernel

theorem step98140 : Forces 14 118 13 [1,3,0,0,6,12,11,9,7,0,5,8,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step98141 : Forces 14 118 13 [1,3,0,0,6,0,11,9,7,12,5,8,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step57155 : Forces 14 118 12 [1,3,0,0,6,0,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98138⟩, step98139⟩, True.intro⟩, step98140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57156 : Forces 14 118 12 [1,3,0,0,6,0,0,9,7,11,5,8,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step30911 : Forces 14 118 11 [1,3,0,0,6,0,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step57151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57152⟩, step57153⟩, True.intro⟩, step57154⟩, step57155⟩, True.intro⟩, True.intro⟩, step57156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16778 : Forces 14 118 10 [1,3,0,0,6,0,0,9,7,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30911
  decide +kernel

theorem step16779 : Forces 14 118 10 [1,3,0,0,6,0,0,0,7,9,5,8,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step8155 : Forces 14 118 9 [1,3,0,0,6,0,0,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step16773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16774⟩, step16775⟩, True.intro⟩, step16776⟩, step16777⟩, step16778⟩, True.intro⟩, step16779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3423 : Forces 14 118 8 [1,3,0,0,6,0,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step8148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8149⟩, step8150⟩, True.intro⟩, step8151⟩, step8152⟩, step8153⟩, True.intro⟩, step8154⟩, True.intro⟩, step8155⟩, True.intro⟩
  decide +kernel

theorem step3424 : Forces 14 118 8 [1,3,0,0,6,0,0,0,0,7,5,0,2] [] Required := by
  refine priced 10002 [(420,p 0x366b16358a36baa990628f34518828c2),(279,p 0x366b16358a36baa890628f2c518828c2),(70,p 0x366b16358a2eba2890628d2c518828c2),(140,p 0x366b16358a2eaa2890628d2c418820c2),(490,p 0x366b16358a2a9a278e628b1c318818c2),(70,p 0x1b318b2279a318a1c318818c2)] ?_
  decide +kernel

end Pure14L118
