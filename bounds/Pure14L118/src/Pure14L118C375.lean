import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8156 : Forces 14 118 9 [1,3,0,0,6,0,0,0,0,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa990628f34518828c2),(2,p 0xdaaaa688e628d24418820c2),(2,p 0xaa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step8157 : Forces 14 118 9 [1,3,8,0,6,0,0,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step8158 : Forces 14 118 9 [1,3,0,8,6,0,0,0,0,0,5,7,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step8159 : Forces 14 118 9 [1,3,0,0,6,8,0,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step30912 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30913 : Forces 14 118 11 [1,3,10,0,6,0,8,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step30914 : Forces 14 118 11 [1,3,0,10,6,0,8,0,0,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x36daa4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step30915 : Forces 14 118 11 [1,3,0,0,6,10,8,0,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba6890838b1c318818c2),(3334,p 0x154c84202108)] ?_
  decide +kernel

theorem step57157 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step57158 : Forces 14 118 12 [1,3,11,0,6,0,8,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139138 : Forces 14 118 14 [1,3,0,11,6,0,8,10,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139139 : Forces 14 118 14 [1,3,13,11,6,0,8,10,0,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step139140 : Forces 14 118 14 [1,3,0,11,6,13,8,10,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step175324 : Forces 14 118 16 [1,3,0,11,6,0,8,10,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175325 : Forces 14 118 16 [1,3,15,11,6,0,8,10,13,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step175326 : Forces 14 118 16 [1,3,0,11,6,15,8,10,13,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step175327 : Forces 14 118 16 [1,3,0,11,6,0,8,10,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step164661 : Forces 14 118 15 [1,3,0,11,6,0,8,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175325⟩, True.intro⟩, True.intro⟩, step175326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139141 : Forces 14 118 14 [1,3,0,11,6,0,8,10,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164661
  decide +kernel

theorem step139142 : Forces 14 118 14 [1,3,0,11,6,0,8,10,0,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98142 : Forces 14 118 13 [1,3,0,11,6,0,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139139⟩, True.intro⟩, True.intro⟩, step139140⟩, True.intro⟩, True.intro⟩, step139141⟩, step139142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57159 : Forces 14 118 12 [1,3,0,11,6,0,8,10,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98142
  decide +kernel

theorem step57160 : Forces 14 118 12 [1,3,0,0,6,11,8,10,0,0,5,7,2] [] Required := by
  refine priced 10004 [(455,p 0x1b6cb4a0524e25261292912c518828c2),(454,p 0x6d5252812938d24318818c2),(1364,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step139143 : Forces 14 118 14 [1,3,0,0,6,0,8,10,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139144 : Forces 14 118 14 [1,3,13,0,6,0,8,10,11,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142908),(1,p 0x16a5063182908),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step175328 : Forces 14 118 16 [1,3,0,13,6,0,8,10,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175329 : Forces 14 118 16 [1,3,15,13,6,0,8,10,11,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step175330 : Forces 14 118 16 [1,3,0,13,6,15,8,10,11,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175331 : Forces 14 118 16 [1,3,0,13,6,0,8,10,11,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step164662 : Forces 14 118 15 [1,3,0,13,6,0,8,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175329⟩, True.intro⟩, True.intro⟩, step175330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139145 : Forces 14 118 14 [1,3,0,13,6,0,8,10,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164662
  decide +kernel

theorem step139146 : Forces 14 118 14 [1,3,0,0,6,13,8,10,11,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139147 : Forces 14 118 14 [1,3,0,0,6,0,8,10,11,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98143 : Forces 14 118 13 [1,3,0,0,6,0,8,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139144⟩, step139145⟩, True.intro⟩, step139146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57161 : Forces 14 118 12 [1,3,0,0,6,0,8,10,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98143
  decide +kernel

theorem step57162 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,11,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step30916 : Forces 14 118 11 [1,3,0,0,6,0,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57158⟩, step57159⟩, True.intro⟩, step57160⟩, True.intro⟩, True.intro⟩, step57161⟩, step57162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57163 : Forces 14 118 12 [1,3,0,0,6,0,8,0,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57164 : Forces 14 118 12 [1,3,11,0,6,0,8,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57165 : Forces 14 118 12 [1,3,0,11,6,0,8,0,10,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2),(1,p 0x8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step139148 : Forces 14 118 14 [1,3,0,0,6,11,8,0,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139149 : Forces 14 118 14 [1,3,13,0,6,11,8,0,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step139150 : Forces 14 118 14 [1,3,0,13,6,11,8,0,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step139151 : Forces 14 118 14 [1,3,0,0,6,11,8,13,10,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x16a50b1c318818c2),(3334,p 0xa5282108)] ?_
  decide +kernel

theorem step139152 : Forces 14 118 14 [1,3,0,0,6,11,8,0,10,13,5,7,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step98144 : Forces 14 118 13 [1,3,0,0,6,11,8,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139149⟩, step139150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139151⟩, True.intro⟩, step139152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57166 : Forces 14 118 12 [1,3,0,0,6,11,8,0,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98144
  decide +kernel

theorem step139153 : Forces 14 118 14 [1,3,0,0,6,0,8,11,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139154 : Forces 14 118 14 [1,3,13,0,6,0,8,11,10,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142908),(1,p 0x16a5063182908),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step139155 : Forces 14 118 14 [1,3,0,13,6,0,8,11,10,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139156 : Forces 14 118 14 [1,3,0,0,6,13,8,11,10,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139157 : Forces 14 118 14 [1,3,0,0,6,0,8,11,10,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step98145 : Forces 14 118 13 [1,3,0,0,6,0,8,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139154⟩, step139155⟩, True.intro⟩, step139156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57167 : Forces 14 118 12 [1,3,0,0,6,0,8,11,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98145
  decide +kernel

theorem step57168 : Forces 14 118 12 [1,3,0,0,6,0,8,0,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30917 : Forces 14 118 11 [1,3,0,0,6,0,8,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57164⟩, step57165⟩, True.intro⟩, step57166⟩, True.intro⟩, step57167⟩, True.intro⟩, step57168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30918 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,10,5,7,2] [] Required := by
  refine priced 10000 [(476,p 0x1b5ca41c890628f2c518828c2),(1429,p 0x154c841c78e628b1c318818c2),(476,p 0x55121070c630b1c318818c2)] ?_
  decide +kernel

theorem step16780 : Forces 14 118 10 [1,3,0,0,6,0,8,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step30912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30913⟩, step30914⟩, True.intro⟩, step30915⟩, True.intro⟩, step30916⟩, step30917⟩, step30918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8160 : Forces 14 118 9 [1,3,0,0,6,0,8,0,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16780
  decide +kernel

theorem step30919 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step30920 : Forces 14 118 11 [1,3,10,0,6,0,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57169 : Forces 14 118 12 [1,3,0,10,6,0,0,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step57170 : Forces 14 118 12 [1,3,11,10,6,0,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57171 : Forces 14 118 12 [1,3,0,10,6,11,0,8,0,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step139158 : Forces 14 118 14 [1,3,0,10,6,0,11,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139159 : Forces 14 118 14 [1,3,13,10,6,0,11,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step139160 : Forces 14 118 14 [1,3,0,10,6,13,11,8,0,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step175332 : Forces 14 118 16 [1,3,0,10,6,0,11,8,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175333 : Forces 14 118 16 [1,3,15,10,6,0,11,8,13,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step175334 : Forces 14 118 16 [1,3,0,10,6,15,11,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175335 : Forces 14 118 16 [1,3,0,10,6,0,11,8,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step164663 : Forces 14 118 15 [1,3,0,10,6,0,11,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175333⟩, True.intro⟩, True.intro⟩, step175334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139161 : Forces 14 118 14 [1,3,0,10,6,0,11,8,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164663
  decide +kernel

theorem step139162 : Forces 14 118 14 [1,3,0,10,6,0,11,8,0,13,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step98146 : Forces 14 118 13 [1,3,0,10,6,0,11,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139159⟩, True.intro⟩, True.intro⟩, step139160⟩, True.intro⟩, True.intro⟩, step139161⟩, step139162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57172 : Forces 14 118 12 [1,3,0,10,6,0,11,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98146
  decide +kernel

theorem step57173 : Forces 14 118 12 [1,3,0,10,6,0,0,8,11,0,5,7,2] [] Required := by
  refine priced 9999 [(952,p 0x1b354916a41344831439882c518828c2),(477,p 0xa52889a318a1c318818c2),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step57174 : Forces 14 118 12 [1,3,0,10,6,0,0,8,0,11,5,7,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step30921 : Forces 14 118 11 [1,3,0,10,6,0,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57170⟩, True.intro⟩, True.intro⟩, step57171⟩, step57172⟩, True.intro⟩, step57173⟩, step57174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57175 : Forces 14 118 12 [1,3,0,0,6,10,0,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step57176 : Forces 14 118 12 [1,3,11,0,6,10,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57177 : Forces 14 118 12 [1,3,0,11,6,10,0,8,0,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step57178 : Forces 14 118 12 [1,3,0,0,6,10,11,8,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step139163 : Forces 14 118 14 [1,3,0,0,6,10,0,8,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139164 : Forces 14 118 14 [1,3,13,0,6,10,0,8,11,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step139165 : Forces 14 118 14 [1,3,0,13,6,10,0,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139166 : Forces 14 118 14 [1,3,0,0,6,10,13,8,11,0,5,7,2] [] Required := by
  refine priced 10006 [(556,p 0x366a92354816a39134618830c2),(1111,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step139167 : Forces 14 118 14 [1,3,0,0,6,10,0,8,11,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step98147 : Forces 14 118 13 [1,3,0,0,6,10,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139164⟩, step139165⟩, True.intro⟩, True.intro⟩, step139166⟩, True.intro⟩, True.intro⟩, step139167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57179 : Forces 14 118 12 [1,3,0,0,6,10,0,8,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98147
  decide +kernel

theorem step57180 : Forces 14 118 12 [1,3,0,0,6,10,0,8,0,11,5,7,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30922 : Forces 14 118 11 [1,3,0,0,6,10,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57176⟩, step57177⟩, True.intro⟩, True.intro⟩, step57178⟩, True.intro⟩, step57179⟩, step57180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57181 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step57182 : Forces 14 118 12 [1,3,11,0,6,0,10,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139168 : Forces 14 118 14 [1,3,0,11,6,0,10,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139169 : Forces 14 118 14 [1,3,13,11,6,0,10,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step139170 : Forces 14 118 14 [1,3,0,11,6,13,10,8,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step175336 : Forces 14 118 16 [1,3,0,11,6,0,10,8,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175337 : Forces 14 118 16 [1,3,15,11,6,0,10,8,13,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step175338 : Forces 14 118 16 [1,3,0,11,6,15,10,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175339 : Forces 14 118 16 [1,3,0,11,6,0,10,8,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step164664 : Forces 14 118 15 [1,3,0,11,6,0,10,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175337⟩, True.intro⟩, True.intro⟩, step175338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139171 : Forces 14 118 14 [1,3,0,11,6,0,10,8,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164664
  decide +kernel

theorem step139172 : Forces 14 118 14 [1,3,0,11,6,0,10,8,0,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98148 : Forces 14 118 13 [1,3,0,11,6,0,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139169⟩, True.intro⟩, True.intro⟩, step139170⟩, True.intro⟩, True.intro⟩, step139171⟩, step139172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57183 : Forces 14 118 12 [1,3,0,11,6,0,10,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98148
  decide +kernel

theorem step57184 : Forces 14 118 12 [1,3,0,0,6,11,10,8,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(1667,p 0x174c94a02908)] ?_
  decide +kernel

theorem step139173 : Forces 14 118 14 [1,3,0,0,6,0,10,8,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139174 : Forces 14 118 14 [1,3,13,0,6,0,10,8,11,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142908),(1,p 0x16a5063182908),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step139175 : Forces 14 118 14 [1,3,0,13,6,0,10,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139176 : Forces 14 118 14 [1,3,0,0,6,13,10,8,11,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139177 : Forces 14 118 14 [1,3,0,0,6,0,10,8,11,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98149 : Forces 14 118 13 [1,3,0,0,6,0,10,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139174⟩, step139175⟩, True.intro⟩, step139176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57185 : Forces 14 118 12 [1,3,0,0,6,0,10,8,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98149
  decide +kernel

theorem step57186 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,11,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step30923 : Forces 14 118 11 [1,3,0,0,6,0,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57182⟩, step57183⟩, True.intro⟩, step57184⟩, True.intro⟩, True.intro⟩, step57185⟩, step57186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57187 : Forces 14 118 12 [1,3,0,0,6,0,0,8,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step57188 : Forces 14 118 12 [1,3,11,0,6,0,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57189 : Forces 14 118 12 [1,3,0,11,6,0,0,8,10,0,5,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a4134c831439882c518828c2),(834,p 0xb52889a318a1c318818c2),(833,p 0x1e318c)] ?_
  decide +kernel

theorem step139178 : Forces 14 118 14 [1,3,0,0,6,11,0,8,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139179 : Forces 14 118 14 [1,3,13,0,6,11,0,8,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step175340 : Forces 14 118 16 [1,3,0,13,6,11,0,8,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175341 : Forces 14 118 16 [1,3,15,13,6,11,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181794 : Forces 14 118 17 [1,3,0,13,6,11,15,8,10,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181795 : Forces 14 118 17 [1,3,16,13,6,11,15,8,10,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step181796 : Forces 14 118 17 [1,3,0,13,6,11,15,8,10,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175342 : Forces 14 118 16 [1,3,0,13,6,11,15,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step181794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175343 : Forces 14 118 16 [1,3,0,13,6,11,0,8,10,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step164665 : Forces 14 118 15 [1,3,0,13,6,11,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175342⟩, True.intro⟩, True.intro⟩, step175343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139180 : Forces 14 118 14 [1,3,0,13,6,11,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164665
  decide +kernel

theorem step139181 : Forces 14 118 14 [1,3,0,0,6,11,13,8,10,0,5,7,2] [] Required := by
  refine priced 9997 [(526,p 0x366a92354814a38f34518828c2),(1579,p 0x16a50b1c318818c2),(1053,p 0x2108)] ?_
  decide +kernel

theorem step139182 : Forces 14 118 14 [1,3,0,0,6,11,0,8,10,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98150 : Forces 14 118 13 [1,3,0,0,6,11,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139179⟩, step139180⟩, True.intro⟩, True.intro⟩, step139181⟩, True.intro⟩, True.intro⟩, step139182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57190 : Forces 14 118 12 [1,3,0,0,6,11,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98150
  decide +kernel

theorem step57191 : Forces 14 118 12 [1,3,0,0,6,0,11,8,10,0,5,7,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40a51c992628f2c518828c2),(1905,p 0xb52868c628b1c318818c2),(1429,p 0x63182108)] ?_
  decide +kernel

theorem step57192 : Forces 14 118 12 [1,3,0,0,6,0,0,8,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step30924 : Forces 14 118 11 [1,3,0,0,6,0,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57188⟩, step57189⟩, True.intro⟩, step57190⟩, step57191⟩, True.intro⟩, True.intro⟩, step57192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30925 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,10,5,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1b2d282a890628f2c518828c2),(834,p 0x29292278c628b1c318818c2)] ?_
  decide +kernel

theorem step16781 : Forces 14 118 10 [1,3,0,0,6,0,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step30919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30920⟩, step30921⟩, True.intro⟩, step30922⟩, step30923⟩, True.intro⟩, step30924⟩, step30925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8161 : Forces 14 118 9 [1,3,0,0,6,0,0,8,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16781
  decide +kernel

theorem step30926 : Forces 14 118 11 [1,3,0,0,6,0,0,0,8,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step30927 : Forces 14 118 11 [1,3,10,0,6,0,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step30928 : Forces 14 118 11 [1,3,0,10,6,0,0,0,8,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x366a925d34c831439882c518828c2),(1,p 0x113c631818c6)] ?_
  decide +kernel

theorem step57193 : Forces 14 118 12 [1,3,0,0,6,10,0,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step57194 : Forces 14 118 12 [1,3,11,0,6,10,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57195 : Forces 14 118 12 [1,3,0,11,6,10,0,0,8,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730739439c834518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step139183 : Forces 14 118 14 [1,3,0,0,6,10,11,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139184 : Forces 14 118 14 [1,3,13,0,6,10,11,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step175344 : Forces 14 118 16 [1,3,0,13,6,10,11,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175345 : Forces 14 118 16 [1,3,15,13,6,10,11,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step185347 : Forces 14 118 18 [1,3,0,13,6,10,11,15,8,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185348 : Forces 14 118 18 [1,3,17,13,6,10,11,15,8,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 34 ?_
  decide +kernel

theorem step185349 : Forces 14 118 18 [1,3,0,13,6,10,11,15,8,17,5,7,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step181797 : Forces 14 118 17 [1,3,0,13,6,10,11,15,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step185347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175346 : Forces 14 118 16 [1,3,0,13,6,10,11,15,8,0,5,7,2] [] Required := by
  refine advance 4 6 ?_ step181797
  decide +kernel

theorem step175347 : Forces 14 118 16 [1,3,0,13,6,10,11,0,8,15,5,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step164666 : Forces 14 118 15 [1,3,0,13,6,10,11,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175346⟩, True.intro⟩, step175347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139185 : Forces 14 118 14 [1,3,0,13,6,10,11,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164666
  decide +kernel

theorem step139186 : Forces 14 118 14 [1,3,0,0,6,10,11,13,8,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139187 : Forces 14 118 14 [1,3,0,0,6,10,11,0,8,13,5,7,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step98151 : Forces 14 118 13 [1,3,0,0,6,10,11,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139184⟩, step139185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139186⟩, True.intro⟩, step139187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57196 : Forces 14 118 12 [1,3,0,0,6,10,11,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98151
  decide +kernel

theorem step139188 : Forces 14 118 14 [1,3,0,0,6,10,0,11,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139189 : Forces 14 118 14 [1,3,13,0,6,10,0,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step139190 : Forces 14 118 14 [1,3,0,13,6,10,0,11,8,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step175348 : Forces 14 118 16 [1,3,0,0,6,10,13,11,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175349 : Forces 14 118 16 [1,3,15,0,6,10,13,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step185350 : Forces 14 118 18 [1,3,0,15,6,10,13,11,8,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185351 : Forces 14 118 18 [1,3,17,15,6,10,13,11,8,0,5,7,2] [] Required := by
  refine collision 2 4 6 9 32 ?_
  decide +kernel

theorem step185352 : Forces 14 118 18 [1,3,0,15,6,10,13,11,8,17,5,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step181798 : Forces 14 118 17 [1,3,0,15,6,10,13,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step185350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175350 : Forces 14 118 16 [1,3,0,15,6,10,13,11,8,0,5,7,2] [] Required := by
  refine advance 4 6 ?_ step181798
  decide +kernel

theorem step175351 : Forces 14 118 16 [1,3,0,0,6,10,13,11,8,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step164667 : Forces 14 118 15 [1,3,0,0,6,10,13,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175349⟩, step175350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139191 : Forces 14 118 14 [1,3,0,0,6,10,13,11,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164667
  decide +kernel

theorem step139192 : Forces 14 118 14 [1,3,0,0,6,10,0,11,8,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step98152 : Forces 14 118 13 [1,3,0,0,6,10,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139189⟩, step139190⟩, True.intro⟩, True.intro⟩, step139191⟩, True.intro⟩, True.intro⟩, step139192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57197 : Forces 14 118 12 [1,3,0,0,6,10,0,11,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98152
  decide +kernel

theorem step57198 : Forces 14 118 12 [1,3,0,0,6,10,0,0,8,11,5,7,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30929 : Forces 14 118 11 [1,3,0,0,6,10,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57194⟩, step57195⟩, True.intro⟩, True.intro⟩, step57196⟩, step57197⟩, True.intro⟩, step57198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57199 : Forces 14 118 12 [1,3,0,0,6,0,10,0,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57200 : Forces 14 118 12 [1,3,11,0,6,0,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57201 : Forces 14 118 12 [1,3,0,11,6,0,10,0,8,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2),(1,p 0x8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step139193 : Forces 14 118 14 [1,3,0,0,6,11,10,0,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139194 : Forces 14 118 14 [1,3,13,0,6,11,10,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step175352 : Forces 14 118 16 [1,3,0,13,6,11,10,0,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175353 : Forces 14 118 16 [1,3,15,13,6,11,10,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step181799 : Forces 14 118 17 [1,3,0,13,6,11,10,15,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181800 : Forces 14 118 17 [1,3,16,13,6,11,10,15,8,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step181801 : Forces 14 118 17 [1,3,0,13,6,11,10,15,8,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175354 : Forces 14 118 16 [1,3,0,13,6,11,10,15,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175355 : Forces 14 118 16 [1,3,0,13,6,11,10,0,8,15,5,7,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step164668 : Forces 14 118 15 [1,3,0,13,6,11,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175354⟩, True.intro⟩, step175355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139195 : Forces 14 118 14 [1,3,0,13,6,11,10,0,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164668
  decide +kernel

theorem step139196 : Forces 14 118 14 [1,3,0,0,6,11,10,13,8,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139197 : Forces 14 118 14 [1,3,0,0,6,11,10,0,8,13,5,7,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step98153 : Forces 14 118 13 [1,3,0,0,6,11,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139194⟩, step139195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139196⟩, True.intro⟩, step139197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57202 : Forces 14 118 12 [1,3,0,0,6,11,10,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98153
  decide +kernel

theorem step139198 : Forces 14 118 14 [1,3,0,0,6,0,10,11,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139199 : Forces 14 118 14 [1,3,13,0,6,0,10,11,8,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142908),(1,p 0x16a5063182908),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step139200 : Forces 14 118 14 [1,3,0,13,6,0,10,11,8,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139201 : Forces 14 118 14 [1,3,0,0,6,13,10,11,8,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139202 : Forces 14 118 14 [1,3,0,0,6,0,10,11,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step98154 : Forces 14 118 13 [1,3,0,0,6,0,10,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139199⟩, step139200⟩, True.intro⟩, step139201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57203 : Forces 14 118 12 [1,3,0,0,6,0,10,11,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98154
  decide +kernel

theorem step57204 : Forces 14 118 12 [1,3,0,0,6,0,10,0,8,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30930 : Forces 14 118 11 [1,3,0,0,6,0,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57200⟩, step57201⟩, True.intro⟩, step57202⟩, True.intro⟩, step57203⟩, True.intro⟩, step57204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57205 : Forces 14 118 12 [1,3,0,0,6,0,0,10,8,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step57206 : Forces 14 118 12 [1,3,11,0,6,0,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57207 : Forces 14 118 12 [1,3,0,11,6,0,0,10,8,0,5,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a4134c831439882c518828c2),(834,p 0xb52889a318a1c318818c2),(833,p 0x1e318c)] ?_
  decide +kernel

theorem step139203 : Forces 14 118 14 [1,3,0,0,6,11,0,10,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139204 : Forces 14 118 14 [1,3,13,0,6,11,0,10,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step175356 : Forces 14 118 16 [1,3,0,13,6,11,0,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175357 : Forces 14 118 16 [1,3,15,13,6,11,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181802 : Forces 14 118 17 [1,3,0,13,6,11,15,10,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181803 : Forces 14 118 17 [1,3,16,13,6,11,15,10,8,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step181804 : Forces 14 118 17 [1,3,0,13,6,11,15,10,8,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175358 : Forces 14 118 16 [1,3,0,13,6,11,15,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175359 : Forces 14 118 16 [1,3,0,13,6,11,0,10,8,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step164669 : Forces 14 118 15 [1,3,0,13,6,11,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175358⟩, True.intro⟩, True.intro⟩, step175359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139205 : Forces 14 118 14 [1,3,0,13,6,11,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164669
  decide +kernel

theorem step175360 : Forces 14 118 16 [1,3,0,0,6,11,13,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175361 : Forces 14 118 16 [1,3,15,0,6,11,13,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181805 : Forces 14 118 17 [1,3,0,15,6,11,13,10,8,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181806 : Forces 14 118 17 [1,3,16,15,6,11,13,10,8,0,5,7,2] [] Required := by
  refine collision 2 4 6 9 31 ?_
  decide +kernel

theorem step181807 : Forces 14 118 17 [1,3,0,15,6,11,13,10,8,16,5,7,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step175362 : Forces 14 118 16 [1,3,0,15,6,11,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step181805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175363 : Forces 14 118 16 [1,3,0,0,6,11,13,10,8,15,5,7,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step164670 : Forces 14 118 15 [1,3,0,0,6,11,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175361⟩, step175362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139206 : Forces 14 118 14 [1,3,0,0,6,11,13,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164670
  decide +kernel

theorem step139207 : Forces 14 118 14 [1,3,0,0,6,11,0,10,8,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98155 : Forces 14 118 13 [1,3,0,0,6,11,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139204⟩, step139205⟩, True.intro⟩, True.intro⟩, step139206⟩, True.intro⟩, True.intro⟩, step139207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57208 : Forces 14 118 12 [1,3,0,0,6,11,0,10,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98155
  decide +kernel

theorem step139208 : Forces 14 118 14 [1,3,0,0,6,0,11,10,8,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139209 : Forces 14 118 14 [1,3,13,0,6,0,11,10,8,0,5,7,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142908),(1,p 0x16a5063182908),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step175364 : Forces 14 118 16 [1,3,0,13,6,0,11,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175365 : Forces 14 118 16 [1,3,15,13,6,0,11,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step175366 : Forces 14 118 16 [1,3,0,13,6,15,11,10,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175367 : Forces 14 118 16 [1,3,0,13,6,0,11,10,8,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step164671 : Forces 14 118 15 [1,3,0,13,6,0,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175365⟩, True.intro⟩, True.intro⟩, step175366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139210 : Forces 14 118 14 [1,3,0,13,6,0,11,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164671
  decide +kernel

theorem step175368 : Forces 14 118 16 [1,3,0,0,6,13,11,10,8,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175369 : Forces 14 118 16 [1,3,15,0,6,13,11,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step175370 : Forces 14 118 16 [1,3,0,15,6,13,11,10,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step175371 : Forces 14 118 16 [1,3,0,0,6,13,11,10,8,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step164672 : Forces 14 118 15 [1,3,0,0,6,13,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step175368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175369⟩, step175370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139211 : Forces 14 118 14 [1,3,0,0,6,13,11,10,8,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164672
  decide +kernel

theorem step139212 : Forces 14 118 14 [1,3,0,0,6,0,11,10,8,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98156 : Forces 14 118 13 [1,3,0,0,6,0,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step139208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139209⟩, step139210⟩, True.intro⟩, step139211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57209 : Forces 14 118 12 [1,3,0,0,6,0,11,10,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98156
  decide +kernel

theorem step57210 : Forces 14 118 12 [1,3,0,0,6,0,0,10,8,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step30931 : Forces 14 118 11 [1,3,0,0,6,0,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step57205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57206⟩, step57207⟩, True.intro⟩, step57208⟩, step57209⟩, True.intro⟩, True.intro⟩, step57210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30932 : Forces 14 118 11 [1,3,0,0,6,0,0,0,8,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step16782 : Forces 14 118 10 [1,3,0,0,6,0,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step30926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30927⟩, step30928⟩, True.intro⟩, step30929⟩, step30930⟩, step30931⟩, True.intro⟩, step30932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8162 : Forces 14 118 9 [1,3,0,0,6,0,0,0,8,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16782
  decide +kernel

theorem step8163 : Forces 14 118 9 [1,3,0,0,6,0,0,0,0,8,5,7,2] [] Required := by
  refine priced 33 [(3,p 0x36baa890628f2c518828c2),(1,p 0x269a278c628b1c318818c2),(1,p 0x268a278c62891c318818c2)] ?_
  decide +kernel

theorem step3425 : Forces 14 118 8 [1,3,0,0,6,0,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step8156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8157⟩, step8158⟩, True.intro⟩, step8159⟩, step8160⟩, step8161⟩, step8162⟩, step8163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3426 : Forces 14 118 8 [1,3,0,0,0,6,0,0,0,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6baa49cc44f34518828c2),(2,p 0x6cd62cdaaaa641cc3cd24418820c2),(2,p 0x6cd62caa69a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3427 : Forces 14 118 8 [1,3,7,0,0,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 10004 [(556,p 0x366b166db5d524e62278c41862083102),(277,p 0x366b165d74d120e61a48841842082102),(556,p 0xd9ac5975534473986922106),(555,p 0x366b165d34d11ce61a2108)] ?_
  decide +kernel

end Pure14L118
