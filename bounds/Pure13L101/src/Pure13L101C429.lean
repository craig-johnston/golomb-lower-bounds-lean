import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28052 : Forces 13 101 9 [1,4,0,0,0,0,7,2,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step28053 : Forces 13 101 9 [1,4,8,0,0,0,7,2,0,6,0,3] [] Required := by
  refine priced 10000 [(769,p 0x64c5a8c96940a49c9a268a41852082902),(154,p 0x64c5a8a94940949c8a258841842082102),(308,p 0x64c5a8a94940949c89a48841842082102),(1077,p 0xc5ac6962108),(615,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step112727 : Forces 13 101 11 [1,4,0,8,0,0,7,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step112728 : Forces 13 101 11 [1,4,10,8,0,0,7,2,0,6,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step112729 : Forces 13 101 11 [1,4,0,8,10,0,7,2,0,6,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step112730 : Forces 13 101 11 [1,4,0,8,0,10,7,2,0,6,0,3] [] Required := by
  refine priced 10000 [(659,p 0x3262d464c4a0524e252622414834518828c2),(110,p 0x19316a2a525025272231482c418820c2),(440,p 0x19316a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step112731 : Forces 13 101 11 [1,4,0,8,0,0,7,2,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step180249 : Forces 13 101 12 [1,4,0,8,0,0,7,2,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180250 : Forces 13 101 12 [1,4,11,8,0,0,7,2,0,6,10,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step180251 : Forces 13 101 12 [1,4,0,8,11,0,7,2,0,6,10,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step268201 : Forces 13 101 13 [1,4,0,8,0,11,7,2,0,6,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268202 : Forces 13 101 13 [1,4,12,8,0,11,7,2,0,6,10,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step268203 : Forces 13 101 13 [1,4,0,8,12,11,7,2,0,6,10,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step268204 : Forces 13 101 13 [1,4,0,8,0,11,7,2,12,6,10,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step180252 : Forces 13 101 12 [1,4,0,8,0,11,7,2,0,6,10,3] [] Required := by
  refine splitGap ?_ step268201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268202⟩, True.intro⟩, step268203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180253 : Forces 13 101 12 [1,4,0,8,0,0,7,2,11,6,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step112732 : Forces 13 101 11 [1,4,0,8,0,0,7,2,0,6,10,3] [] Required := by
  refine splitGap ?_ step180249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180250⟩, True.intro⟩, step180251⟩, step180252⟩, True.intro⟩, True.intro⟩, step180253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60217 : Forces 13 101 10 [1,4,0,8,0,0,7,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112728⟩, True.intro⟩, step112729⟩, step112730⟩, True.intro⟩, True.intro⟩, step112731⟩, True.intro⟩, step112732⟩, True.intro⟩
  decide +kernel

theorem step28054 : Forces 13 101 9 [1,4,0,8,0,0,7,2,0,6,0,3] [] Required := by
  refine advance 6 8 ?_ step60217
  decide +kernel

theorem step112733 : Forces 13 101 11 [1,4,0,0,8,0,7,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180254 : Forces 13 101 12 [1,4,10,0,8,0,7,2,0,6,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step180255 : Forces 13 101 12 [1,4,10,11,8,0,7,2,0,6,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d464a4a0524e4483143988),(294,p 0x3262d454a4a0524e4483143988),(589,p 0x19316a2a5250292722398a)] ?_
  decide +kernel

theorem step180256 : Forces 13 101 12 [1,4,10,0,8,11,7,2,0,6,0,3] [] Required := by
  refine priced 25 [(4,p 0x64c5a8a94940949c58a41842082102),(1,p 0x64c5a8a94940949c2108)] ?_
  decide +kernel

theorem step180257 : Forces 13 101 12 [1,4,10,0,8,0,7,2,11,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step180258 : Forces 13 101 12 [1,4,10,0,8,0,7,2,0,6,11,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step112734 : Forces 13 101 11 [1,4,10,0,8,0,7,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step180254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180255⟩, True.intro⟩, step180256⟩, True.intro⟩, True.intro⟩, step180257⟩, True.intro⟩, step180258⟩, True.intro⟩
  decide +kernel

theorem step112735 : Forces 13 101 11 [1,4,0,10,8,0,7,2,0,6,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step112736 : Forces 13 101 11 [1,4,0,0,8,10,7,2,0,6,0,3] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a0624e29261292913c618830c2),(1053,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step112737 : Forces 13 101 11 [1,4,0,0,8,0,7,2,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180259 : Forces 13 101 12 [1,4,0,0,8,0,7,2,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180260 : Forces 13 101 12 [1,4,11,0,8,0,7,2,0,6,10,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180261 : Forces 13 101 12 [1,4,0,11,8,0,7,2,0,6,10,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step180262 : Forces 13 101 12 [1,4,0,0,8,11,7,2,0,6,10,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180263 : Forces 13 101 12 [1,4,0,0,8,0,7,2,11,6,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step112738 : Forces 13 101 11 [1,4,0,0,8,0,7,2,0,6,10,3] [] Required := by
  refine splitGap ?_ step180259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180260⟩, step180261⟩, True.intro⟩, step180262⟩, True.intro⟩, True.intro⟩, step180263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60218 : Forces 13 101 10 [1,4,0,0,8,0,7,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112734⟩, step112735⟩, True.intro⟩, step112736⟩, True.intro⟩, True.intro⟩, step112737⟩, True.intro⟩, step112738⟩, True.intro⟩
  decide +kernel

theorem step28055 : Forces 13 101 9 [1,4,0,0,8,0,7,2,0,6,0,3] [] Required := by
  refine advance 6 8 ?_ step60218
  decide +kernel

theorem step28056 : Forces 13 101 9 [1,4,0,0,0,8,7,2,0,6,0,3] [] Required := by
  refine priced 10002 [(383,p 0x64c5a8c98940b49c524c45134518828c2),(43,p 0x64c5a8c98940a49c524c44d2c418820c2),(595,p 0x3262d454a4a04a4e44d24418820c2),(766,p 0x19316a264a503491c318818c2),(766,p 0xb5ac2108)] ?_
  decide +kernel

theorem step28057 : Forces 13 101 9 [1,4,0,0,0,0,7,2,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step112739 : Forces 13 101 11 [1,4,0,0,0,0,7,2,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step112740 : Forces 13 101 11 [1,4,10,0,0,0,7,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step268205 : Forces 13 101 13 [1,4,0,10,0,0,7,2,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268206 : Forces 13 101 13 [1,4,12,10,0,0,7,2,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step357730 : Forces 13 101 14 [1,4,0,10,12,0,7,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357731 : Forces 13 101 14 [1,4,13,10,12,0,7,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step357732 : Forces 13 101 14 [1,4,0,10,12,13,7,2,0,6,8,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step357733 : Forces 13 101 14 [1,4,0,10,12,0,7,2,13,6,8,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step268207 : Forces 13 101 13 [1,4,0,10,12,0,7,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357731⟩, True.intro⟩, True.intro⟩, step357732⟩, True.intro⟩, True.intro⟩, step357733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357734 : Forces 13 101 14 [1,4,0,10,0,12,7,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357735 : Forces 13 101 14 [1,4,13,10,0,12,7,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step357736 : Forces 13 101 14 [1,4,0,10,13,12,7,2,0,6,8,3] [] Required := by
  refine priced 4999 [(357,p 0xc98940c49c524c2c518828c2),(1786,p 0x18c6)] ?_
  decide +kernel

theorem step357737 : Forces 13 101 14 [1,4,0,10,0,12,7,2,13,6,8,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step268208 : Forces 13 101 13 [1,4,0,10,0,12,7,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357735⟩, True.intro⟩, step357736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268209 : Forces 13 101 13 [1,4,0,10,0,0,7,2,12,6,8,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180264 : Forces 13 101 12 [1,4,0,10,0,0,7,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step268205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268206⟩, True.intro⟩, step268207⟩, step268208⟩, True.intro⟩, True.intro⟩, step268209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112741 : Forces 13 101 11 [1,4,0,10,0,0,7,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180264
  decide +kernel

theorem step268210 : Forces 13 101 13 [1,4,0,0,10,0,7,2,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268211 : Forces 13 101 13 [1,4,12,0,10,0,7,2,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step357738 : Forces 13 101 14 [1,4,0,12,10,0,7,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357739 : Forces 13 101 14 [1,4,13,12,10,0,7,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step357740 : Forces 13 101 14 [1,4,0,12,10,13,7,2,0,6,8,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step357741 : Forces 13 101 14 [1,4,0,12,10,0,7,2,13,6,8,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step268212 : Forces 13 101 13 [1,4,0,12,10,0,7,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357739⟩, True.intro⟩, True.intro⟩, step357740⟩, True.intro⟩, True.intro⟩, step357741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357742 : Forces 13 101 14 [1,4,0,0,10,12,7,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357743 : Forces 13 101 14 [1,4,13,0,10,12,7,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step357744 : Forces 13 101 14 [1,4,0,13,10,12,7,2,0,6,8,3] [] Required := by
  refine priced 4999 [(357,p 0xc98940c49c524c2c518828c2),(1786,p 0x18c6)] ?_
  decide +kernel

theorem step357745 : Forces 13 101 14 [1,4,0,0,10,12,7,2,13,6,8,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step268213 : Forces 13 101 13 [1,4,0,0,10,12,7,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357743⟩, step357744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268214 : Forces 13 101 13 [1,4,0,0,10,0,7,2,12,6,8,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180265 : Forces 13 101 12 [1,4,0,0,10,0,7,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step268210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268211⟩, step268212⟩, True.intro⟩, step268213⟩, True.intro⟩, True.intro⟩, step268214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112742 : Forces 13 101 11 [1,4,0,0,10,0,7,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180265
  decide +kernel

theorem step112743 : Forces 13 101 11 [1,4,0,0,0,10,7,2,0,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step112744 : Forces 13 101 11 [1,4,0,0,0,0,7,2,10,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step60219 : Forces 13 101 10 [1,4,0,0,0,0,7,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step112739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112740⟩, step112741⟩, step112742⟩, step112743⟩, True.intro⟩, True.intro⟩, step112744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28058 : Forces 13 101 9 [1,4,0,0,0,0,7,2,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step60219
  decide +kernel

theorem step12789 : Forces 13 101 8 [1,4,0,0,0,0,7,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step28052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28053⟩, step28054⟩, step28055⟩, step28056⟩, True.intro⟩, True.intro⟩, step28057⟩, True.intro⟩, step28058⟩, True.intro⟩
  decide +kernel

theorem step12790 : Forces 13 101 8 [1,4,0,0,0,0,0,2,7,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step28059 : Forces 13 101 9 [1,4,0,0,0,0,0,2,0,6,7,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step28060 : Forces 13 101 9 [1,4,8,0,0,0,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step60220 : Forces 13 101 10 [1,4,0,8,0,0,0,2,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60221 : Forces 13 101 10 [1,4,9,8,0,0,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step180266 : Forces 13 101 12 [1,4,0,8,9,0,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180267 : Forces 13 101 12 [1,4,11,8,9,0,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268215 : Forces 13 101 13 [1,4,0,8,9,11,0,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268216 : Forces 13 101 13 [1,4,12,8,9,11,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433881 : Forces 13 101 16 [1,4,0,8,9,11,12,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433882 : Forces 13 101 16 [1,4,15,8,9,11,12,2,0,6,7,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step433883 : Forces 13 101 16 [1,4,0,8,9,11,12,2,15,6,7,3] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step408236 : Forces 13 101 15 [1,4,0,8,9,11,12,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357746 : Forces 13 101 14 [1,4,0,8,9,11,12,2,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step408236
  decide +kernel

theorem step268217 : Forces 13 101 13 [1,4,0,8,9,11,12,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357746
  decide +kernel

theorem step268218 : Forces 13 101 13 [1,4,0,8,9,11,0,2,12,6,7,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step180268 : Forces 13 101 12 [1,4,0,8,9,11,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268217⟩, True.intro⟩, step268218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180269 : Forces 13 101 12 [1,4,0,8,9,0,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180270 : Forces 13 101 12 [1,4,0,8,9,0,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112745 : Forces 13 101 11 [1,4,0,8,9,0,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step180266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180267⟩, True.intro⟩, True.intro⟩, step180268⟩, step180269⟩, True.intro⟩, step180270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60222 : Forces 13 101 10 [1,4,0,8,9,0,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112745
  decide +kernel

theorem step180271 : Forces 13 101 12 [1,4,0,8,0,9,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180272 : Forces 13 101 12 [1,4,11,8,0,9,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268219 : Forces 13 101 13 [1,4,0,8,11,9,0,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268220 : Forces 13 101 13 [1,4,12,8,11,9,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433884 : Forces 13 101 16 [1,4,0,8,11,9,12,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433885 : Forces 13 101 16 [1,4,15,8,11,9,12,2,0,6,7,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433886 : Forces 13 101 16 [1,4,0,8,11,9,12,2,15,6,7,3] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step408237 : Forces 13 101 15 [1,4,0,8,11,9,12,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357747 : Forces 13 101 14 [1,4,0,8,11,9,12,2,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step408237
  decide +kernel

theorem step268221 : Forces 13 101 13 [1,4,0,8,11,9,12,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357747
  decide +kernel

theorem step268222 : Forces 13 101 13 [1,4,0,8,11,9,0,2,12,6,7,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step180273 : Forces 13 101 12 [1,4,0,8,11,9,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268221⟩, True.intro⟩, step268222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180274 : Forces 13 101 12 [1,4,0,8,0,9,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180275 : Forces 13 101 12 [1,4,0,8,0,9,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112746 : Forces 13 101 11 [1,4,0,8,0,9,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step180271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180272⟩, True.intro⟩, step180273⟩, True.intro⟩, step180274⟩, True.intro⟩, step180275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60223 : Forces 13 101 10 [1,4,0,8,0,9,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112746
  decide +kernel

theorem step268223 : Forces 13 101 13 [1,4,0,8,0,0,9,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268224 : Forces 13 101 13 [1,4,12,8,0,0,9,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step408238 : Forces 13 101 15 [1,4,0,8,12,0,9,2,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433887 : Forces 13 101 16 [1,4,14,8,12,0,9,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433888 : Forces 13 101 16 [1,4,14,8,12,15,9,2,0,6,7,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step433889 : Forces 13 101 16 [1,4,14,8,12,0,9,2,15,6,7,3] [] Required := by
  refine collision 0 5 6 11 39 ?_
  decide +kernel

theorem step408239 : Forces 13 101 15 [1,4,14,8,12,0,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433888⟩, True.intro⟩, True.intro⟩, step433889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433890 : Forces 13 101 16 [1,4,0,8,12,14,9,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433891 : Forces 13 101 16 [1,4,15,8,12,14,9,2,0,6,7,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step433892 : Forces 13 101 16 [1,4,0,8,12,14,9,2,15,6,7,3] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step408240 : Forces 13 101 15 [1,4,0,8,12,14,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408241 : Forces 13 101 15 [1,4,0,8,12,0,9,2,14,6,7,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357748 : Forces 13 101 14 [1,4,0,8,12,0,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step408238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408239⟩, True.intro⟩, True.intro⟩, step408240⟩, True.intro⟩, True.intro⟩, step408241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268225 : Forces 13 101 13 [1,4,0,8,12,0,9,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357748
  decide +kernel

theorem step408242 : Forces 13 101 15 [1,4,0,8,0,12,9,2,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408243 : Forces 13 101 15 [1,4,14,8,0,12,9,2,0,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x1529281a2948)] ?_
  decide +kernel

theorem step433893 : Forces 13 101 16 [1,4,0,8,14,12,9,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433894 : Forces 13 101 16 [1,4,15,8,14,12,9,2,0,6,7,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433895 : Forces 13 101 16 [1,4,0,8,14,12,9,2,15,6,7,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step408244 : Forces 13 101 15 [1,4,0,8,14,12,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408245 : Forces 13 101 15 [1,4,0,8,0,12,9,2,14,6,7,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357749 : Forces 13 101 14 [1,4,0,8,0,12,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step408242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408243⟩, True.intro⟩, step408244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268226 : Forces 13 101 13 [1,4,0,8,0,12,9,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357749
  decide +kernel

theorem step268227 : Forces 13 101 13 [1,4,0,8,0,0,9,2,12,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step180276 : Forces 13 101 12 [1,4,0,8,0,0,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268224⟩, True.intro⟩, step268225⟩, step268226⟩, True.intro⟩, True.intro⟩, step268227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112747 : Forces 13 101 11 [1,4,0,8,0,0,9,2,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step180276
  decide +kernel

theorem step60224 : Forces 13 101 10 [1,4,0,8,0,0,9,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112747
  decide +kernel

theorem step60225 : Forces 13 101 10 [1,4,0,8,0,0,0,2,9,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step28061 : Forces 13 101 9 [1,4,0,8,0,0,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step60220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60221⟩, True.intro⟩, step60222⟩, step60223⟩, step60224⟩, True.intro⟩, step60225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60226 : Forces 13 101 10 [1,4,0,0,8,0,0,2,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60227 : Forces 13 101 10 [1,4,9,0,8,0,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step180277 : Forces 13 101 12 [1,4,0,9,8,0,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180278 : Forces 13 101 12 [1,4,11,9,8,0,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268228 : Forces 13 101 13 [1,4,0,9,8,11,0,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268229 : Forces 13 101 13 [1,4,12,9,8,11,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433896 : Forces 13 101 16 [1,4,0,9,8,11,12,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433897 : Forces 13 101 16 [1,4,15,9,8,11,12,2,0,6,7,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step433898 : Forces 13 101 16 [1,4,0,9,8,11,12,2,15,6,7,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step408246 : Forces 13 101 15 [1,4,0,9,8,11,12,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357750 : Forces 13 101 14 [1,4,0,9,8,11,12,2,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step408246
  decide +kernel

theorem step268230 : Forces 13 101 13 [1,4,0,9,8,11,12,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357750
  decide +kernel

theorem step268231 : Forces 13 101 13 [1,4,0,9,8,11,0,2,12,6,7,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step180279 : Forces 13 101 12 [1,4,0,9,8,11,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268230⟩, True.intro⟩, step268231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180280 : Forces 13 101 12 [1,4,0,9,8,0,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180281 : Forces 13 101 12 [1,4,0,9,8,0,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112748 : Forces 13 101 11 [1,4,0,9,8,0,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step180277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180278⟩, True.intro⟩, True.intro⟩, step180279⟩, step180280⟩, True.intro⟩, step180281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60228 : Forces 13 101 10 [1,4,0,9,8,0,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112748
  decide +kernel

theorem step180282 : Forces 13 101 12 [1,4,0,0,8,9,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180283 : Forces 13 101 12 [1,4,11,0,8,9,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268232 : Forces 13 101 13 [1,4,0,11,8,9,0,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268233 : Forces 13 101 13 [1,4,12,11,8,9,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433899 : Forces 13 101 16 [1,4,0,11,8,9,12,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433900 : Forces 13 101 16 [1,4,15,11,8,9,12,2,0,6,7,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step433901 : Forces 13 101 16 [1,4,0,11,8,9,12,2,15,6,7,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step408247 : Forces 13 101 15 [1,4,0,11,8,9,12,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357751 : Forces 13 101 14 [1,4,0,11,8,9,12,2,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step408247
  decide +kernel

theorem step268234 : Forces 13 101 13 [1,4,0,11,8,9,12,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357751
  decide +kernel

theorem step268235 : Forces 13 101 13 [1,4,0,11,8,9,0,2,12,6,7,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step180284 : Forces 13 101 12 [1,4,0,11,8,9,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268234⟩, True.intro⟩, step268235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180285 : Forces 13 101 12 [1,4,0,0,8,9,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180286 : Forces 13 101 12 [1,4,0,0,8,9,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112749 : Forces 13 101 11 [1,4,0,0,8,9,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step180282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180283⟩, step180284⟩, True.intro⟩, True.intro⟩, step180285⟩, True.intro⟩, step180286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60229 : Forces 13 101 10 [1,4,0,0,8,9,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112749
  decide +kernel

theorem step268236 : Forces 13 101 13 [1,4,0,0,8,0,9,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268237 : Forces 13 101 13 [1,4,12,0,8,0,9,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step408248 : Forces 13 101 15 [1,4,0,12,8,0,9,2,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433902 : Forces 13 101 16 [1,4,14,12,8,0,9,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433903 : Forces 13 101 16 [1,4,14,12,8,15,9,2,0,6,7,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step433904 : Forces 13 101 16 [1,4,14,12,8,0,9,2,15,6,7,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step408249 : Forces 13 101 15 [1,4,14,12,8,0,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433903⟩, True.intro⟩, True.intro⟩, step433904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433905 : Forces 13 101 16 [1,4,0,12,8,14,9,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433906 : Forces 13 101 16 [1,4,15,12,8,14,9,2,0,6,7,3] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step433907 : Forces 13 101 16 [1,4,0,12,8,14,9,2,15,6,7,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step408250 : Forces 13 101 15 [1,4,0,12,8,14,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408251 : Forces 13 101 15 [1,4,0,12,8,0,9,2,14,6,7,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357752 : Forces 13 101 14 [1,4,0,12,8,0,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step408248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408249⟩, True.intro⟩, True.intro⟩, step408250⟩, True.intro⟩, True.intro⟩, step408251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268238 : Forces 13 101 13 [1,4,0,12,8,0,9,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357752
  decide +kernel

theorem step408252 : Forces 13 101 15 [1,4,0,0,8,12,9,2,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step433908 : Forces 13 101 16 [1,4,14,0,8,12,9,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step433909 : Forces 13 101 16 [1,4,14,15,8,12,9,2,0,6,7,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step433910 : Forces 13 101 16 [1,4,14,0,8,12,9,2,15,6,7,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step408253 : Forces 13 101 15 [1,4,14,0,8,12,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433911 : Forces 13 101 16 [1,4,0,14,8,12,9,2,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433912 : Forces 13 101 16 [1,4,15,14,8,12,9,2,0,6,7,3] [] Required := by
  refine collision 2 4 4 7 29 ?_
  decide +kernel

theorem step433913 : Forces 13 101 16 [1,4,0,14,8,12,9,2,15,6,7,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step408254 : Forces 13 101 15 [1,4,0,14,8,12,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step433911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408255 : Forces 13 101 15 [1,4,0,0,8,12,9,2,14,6,7,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357753 : Forces 13 101 14 [1,4,0,0,8,12,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step408252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408253⟩, step408254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268239 : Forces 13 101 13 [1,4,0,0,8,12,9,2,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step357753
  decide +kernel

theorem step268240 : Forces 13 101 13 [1,4,0,0,8,0,9,2,12,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step180287 : Forces 13 101 12 [1,4,0,0,8,0,9,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268237⟩, step268238⟩, True.intro⟩, step268239⟩, True.intro⟩, True.intro⟩, step268240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112750 : Forces 13 101 11 [1,4,0,0,8,0,9,2,0,6,7,3] [] Required := by
  refine advance 6 8 ?_ step180287
  decide +kernel

theorem step60230 : Forces 13 101 10 [1,4,0,0,8,0,9,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112750
  decide +kernel

theorem step60231 : Forces 13 101 10 [1,4,0,0,8,0,0,2,9,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step28062 : Forces 13 101 9 [1,4,0,0,8,0,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step60226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60227⟩, step60228⟩, True.intro⟩, step60229⟩, step60230⟩, True.intro⟩, step60231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60232 : Forces 13 101 10 [1,4,0,0,0,8,0,2,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60233 : Forces 13 101 10 [1,4,9,0,0,8,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step180288 : Forces 13 101 12 [1,4,0,9,0,8,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180289 : Forces 13 101 12 [1,4,11,9,0,8,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268241 : Forces 13 101 13 [1,4,0,9,11,8,0,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268242 : Forces 13 101 13 [1,4,12,9,11,8,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268243 : Forces 13 101 13 [1,4,0,9,11,8,12,2,0,6,7,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step268244 : Forces 13 101 13 [1,4,0,9,11,8,0,2,12,6,7,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step180290 : Forces 13 101 12 [1,4,0,9,11,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268243⟩, True.intro⟩, step268244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180291 : Forces 13 101 12 [1,4,0,9,0,8,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180292 : Forces 13 101 12 [1,4,0,9,0,8,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112751 : Forces 13 101 11 [1,4,0,9,0,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step180288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180289⟩, True.intro⟩, step180290⟩, True.intro⟩, step180291⟩, True.intro⟩, step180292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60234 : Forces 13 101 10 [1,4,0,9,0,8,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112751
  decide +kernel

theorem step180293 : Forces 13 101 12 [1,4,0,0,9,8,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180294 : Forces 13 101 12 [1,4,11,0,9,8,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268245 : Forces 13 101 13 [1,4,0,11,9,8,0,2,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268246 : Forces 13 101 13 [1,4,12,11,9,8,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268247 : Forces 13 101 13 [1,4,0,11,9,8,12,2,0,6,7,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step268248 : Forces 13 101 13 [1,4,0,11,9,8,0,2,12,6,7,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step180295 : Forces 13 101 12 [1,4,0,11,9,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step268245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268247⟩, True.intro⟩, step268248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180296 : Forces 13 101 12 [1,4,0,0,9,8,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180297 : Forces 13 101 12 [1,4,0,0,9,8,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112752 : Forces 13 101 11 [1,4,0,0,9,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step180293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180294⟩, step180295⟩, True.intro⟩, True.intro⟩, step180296⟩, True.intro⟩, step180297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60235 : Forces 13 101 10 [1,4,0,0,9,8,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step112752
  decide +kernel

theorem step60236 : Forces 13 101 10 [1,4,0,0,0,8,9,2,0,6,7,3] [] Required := by
  refine priced 9999 [(476,p 0xc98940a49c4a4c44d24418820c2),(2381,p 0x264a502c91c318818c2),(4762,p 0x162108)] ?_
  decide +kernel

theorem step60237 : Forces 13 101 10 [1,4,0,0,0,8,0,2,9,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28063 : Forces 13 101 9 [1,4,0,0,0,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step60232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60233⟩, step60234⟩, step60235⟩, True.intro⟩, step60236⟩, True.intro⟩, step60237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28064 : Forces 13 101 9 [1,4,0,0,0,0,8,2,0,6,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step28065 : Forces 13 101 9 [1,4,0,0,0,0,0,2,8,6,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step12791 : Forces 13 101 8 [1,4,0,0,0,0,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step28059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28060⟩, step28061⟩, step28062⟩, step28063⟩, step28064⟩, True.intro⟩, step28065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12792 : Forces 13 101 8 [1,4,0,0,0,0,0,2,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step28066 : Forces 13 101 9 [1,4,7,0,0,0,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step28067 : Forces 13 101 9 [1,4,7,8,0,0,0,2,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step112753 : Forces 13 101 11 [1,4,7,0,8,0,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112754 : Forces 13 101 11 [1,4,7,10,8,0,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step357754 : Forces 13 101 14 [1,4,7,0,8,10,0,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step357755 : Forces 13 101 14 [1,4,7,13,8,10,0,2,0,0,6,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a041ce)] ?_
  decide +kernel

theorem step357756 : Forces 13 101 14 [1,4,7,0,8,10,13,2,0,0,6,3] [] Required := by
  refine priced 2 [(1,p 0x154c94a02108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step357757 : Forces 13 101 14 [1,4,7,0,8,10,0,2,13,0,6,3] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520992730839468c41862082902),(1429,p 0x16a50839c2108),(714,p 0x14a50839c2108)] ?_
  decide +kernel

theorem step357758 : Forces 13 101 14 [1,4,7,0,8,10,0,2,0,13,6,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step268249 : Forces 13 101 13 [1,4,7,0,8,10,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357755⟩, True.intro⟩, True.intro⟩, step357756⟩, True.intro⟩, step357757⟩, step357758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180298 : Forces 13 101 12 [1,4,7,0,8,10,0,2,0,0,6,3] [] Required := by
  refine advance 0 3 ?_ step268249
  decide +kernel

theorem step112755 : Forces 13 101 11 [1,4,7,0,8,10,0,2,0,0,6,3] [] Required := by
  refine advance 1 3 ?_ step180298
  decide +kernel

theorem step112756 : Forces 13 101 11 [1,4,7,0,8,0,10,2,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112757 : Forces 13 101 11 [1,4,7,0,8,0,0,2,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step112758 : Forces 13 101 11 [1,4,7,0,8,0,0,2,0,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step60238 : Forces 13 101 10 [1,4,7,0,8,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112754⟩, True.intro⟩, step112755⟩, step112756⟩, True.intro⟩, step112757⟩, step112758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28068 : Forces 13 101 9 [1,4,7,0,8,0,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60238
  decide +kernel

theorem step112759 : Forces 13 101 11 [1,4,7,0,0,8,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step112760 : Forces 13 101 11 [1,4,7,10,0,8,0,2,0,0,6,3] [] Required := by
  refine priced 10004 [(556,p 0x1964c4a0992731118a40c51852882942),(1111,p 0x3299294111ce61a2948),(555,p 0x2e992940839c294a),(556,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step357759 : Forces 13 101 14 [1,4,7,0,10,8,0,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step357760 : Forces 13 101 14 [1,4,7,13,10,8,0,2,0,0,6,3] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939841ca),(834,p 0x65325282241cc)] ?_
  decide +kernel

theorem step357761 : Forces 13 101 14 [1,4,7,0,10,8,13,2,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0xca64a502c420c2104),(1,p 0x194c94a02908),(2,p 0x154c94a02108)] ?_
  decide +kernel

theorem step357762 : Forces 13 101 14 [1,4,7,0,10,8,0,2,13,0,6,3] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520992730839468c41862082902),(1429,p 0x16a50839c2108),(714,p 0x14a50839c2108)] ?_
  decide +kernel

theorem step408256 : Forces 13 101 15 [1,4,7,0,10,8,0,2,0,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433914 : Forces 13 101 16 [1,4,7,14,10,8,0,2,0,13,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433915 : Forces 13 101 16 [1,4,7,14,10,8,15,2,0,13,6,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step433916 : Forces 13 101 16 [1,4,7,14,10,8,0,2,15,13,6,3] [] Required := by
  refine collision 2 6 7 12 39 ?_
  decide +kernel

theorem step408257 : Forces 13 101 15 [1,4,7,14,10,8,0,2,0,13,6,3] [] Required := by
  refine splitGap ?_ step433914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433915⟩, True.intro⟩, step433916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408258 : Forces 13 101 15 [1,4,7,0,10,8,14,2,0,13,6,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step408259 : Forces 13 101 15 [1,4,7,0,10,8,0,2,14,13,6,3] [] Required := by
  refine priced 2 [(1,p 0x839c2108)] ?_
  decide +kernel

theorem step357763 : Forces 13 101 14 [1,4,7,0,10,8,0,2,0,13,6,3] [] Required := by
  refine splitGap ?_ step408256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408257⟩, True.intro⟩, True.intro⟩, step408258⟩, True.intro⟩, step408259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268250 : Forces 13 101 13 [1,4,7,0,10,8,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357760⟩, True.intro⟩, True.intro⟩, step357761⟩, True.intro⟩, step357762⟩, step357763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180299 : Forces 13 101 12 [1,4,7,0,10,8,0,2,0,0,6,3] [] Required := by
  refine advance 0 3 ?_ step268250
  decide +kernel

theorem step112761 : Forces 13 101 11 [1,4,7,0,10,8,0,2,0,0,6,3] [] Required := by
  refine advance 1 3 ?_ step180299
  decide +kernel

theorem step112762 : Forces 13 101 11 [1,4,7,0,0,8,10,2,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112763 : Forces 13 101 11 [1,4,7,0,0,8,0,2,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step112764 : Forces 13 101 11 [1,4,7,0,0,8,0,2,0,10,6,3] [] Required := by
  refine priced 10001 [(667,p 0xb94941120e61a58841842082102),(333,p 0x992941120e61a58841842082102),(1000,p 0x992940839c6962106),(2000,p 0x264a5020e71a2108)] ?_
  decide +kernel

theorem step60239 : Forces 13 101 10 [1,4,7,0,0,8,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112760⟩, step112761⟩, True.intro⟩, step112762⟩, True.intro⟩, step112763⟩, step112764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28069 : Forces 13 101 9 [1,4,7,0,0,8,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60239
  decide +kernel

theorem step28070 : Forces 13 101 9 [1,4,7,0,0,0,8,2,0,0,6,3] [] Required := by
  refine priced 10000 [(714,p 0x32a92940949c79658a41842082102),(1429,p 0x5c94a47962108),(2857,p 0x5494a47962108),(1429,p 0x152529162108),(1428,p 0x94a4294a)] ?_
  decide +kernel

theorem step28071 : Forces 13 101 9 [1,4,7,0,0,0,0,2,8,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0x3262923148269a268a41852082902),(555,p 0x3262923148269a268a41842082102),(556,p 0x226962108),(555,p 0x6962108)] ?_
  decide +kernel

theorem step28072 : Forces 13 101 9 [1,4,7,0,0,0,0,2,0,8,6,3] [] Required := by
  refine priced 10001 [(1667,p 0x1529282289a58841842082102),(1666,p 0x1325282269a2108)] ?_
  decide +kernel

theorem step12793 : Forces 13 101 8 [1,4,7,0,0,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step28066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28067⟩, step28068⟩, step28069⟩, step28070⟩, True.intro⟩, step28071⟩, step28072⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
