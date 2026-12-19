import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31304 : Forces 13 101 9 [1,0,0,0,7,0,4,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step121453 : Forces 13 101 11 [1,8,0,0,7,0,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step193727 : Forces 13 101 12 [1,8,10,0,7,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193728 : Forces 13 101 12 [1,8,10,11,7,0,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step193729 : Forces 13 101 12 [1,8,10,0,7,11,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step282345 : Forces 13 101 13 [1,8,10,0,7,0,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step282346 : Forces 13 101 13 [1,8,10,12,7,0,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282347 : Forces 13 101 13 [1,8,10,0,7,12,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282348 : Forces 13 101 13 [1,8,10,0,7,0,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193730 : Forces 13 101 12 [1,8,10,0,7,0,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282346⟩, True.intro⟩, step282347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193731 : Forces 13 101 12 [1,8,10,0,7,0,4,0,6,11,2,3] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step121454 : Forces 13 101 11 [1,8,10,0,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193728⟩, True.intro⟩, step193729⟩, True.intro⟩, step193730⟩, True.intro⟩, step193731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193732 : Forces 13 101 12 [1,8,0,10,7,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step282349 : Forces 13 101 13 [1,8,11,10,7,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282350 : Forces 13 101 13 [1,8,11,10,7,12,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step365119 : Forces 13 101 14 [1,8,11,10,7,0,4,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step365120 : Forces 13 101 14 [1,8,11,10,7,13,4,12,6,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step365121 : Forces 13 101 14 [1,8,11,10,7,0,4,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282351 : Forces 13 101 13 [1,8,11,10,7,0,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step365119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282352 : Forces 13 101 13 [1,8,11,10,7,0,4,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193733 : Forces 13 101 12 [1,8,11,10,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282350⟩, True.intro⟩, step282351⟩, True.intro⟩, step282352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282353 : Forces 13 101 13 [1,8,0,10,7,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282354 : Forces 13 101 13 [1,8,12,10,7,11,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step282355 : Forces 13 101 13 [1,8,0,10,7,11,4,12,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step282356 : Forces 13 101 13 [1,8,0,10,7,11,4,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193734 : Forces 13 101 12 [1,8,0,10,7,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282355⟩, True.intro⟩, step282356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193735 : Forces 13 101 12 [1,8,0,10,7,0,4,11,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step193736 : Forces 13 101 12 [1,8,0,10,7,0,4,0,6,11,2,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step121455 : Forces 13 101 11 [1,8,0,10,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193733⟩, True.intro⟩, True.intro⟩, step193734⟩, True.intro⟩, step193735⟩, True.intro⟩, step193736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193737 : Forces 13 101 12 [1,8,0,0,7,10,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step282357 : Forces 13 101 13 [1,8,11,0,7,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step282358 : Forces 13 101 13 [1,8,11,12,7,10,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step365122 : Forces 13 101 14 [1,8,11,0,7,10,4,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step365123 : Forces 13 101 14 [1,8,11,13,7,10,4,12,6,0,2,3] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step365124 : Forces 13 101 14 [1,8,11,0,7,10,4,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282359 : Forces 13 101 13 [1,8,11,0,7,10,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step365122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282360 : Forces 13 101 13 [1,8,11,0,7,10,4,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193738 : Forces 13 101 12 [1,8,11,0,7,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282359⟩, True.intro⟩, step282360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282361 : Forces 13 101 13 [1,8,0,11,7,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282362 : Forces 13 101 13 [1,8,12,11,7,10,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step282363 : Forces 13 101 13 [1,8,0,11,7,10,4,12,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step282364 : Forces 13 101 13 [1,8,0,11,7,10,4,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193739 : Forces 13 101 12 [1,8,0,11,7,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282363⟩, True.intro⟩, step282364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193740 : Forces 13 101 12 [1,8,0,0,7,10,4,11,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step193741 : Forces 13 101 12 [1,8,0,0,7,10,4,0,6,11,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step121456 : Forces 13 101 11 [1,8,0,0,7,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193738⟩, step193739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193740⟩, True.intro⟩, step193741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121457 : Forces 13 101 11 [1,8,0,0,7,0,4,10,6,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step121458 : Forces 13 101 11 [1,8,0,0,7,0,4,0,6,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66303 : Forces 13 101 10 [1,8,0,0,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121454⟩, step121455⟩, True.intro⟩, step121456⟩, True.intro⟩, step121457⟩, True.intro⟩, step121458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31305 : Forces 13 101 9 [1,8,0,0,7,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66303
  decide +kernel

theorem step66304 : Forces 13 101 10 [1,0,8,0,7,0,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step193742 : Forces 13 101 12 [1,9,8,0,7,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193743 : Forces 13 101 12 [1,9,8,11,7,0,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step193744 : Forces 13 101 12 [1,9,8,0,7,11,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step193745 : Forces 13 101 12 [1,9,8,0,7,0,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step193746 : Forces 13 101 12 [1,9,8,0,7,0,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step121459 : Forces 13 101 11 [1,9,8,0,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193743⟩, True.intro⟩, step193744⟩, True.intro⟩, step193745⟩, True.intro⟩, step193746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66305 : Forces 13 101 10 [1,9,8,0,7,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121459
  decide +kernel

theorem step66306 : Forces 13 101 10 [1,0,8,9,7,0,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step121460 : Forces 13 101 11 [1,0,8,0,7,9,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step282365 : Forces 13 101 13 [1,10,8,0,7,9,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step282366 : Forces 13 101 13 [1,10,8,12,7,9,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step282367 : Forces 13 101 13 [1,10,8,0,7,9,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step282368 : Forces 13 101 13 [1,10,8,0,7,9,4,0,6,12,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step193747 : Forces 13 101 12 [1,10,8,0,7,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282367⟩, True.intro⟩, step282368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121461 : Forces 13 101 11 [1,10,8,0,7,9,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step193747
  decide +kernel

theorem step121462 : Forces 13 101 11 [1,0,8,10,7,9,4,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121463 : Forces 13 101 11 [1,0,8,0,7,9,4,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step121464 : Forces 13 101 11 [1,0,8,0,7,9,4,0,6,10,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step66307 : Forces 13 101 10 [1,0,8,0,7,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121461⟩, True.intro⟩, step121462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121463⟩, True.intro⟩, step121464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66308 : Forces 13 101 10 [1,0,8,0,7,0,4,9,6,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66309 : Forces 13 101 10 [1,0,8,0,7,0,4,0,6,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31306 : Forces 13 101 9 [1,0,8,0,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66305⟩, True.intro⟩, step66306⟩, True.intro⟩, step66307⟩, True.intro⟩, step66308⟩, True.intro⟩, step66309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66310 : Forces 13 101 10 [1,0,0,8,7,0,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step193748 : Forces 13 101 12 [1,9,0,8,7,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step282369 : Forces 13 101 13 [1,9,11,8,7,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282370 : Forces 13 101 13 [1,9,11,8,7,12,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step282371 : Forces 13 101 13 [1,9,11,8,7,0,4,12,6,0,2,3] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c99262883103986),(277,p 0x19314918a40c51c99062873103186)] ?_
  decide +kernel

theorem step282372 : Forces 13 101 13 [1,9,11,8,7,0,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 11 20 ?_
  decide +kernel

theorem step193749 : Forces 13 101 12 [1,9,11,8,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282370⟩, True.intro⟩, step282371⟩, True.intro⟩, step282372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193750 : Forces 13 101 12 [1,9,0,8,7,11,4,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step193751 : Forces 13 101 12 [1,9,0,8,7,0,4,11,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step193752 : Forces 13 101 12 [1,9,0,8,7,0,4,0,6,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step121465 : Forces 13 101 11 [1,9,0,8,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193749⟩, True.intro⟩, True.intro⟩, step193750⟩, True.intro⟩, step193751⟩, True.intro⟩, step193752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66311 : Forces 13 101 10 [1,9,0,8,7,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121465
  decide +kernel

theorem step66312 : Forces 13 101 10 [1,0,9,8,7,0,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66313 : Forces 13 101 10 [1,0,0,8,7,9,4,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66314 : Forces 13 101 10 [1,0,0,8,7,0,4,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step66315 : Forces 13 101 10 [1,0,0,8,7,0,4,0,6,9,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step31307 : Forces 13 101 9 [1,0,0,8,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66311⟩, step66312⟩, True.intro⟩, True.intro⟩, step66313⟩, True.intro⟩, step66314⟩, True.intro⟩, step66315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66316 : Forces 13 101 10 [1,0,0,0,7,8,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step193753 : Forces 13 101 12 [1,9,0,0,7,8,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step365125 : Forces 13 101 14 [1,9,11,0,7,8,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step365126 : Forces 13 101 14 [1,9,11,13,7,8,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step365127 : Forces 13 101 14 [1,9,11,0,7,8,4,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step365128 : Forces 13 101 14 [1,9,11,0,7,8,4,0,6,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step282373 : Forces 13 101 13 [1,9,11,0,7,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365127⟩, True.intro⟩, step365128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193754 : Forces 13 101 12 [1,9,11,0,7,8,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step282373
  decide +kernel

theorem step193755 : Forces 13 101 12 [1,9,0,11,7,8,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(278,p 0x3262924c941c420c2c418820c2),(556,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step193756 : Forces 13 101 12 [1,9,0,0,7,8,4,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step193757 : Forces 13 101 12 [1,9,0,0,7,8,4,0,6,11,2,3] [] Required := by
  refine collision 4 7 8 11 19 ?_
  decide +kernel

theorem step121466 : Forces 13 101 11 [1,9,0,0,7,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193754⟩, step193755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193756⟩, True.intro⟩, step193757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66317 : Forces 13 101 10 [1,9,0,0,7,8,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121466
  decide +kernel

theorem step121467 : Forces 13 101 11 [1,0,9,0,7,8,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121468 : Forces 13 101 11 [1,10,9,0,7,8,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step121469 : Forces 13 101 11 [1,0,9,10,7,8,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step121470 : Forces 13 101 11 [1,0,9,0,7,8,4,10,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step121471 : Forces 13 101 11 [1,0,9,0,7,8,4,0,6,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66318 : Forces 13 101 10 [1,0,9,0,7,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121468⟩, True.intro⟩, step121469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121470⟩, True.intro⟩, step121471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66319 : Forces 13 101 10 [1,0,0,9,7,8,4,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66320 : Forces 13 101 10 [1,0,0,0,7,8,4,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step66321 : Forces 13 101 10 [1,0,0,0,7,8,4,0,6,9,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step31308 : Forces 13 101 9 [1,0,0,0,7,8,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66317⟩, step66318⟩, step66319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66320⟩, True.intro⟩, step66321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31309 : Forces 13 101 9 [1,0,0,0,7,0,4,8,6,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step31310 : Forces 13 101 9 [1,0,0,0,7,0,4,0,6,8,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14205 : Forces 13 101 8 [1,0,0,0,7,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31305⟩, step31306⟩, step31307⟩, True.intro⟩, step31308⟩, True.intro⟩, step31309⟩, True.intro⟩, step31310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31311 : Forces 13 101 9 [1,0,0,0,0,7,4,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step121472 : Forces 13 101 11 [1,8,0,0,0,7,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step282374 : Forces 13 101 13 [1,8,10,0,0,7,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step365129 : Forces 13 101 14 [1,8,10,12,0,7,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step412186 : Forces 13 101 15 [1,8,10,12,13,7,4,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412187 : Forces 13 101 15 [1,8,10,12,13,7,4,14,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step412188 : Forces 13 101 15 [1,8,10,12,13,7,4,0,6,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step365130 : Forces 13 101 14 [1,8,10,12,13,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step412186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412187⟩, True.intro⟩, step412188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365131 : Forces 13 101 14 [1,8,10,12,0,7,4,13,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step365132 : Forces 13 101 14 [1,8,10,12,0,7,4,0,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282375 : Forces 13 101 13 [1,8,10,12,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365130⟩, True.intro⟩, True.intro⟩, step365131⟩, True.intro⟩, step365132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282376 : Forces 13 101 13 [1,8,10,0,12,7,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282377 : Forces 13 101 13 [1,8,10,0,0,7,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step282378 : Forces 13 101 13 [1,8,10,0,0,7,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step193758 : Forces 13 101 12 [1,8,10,0,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282375⟩, step282376⟩, True.intro⟩, True.intro⟩, step282377⟩, True.intro⟩, step282378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121473 : Forces 13 101 11 [1,8,10,0,0,7,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193758
  decide +kernel

theorem step282379 : Forces 13 101 13 [1,8,0,10,0,7,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step365133 : Forces 13 101 14 [1,8,12,10,0,7,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step365134 : Forces 13 101 14 [1,8,12,10,13,7,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step365135 : Forces 13 101 14 [1,8,12,10,0,7,4,13,6,0,2,3] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step365136 : Forces 13 101 14 [1,8,12,10,0,7,4,0,6,13,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step282380 : Forces 13 101 13 [1,8,12,10,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365134⟩, True.intro⟩, True.intro⟩, step365135⟩, True.intro⟩, step365136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365137 : Forces 13 101 14 [1,8,0,10,12,7,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step365138 : Forces 13 101 14 [1,8,13,10,12,7,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step365139 : Forces 13 101 14 [1,8,0,10,12,7,4,13,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step365140 : Forces 13 101 14 [1,8,0,10,12,7,4,0,6,13,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step282381 : Forces 13 101 13 [1,8,0,10,12,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365139⟩, True.intro⟩, step365140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365141 : Forces 13 101 14 [1,8,0,10,0,7,4,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365142 : Forces 13 101 14 [1,8,13,10,0,7,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step365143 : Forces 13 101 14 [1,8,0,10,13,7,4,12,6,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step365144 : Forces 13 101 14 [1,8,0,10,0,7,4,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282382 : Forces 13 101 13 [1,8,0,10,0,7,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step365141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365142⟩, True.intro⟩, step365143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282383 : Forces 13 101 13 [1,8,0,10,0,7,4,0,6,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e314824318818c2)] ?_
  decide +kernel

theorem step193759 : Forces 13 101 12 [1,8,0,10,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282380⟩, True.intro⟩, step282381⟩, True.intro⟩, True.intro⟩, step282382⟩, True.intro⟩, step282383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121474 : Forces 13 101 11 [1,8,0,10,0,7,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193759
  decide +kernel

theorem step282384 : Forces 13 101 13 [1,8,0,0,10,7,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step282385 : Forces 13 101 13 [1,8,12,0,10,7,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step365145 : Forces 13 101 14 [1,8,0,12,10,7,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step365146 : Forces 13 101 14 [1,8,13,12,10,7,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step365147 : Forces 13 101 14 [1,8,0,12,10,7,4,13,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step365148 : Forces 13 101 14 [1,8,0,12,10,7,4,0,6,13,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step282386 : Forces 13 101 13 [1,8,0,12,10,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365147⟩, True.intro⟩, step365148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282387 : Forces 13 101 13 [1,8,0,0,10,7,4,12,6,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x64c5246290314718a3133c618830c2),(277,p 0xc98a48d24318818c2)] ?_
  decide +kernel

theorem step282388 : Forces 13 101 13 [1,8,0,0,10,7,4,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193760 : Forces 13 101 12 [1,8,0,0,10,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282385⟩, step282386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282387⟩, True.intro⟩, step282388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121475 : Forces 13 101 11 [1,8,0,0,10,7,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193760
  decide +kernel

theorem step121476 : Forces 13 101 11 [1,8,0,0,0,7,4,10,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0xc98a48c520628e44f2c418820c2),(270,p 0x64c52452903cb24418820c2),(270,p 0x3262923cb24318818c2),(3514,p 0x59218c6)] ?_
  decide +kernel

theorem step121477 : Forces 13 101 11 [1,8,0,0,0,7,4,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step66322 : Forces 13 101 10 [1,8,0,0,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121473⟩, step121474⟩, step121475⟩, True.intro⟩, True.intro⟩, step121476⟩, True.intro⟩, step121477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31312 : Forces 13 101 9 [1,8,0,0,0,7,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66322
  decide +kernel

theorem step66323 : Forces 13 101 10 [1,0,8,0,0,7,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step282389 : Forces 13 101 13 [1,9,8,0,0,7,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step282390 : Forces 13 101 13 [1,9,8,12,0,7,4,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step365149 : Forces 13 101 14 [1,9,8,0,12,7,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412189 : Forces 13 101 15 [1,9,8,13,12,7,4,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412190 : Forces 13 101 15 [1,9,8,13,12,7,4,14,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412191 : Forces 13 101 15 [1,9,8,13,12,7,4,0,6,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365150 : Forces 13 101 14 [1,9,8,13,12,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step412189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412190⟩, True.intro⟩, step412191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365151 : Forces 13 101 14 [1,9,8,0,12,7,4,13,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step365152 : Forces 13 101 14 [1,9,8,0,12,7,4,0,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282391 : Forces 13 101 13 [1,9,8,0,12,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365151⟩, True.intro⟩, step365152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282392 : Forces 13 101 13 [1,9,8,0,0,7,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step282393 : Forces 13 101 13 [1,9,8,0,0,7,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193761 : Forces 13 101 12 [1,9,8,0,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282390⟩, step282391⟩, True.intro⟩, True.intro⟩, step282392⟩, True.intro⟩, step282393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121478 : Forces 13 101 11 [1,9,8,0,0,7,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193761
  decide +kernel

theorem step66324 : Forces 13 101 10 [1,9,8,0,0,7,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121478
  decide +kernel

theorem step66325 : Forces 13 101 10 [1,0,8,9,0,7,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step121479 : Forces 13 101 11 [1,0,8,0,9,7,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121480 : Forces 13 101 11 [1,10,8,0,9,7,4,0,6,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121481 : Forces 13 101 11 [1,0,8,10,9,7,4,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121482 : Forces 13 101 11 [1,0,8,0,9,7,4,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step121483 : Forces 13 101 11 [1,0,8,0,9,7,4,0,6,10,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step66326 : Forces 13 101 10 [1,0,8,0,9,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121480⟩, True.intro⟩, step121481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121482⟩, True.intro⟩, step121483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66327 : Forces 13 101 10 [1,0,8,0,0,7,4,9,6,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step66328 : Forces 13 101 10 [1,0,8,0,0,7,4,0,6,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31313 : Forces 13 101 9 [1,0,8,0,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66324⟩, True.intro⟩, step66325⟩, step66326⟩, True.intro⟩, True.intro⟩, step66327⟩, True.intro⟩, step66328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31314 : Forces 13 101 9 [1,0,0,8,0,7,4,0,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step66329 : Forces 13 101 10 [1,0,0,0,8,7,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step282394 : Forces 13 101 13 [1,9,0,0,8,7,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step365153 : Forces 13 101 14 [1,9,12,0,8,7,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step365154 : Forces 13 101 14 [1,9,12,13,8,7,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step365155 : Forces 13 101 14 [1,9,12,0,8,7,4,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step365156 : Forces 13 101 14 [1,9,12,0,8,7,4,0,6,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step282395 : Forces 13 101 13 [1,9,12,0,8,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365155⟩, True.intro⟩, step365156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282396 : Forces 13 101 13 [1,9,0,12,8,7,4,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(834,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step282397 : Forces 13 101 13 [1,9,0,0,8,7,4,12,6,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x64c5246290314718a3133c618830c2),(277,p 0xc98a48d24318818c2)] ?_
  decide +kernel

theorem step282398 : Forces 13 101 13 [1,9,0,0,8,7,4,0,6,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x1121071218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step193762 : Forces 13 101 12 [1,9,0,0,8,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282395⟩, step282396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282397⟩, True.intro⟩, step282398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121484 : Forces 13 101 11 [1,9,0,0,8,7,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193762
  decide +kernel

theorem step66330 : Forces 13 101 10 [1,9,0,0,8,7,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121484
  decide +kernel

theorem step121485 : Forces 13 101 11 [1,0,9,0,8,7,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121486 : Forces 13 101 11 [1,10,9,0,8,7,4,0,6,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121487 : Forces 13 101 11 [1,0,9,10,8,7,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step121488 : Forces 13 101 11 [1,0,9,0,8,7,4,10,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step121489 : Forces 13 101 11 [1,0,9,0,8,7,4,0,6,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66331 : Forces 13 101 10 [1,0,9,0,8,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121486⟩, True.intro⟩, step121487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121488⟩, True.intro⟩, step121489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66332 : Forces 13 101 10 [1,0,0,9,8,7,4,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66333 : Forces 13 101 10 [1,0,0,0,8,7,4,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step66334 : Forces 13 101 10 [1,0,0,0,8,7,4,0,6,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31315 : Forces 13 101 9 [1,0,0,0,8,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66330⟩, step66331⟩, step66332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66333⟩, True.intro⟩, step66334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31316 : Forces 13 101 9 [1,0,0,0,0,7,4,8,6,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31317 : Forces 13 101 9 [1,0,0,0,0,7,4,0,6,8,2,3] [] Required := by
  refine priced 10001 [(345,p 0xb92838941879e5922082),(689,p 0x992838841879a4922082),(345,p 0x992838841879a48e1882),(173,p 0x4c841c79a48e1882),(345,p 0x4c841c69638e1882),(172,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step14206 : Forces 13 101 8 [1,0,0,0,0,7,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31312⟩, step31313⟩, step31314⟩, step31315⟩, True.intro⟩, True.intro⟩, step31316⟩, True.intro⟩, step31317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14207 : Forces 13 101 8 [1,0,0,0,0,0,4,7,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x64c524629031472699e5962882),(166,p 0x64c524629031472699e5922082),(334,p 0x2259248e1882),(333,p 0x1e59238e1882),(500,p 0x59238a1082)] ?_
  decide +kernel

theorem step14208 : Forces 13 101 8 [1,0,0,0,0,0,4,0,6,7,2,3] [] Required := by
  refine priced 10002 [(139,p 0x193107329a27962882),(278,p 0x1525072279e58e1882),(1944,p 0x1321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
