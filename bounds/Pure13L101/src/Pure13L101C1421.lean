import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40048 : Forces 13 101 9 [1,4,0,0,0,0,6,0,3,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40049 : Forces 13 101 9 [1,4,8,0,0,0,6,0,3,7,0,2] [] Required := by
  refine priced 10003 [(333,p 0x64c5a862d254a41c99e78a41852082902),(223,p 0x64c5a862d254a41c99e58841842082102),(1111,p 0x64c5a862d254941c79e58841842082102),(1555,p 0x1a294a)] ?_
  decide +kernel

theorem step40050 : Forces 13 101 9 [1,4,0,8,0,0,6,0,3,7,0,2] [] Required := by
  refine priced 10000 [(234,p 0x64c5a862d264a41c99e39482c518828c2),(235,p 0x64c5a862d264a41c99e39482c418820c2),(625,p 0x64c5a862d254941c89e39482c418820c2),(312,p 0x64c5a862d254941c79e314824418820c2),(313,p 0x316b1a294a)] ?_
  decide +kernel

theorem step83456 : Forces 13 101 10 [1,4,0,0,8,0,6,0,3,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83457 : Forces 13 101 10 [1,4,9,0,8,0,6,0,3,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e44731468a41842082102),(417,p 0x3262d431692a4a0e3c731468a41842082102),(417,p 0xc98b50c5a4a92838f1cc5162106),(1250,p 0x318c)] ?_
  decide +kernel

theorem step83458 : Forces 13 101 10 [1,4,0,9,8,0,6,0,3,7,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932520e4c731439882c518828c2),(667,p 0x3262d431692a520e44731439882c418820c2),(333,p 0x3262d431692a520e3c731439882c418820c2),(667,p 0xc5ac318c)] ?_
  decide +kernel

theorem step222474 : Forces 13 101 12 [1,4,0,0,8,9,6,0,3,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step222475 : Forces 13 101 12 [1,4,11,0,8,9,6,0,3,7,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step222476 : Forces 13 101 12 [1,4,0,11,8,9,6,0,3,7,0,2] [] Required := by
  refine priced 10003 [(952,p 0x64c5a862d254a41c4a0c2c418820c2),(477,p 0x3262d431692a4a0e2c418820c2)] ?_
  decide +kernel

theorem step222477 : Forces 13 101 12 [1,4,0,0,8,9,6,11,3,7,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step222478 : Forces 13 101 12 [1,4,0,0,8,9,6,0,3,7,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step144340 : Forces 13 101 11 [1,4,0,0,8,9,6,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step222474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222475⟩, step222476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222477⟩, True.intro⟩, True.intro⟩, step222478⟩, True.intro⟩
  decide +kernel

theorem step83459 : Forces 13 101 10 [1,4,0,0,8,9,6,0,3,7,0,2] [] Required := by
  refine advance 8 10 ?_ step144340
  decide +kernel

theorem step83460 : Forces 13 101 10 [1,4,0,0,8,0,6,9,3,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step83461 : Forces 13 101 10 [1,4,0,0,8,0,6,0,3,7,9,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step40051 : Forces 13 101 9 [1,4,0,0,8,0,6,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step83456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83457⟩, step83458⟩, True.intro⟩, step83459⟩, True.intro⟩, step83460⟩, True.intro⟩, True.intro⟩, step83461⟩, True.intro⟩
  decide +kernel

theorem step83462 : Forces 13 101 10 [1,4,0,0,0,8,6,0,3,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83463 : Forces 13 101 10 [1,4,9,0,0,8,6,0,3,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step83464 : Forces 13 101 10 [1,4,0,9,0,8,6,0,3,7,0,2] [] Required := by
  refine priced 10002 [(517,p 0x3262d431692a520e25061e39482c418820c2),(173,p 0x3262d431692a4a0e21061e39482c418820c2),(517,p 0x3262d431692a4a0e21061e394824418820c2),(345,p 0x3262d43169264a0e21061e314824418820c2),(345,p 0xc5ac294a)] ?_
  decide +kernel

theorem step222479 : Forces 13 101 12 [1,4,0,0,9,8,6,0,3,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step315849 : Forces 13 101 13 [1,4,11,0,9,8,6,0,3,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step315850 : Forces 13 101 13 [1,4,11,12,9,8,6,0,3,7,0,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step315851 : Forces 13 101 13 [1,4,11,0,9,8,6,12,3,7,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315852 : Forces 13 101 13 [1,4,11,0,9,8,6,0,3,7,12,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step222480 : Forces 13 101 12 [1,4,11,0,9,8,6,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step315849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315851⟩, True.intro⟩, True.intro⟩, step315852⟩, True.intro⟩
  decide +kernel

theorem step222481 : Forces 13 101 12 [1,4,0,11,9,8,6,0,3,7,0,2] [] Required := by
  refine priced 10003 [(952,p 0x64c5a862d254a41c4a0c2c418820c2),(477,p 0x3262d431692a4a0e2c418820c2)] ?_
  decide +kernel

theorem step222482 : Forces 13 101 12 [1,4,0,0,9,8,6,11,3,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222483 : Forces 13 101 12 [1,4,0,0,9,8,6,0,3,7,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step144341 : Forces 13 101 11 [1,4,0,0,9,8,6,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step222479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222480⟩, step222481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222482⟩, True.intro⟩, True.intro⟩, step222483⟩, True.intro⟩
  decide +kernel

theorem step83465 : Forces 13 101 10 [1,4,0,0,9,8,6,0,3,7,0,2] [] Required := by
  refine advance 8 10 ?_ step144341
  decide +kernel

theorem step83466 : Forces 13 101 10 [1,4,0,0,0,8,6,9,3,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step83467 : Forces 13 101 10 [1,4,0,0,0,8,6,0,3,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x54941c4a0c3cd24418820c2),(555,p 0x4c941c420c3cd24418820c2),(1111,p 0x26420e34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step40052 : Forces 13 101 9 [1,4,0,0,0,8,6,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step83462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83463⟩, step83464⟩, step83465⟩, True.intro⟩, True.intro⟩, step83466⟩, True.intro⟩, True.intro⟩, step83467⟩, True.intro⟩
  decide +kernel

theorem step40053 : Forces 13 101 9 [1,4,0,0,0,0,6,8,3,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step40054 : Forces 13 101 9 [1,4,0,0,0,0,6,0,3,7,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18026 : Forces 13 101 8 [1,4,0,0,0,0,6,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step40048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40049⟩, step40050⟩, step40051⟩, step40052⟩, True.intro⟩, step40053⟩, True.intro⟩, True.intro⟩, step40054⟩, True.intro⟩
  decide +kernel

theorem step40055 : Forces 13 101 9 [1,4,0,0,0,0,6,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step144342 : Forces 13 101 11 [1,4,8,0,0,0,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step222484 : Forces 13 101 12 [1,4,8,10,0,0,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step222485 : Forces 13 101 12 [1,4,8,10,11,0,6,0,3,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step423001 : Forces 13 101 15 [1,4,8,10,0,11,6,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step440586 : Forces 13 101 16 [1,4,8,10,14,11,6,0,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440587 : Forces 13 101 16 [1,4,8,10,14,11,6,15,3,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step440588 : Forces 13 101 16 [1,4,8,10,14,11,6,0,3,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step423002 : Forces 13 101 15 [1,4,8,10,14,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step440586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440587⟩, True.intro⟩, step440588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423003 : Forces 13 101 15 [1,4,8,10,0,11,6,14,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step423004 : Forces 13 101 15 [1,4,8,10,0,11,6,0,3,14,7,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step385698 : Forces 13 101 14 [1,4,8,10,0,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step423001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423002⟩, True.intro⟩, True.intro⟩, step423003⟩, True.intro⟩, step423004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315853 : Forces 13 101 13 [1,4,8,10,0,11,6,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385698
  decide +kernel

theorem step222486 : Forces 13 101 12 [1,4,8,10,0,11,6,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315853
  decide +kernel

theorem step222487 : Forces 13 101 12 [1,4,8,10,0,0,6,11,3,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x54a5247962948)] ?_
  decide +kernel

theorem step222488 : Forces 13 101 12 [1,4,8,10,0,0,6,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144343 : Forces 13 101 11 [1,4,8,10,0,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222485⟩, step222486⟩, True.intro⟩, step222487⟩, True.intro⟩, step222488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222489 : Forces 13 101 12 [1,4,8,0,10,0,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222490 : Forces 13 101 12 [1,4,8,11,10,0,6,0,3,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step423005 : Forces 13 101 15 [1,4,8,0,10,11,6,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423006 : Forces 13 101 15 [1,4,8,14,10,11,6,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step423007 : Forces 13 101 15 [1,4,8,0,10,11,6,14,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step423008 : Forces 13 101 15 [1,4,8,0,10,11,6,0,3,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step385699 : Forces 13 101 14 [1,4,8,0,10,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step423005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423007⟩, True.intro⟩, step423008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315854 : Forces 13 101 13 [1,4,8,0,10,11,6,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385699
  decide +kernel

theorem step222491 : Forces 13 101 12 [1,4,8,0,10,11,6,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315854
  decide +kernel

theorem step222492 : Forces 13 101 12 [1,4,8,0,10,0,6,11,3,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step222493 : Forces 13 101 12 [1,4,8,0,10,0,6,0,3,11,7,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144344 : Forces 13 101 11 [1,4,8,0,10,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222490⟩, True.intro⟩, step222491⟩, True.intro⟩, step222492⟩, True.intro⟩, step222493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222494 : Forces 13 101 12 [1,4,8,0,0,10,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step423009 : Forces 13 101 15 [1,4,8,11,0,10,6,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step423010 : Forces 13 101 15 [1,4,8,11,14,10,6,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step423011 : Forces 13 101 15 [1,4,8,11,0,10,6,14,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step423012 : Forces 13 101 15 [1,4,8,11,0,10,6,0,3,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step385700 : Forces 13 101 14 [1,4,8,11,0,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step423009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423010⟩, True.intro⟩, True.intro⟩, step423011⟩, True.intro⟩, step423012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315855 : Forces 13 101 13 [1,4,8,11,0,10,6,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385700
  decide +kernel

theorem step222495 : Forces 13 101 12 [1,4,8,11,0,10,6,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315855
  decide +kernel

theorem step423013 : Forces 13 101 15 [1,4,8,0,11,10,6,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423014 : Forces 13 101 15 [1,4,8,14,11,10,6,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step440589 : Forces 13 101 16 [1,4,8,0,11,10,6,14,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440590 : Forces 13 101 16 [1,4,8,15,11,10,6,14,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step440591 : Forces 13 101 16 [1,4,8,0,11,10,6,14,3,15,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step423015 : Forces 13 101 15 [1,4,8,0,11,10,6,14,3,0,7,2] [] Required := by
  refine splitGap ?_ step440589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423016 : Forces 13 101 15 [1,4,8,0,11,10,6,0,3,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step385701 : Forces 13 101 14 [1,4,8,0,11,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step423013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423015⟩, True.intro⟩, step423016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315856 : Forces 13 101 13 [1,4,8,0,11,10,6,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385701
  decide +kernel

theorem step222496 : Forces 13 101 12 [1,4,8,0,11,10,6,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315856
  decide +kernel

theorem step222497 : Forces 13 101 12 [1,4,8,0,0,10,6,11,3,0,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x32629229481e58841842082102),(1111,p 0x1529491a2108),(3334,p 0x162108)] ?_
  decide +kernel

theorem step222498 : Forces 13 101 12 [1,4,8,0,0,10,6,0,3,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x94206922106)] ?_
  decide +kernel

theorem step144345 : Forces 13 101 11 [1,4,8,0,0,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222495⟩, step222496⟩, True.intro⟩, True.intro⟩, step222497⟩, True.intro⟩, step222498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144346 : Forces 13 101 11 [1,4,8,0,0,0,6,10,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144347 : Forces 13 101 11 [1,4,8,0,0,0,6,0,3,10,7,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83468 : Forces 13 101 10 [1,4,8,0,0,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144343⟩, step144344⟩, step144345⟩, True.intro⟩, step144346⟩, True.intro⟩, step144347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40056 : Forces 13 101 9 [1,4,8,0,0,0,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83468
  decide +kernel

theorem step144348 : Forces 13 101 11 [1,4,0,8,0,0,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step222499 : Forces 13 101 12 [1,4,10,8,0,0,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step222500 : Forces 13 101 12 [1,4,10,8,11,0,6,0,3,0,7,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step315857 : Forces 13 101 13 [1,4,10,8,0,11,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315858 : Forces 13 101 13 [1,4,10,8,12,11,6,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step315859 : Forces 13 101 13 [1,4,10,8,0,11,6,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315860 : Forces 13 101 13 [1,4,10,8,0,11,6,0,3,12,7,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step222501 : Forces 13 101 12 [1,4,10,8,0,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315858⟩, True.intro⟩, True.intro⟩, step315859⟩, True.intro⟩, step315860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222502 : Forces 13 101 12 [1,4,10,8,0,0,6,11,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222503 : Forces 13 101 12 [1,4,10,8,0,0,6,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144349 : Forces 13 101 11 [1,4,10,8,0,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222500⟩, step222501⟩, True.intro⟩, step222502⟩, True.intro⟩, step222503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222504 : Forces 13 101 12 [1,4,0,8,10,0,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222505 : Forces 13 101 12 [1,4,11,8,10,0,6,0,3,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step315861 : Forces 13 101 13 [1,4,0,8,10,11,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315862 : Forces 13 101 13 [1,4,12,8,10,11,6,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315863 : Forces 13 101 13 [1,4,0,8,10,11,6,12,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step315864 : Forces 13 101 13 [1,4,0,8,10,11,6,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step222506 : Forces 13 101 12 [1,4,0,8,10,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315863⟩, True.intro⟩, step315864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315865 : Forces 13 101 13 [1,4,0,8,10,0,6,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315866 : Forces 13 101 13 [1,4,12,8,10,0,6,11,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step315867 : Forces 13 101 13 [1,4,0,8,10,12,6,11,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315868 : Forces 13 101 13 [1,4,0,8,10,0,6,11,3,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step222507 : Forces 13 101 12 [1,4,0,8,10,0,6,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315866⟩, True.intro⟩, True.intro⟩, step315867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222508 : Forces 13 101 12 [1,4,0,8,10,0,6,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144350 : Forces 13 101 11 [1,4,0,8,10,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222505⟩, True.intro⟩, True.intro⟩, step222506⟩, True.intro⟩, step222507⟩, True.intro⟩, step222508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222509 : Forces 13 101 12 [1,4,0,8,0,10,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222510 : Forces 13 101 12 [1,4,11,8,0,10,6,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315869 : Forces 13 101 13 [1,4,0,8,11,10,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315870 : Forces 13 101 13 [1,4,12,8,11,10,6,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315871 : Forces 13 101 13 [1,4,0,8,11,10,6,12,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step315872 : Forces 13 101 13 [1,4,0,8,11,10,6,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step222511 : Forces 13 101 12 [1,4,0,8,11,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315871⟩, True.intro⟩, step315872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315873 : Forces 13 101 13 [1,4,0,8,0,10,6,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315874 : Forces 13 101 13 [1,4,12,8,0,10,6,11,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step315875 : Forces 13 101 13 [1,4,0,8,12,10,6,11,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step315876 : Forces 13 101 13 [1,4,0,8,0,10,6,11,3,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step222512 : Forces 13 101 12 [1,4,0,8,0,10,6,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315874⟩, True.intro⟩, step315875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315877 : Forces 13 101 13 [1,4,0,8,0,10,6,0,3,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315878 : Forces 13 101 13 [1,4,12,8,0,10,6,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step315879 : Forces 13 101 13 [1,4,0,8,12,10,6,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step315880 : Forces 13 101 13 [1,4,0,8,0,10,6,12,3,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222513 : Forces 13 101 12 [1,4,0,8,0,10,6,0,3,11,7,2] [] Required := by
  refine splitGap ?_ step315877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315878⟩, True.intro⟩, step315879⟩, True.intro⟩, True.intro⟩, step315880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144351 : Forces 13 101 11 [1,4,0,8,0,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222510⟩, True.intro⟩, step222511⟩, True.intro⟩, True.intro⟩, step222512⟩, True.intro⟩, step222513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222514 : Forces 13 101 12 [1,4,0,8,0,0,6,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222515 : Forces 13 101 12 [1,4,11,8,0,0,6,10,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step222516 : Forces 13 101 12 [1,4,0,8,11,0,6,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step315881 : Forces 13 101 13 [1,4,0,8,0,11,6,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315882 : Forces 13 101 13 [1,4,12,8,0,11,6,10,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step423017 : Forces 13 101 15 [1,4,0,8,12,11,6,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423018 : Forces 13 101 15 [1,4,14,8,12,11,6,10,3,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step423019 : Forces 13 101 15 [1,4,0,8,12,11,6,10,3,14,7,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step385702 : Forces 13 101 14 [1,4,0,8,12,11,6,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step423017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315883 : Forces 13 101 13 [1,4,0,8,12,11,6,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385702
  decide +kernel

theorem step315884 : Forces 13 101 13 [1,4,0,8,0,11,6,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step222517 : Forces 13 101 12 [1,4,0,8,0,11,6,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315882⟩, True.intro⟩, step315883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222518 : Forces 13 101 12 [1,4,0,8,0,0,6,10,3,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step144352 : Forces 13 101 11 [1,4,0,8,0,0,6,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222515⟩, True.intro⟩, step222516⟩, step222517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222519 : Forces 13 101 12 [1,4,0,8,0,0,6,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step222520 : Forces 13 101 12 [1,4,11,8,0,0,6,0,3,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step222521 : Forces 13 101 12 [1,4,0,8,11,0,6,0,3,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step222522 : Forces 13 101 12 [1,4,0,8,0,11,6,0,3,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step222523 : Forces 13 101 12 [1,4,0,8,0,0,6,11,3,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step144353 : Forces 13 101 11 [1,4,0,8,0,0,6,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step222519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222520⟩, True.intro⟩, step222521⟩, step222522⟩, True.intro⟩, step222523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83469 : Forces 13 101 10 [1,4,0,8,0,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144349⟩, True.intro⟩, step144350⟩, step144351⟩, True.intro⟩, step144352⟩, True.intro⟩, step144353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40057 : Forces 13 101 9 [1,4,0,8,0,0,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83469
  decide +kernel

theorem step144354 : Forces 13 101 11 [1,4,0,0,8,0,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222524 : Forces 13 101 12 [1,4,10,0,8,0,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step315885 : Forces 13 101 13 [1,4,10,11,8,0,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step315886 : Forces 13 101 13 [1,4,10,11,8,12,6,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step315887 : Forces 13 101 13 [1,4,10,11,8,0,6,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315888 : Forces 13 101 13 [1,4,10,11,8,0,6,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step222525 : Forces 13 101 12 [1,4,10,11,8,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315886⟩, True.intro⟩, step315887⟩, True.intro⟩, step315888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315889 : Forces 13 101 13 [1,4,10,0,8,11,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step385703 : Forces 13 101 14 [1,4,10,12,8,11,6,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385704 : Forces 13 101 14 [1,4,10,12,8,11,6,13,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step385705 : Forces 13 101 14 [1,4,10,12,8,11,6,0,3,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step315890 : Forces 13 101 13 [1,4,10,12,8,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step385703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385704⟩, True.intro⟩, step385705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315891 : Forces 13 101 13 [1,4,10,0,8,11,6,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315892 : Forces 13 101 13 [1,4,10,0,8,11,6,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step222526 : Forces 13 101 12 [1,4,10,0,8,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315891⟩, True.intro⟩, step315892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222527 : Forces 13 101 12 [1,4,10,0,8,0,6,11,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222528 : Forces 13 101 12 [1,4,10,0,8,0,6,0,3,11,7,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144355 : Forces 13 101 11 [1,4,10,0,8,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222525⟩, True.intro⟩, step222526⟩, True.intro⟩, step222527⟩, True.intro⟩, step222528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222529 : Forces 13 101 12 [1,4,0,10,8,0,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315893 : Forces 13 101 13 [1,4,11,10,8,0,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step315894 : Forces 13 101 13 [1,4,11,10,8,12,6,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315895 : Forces 13 101 13 [1,4,11,10,8,0,6,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315896 : Forces 13 101 13 [1,4,11,10,8,0,6,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step222530 : Forces 13 101 12 [1,4,11,10,8,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315894⟩, True.intro⟩, step315895⟩, True.intro⟩, step315896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315897 : Forces 13 101 13 [1,4,0,10,8,11,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315898 : Forces 13 101 13 [1,4,12,10,8,11,6,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315899 : Forces 13 101 13 [1,4,0,10,8,11,6,12,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step315900 : Forces 13 101 13 [1,4,0,10,8,11,6,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step222531 : Forces 13 101 12 [1,4,0,10,8,11,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315899⟩, True.intro⟩, step315900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315901 : Forces 13 101 13 [1,4,0,10,8,0,6,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315902 : Forces 13 101 13 [1,4,12,10,8,0,6,11,3,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step315903 : Forces 13 101 13 [1,4,0,10,8,12,6,11,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step315904 : Forces 13 101 13 [1,4,0,10,8,0,6,11,3,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step222532 : Forces 13 101 12 [1,4,0,10,8,0,6,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315902⟩, True.intro⟩, True.intro⟩, step315903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222533 : Forces 13 101 12 [1,4,0,10,8,0,6,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144356 : Forces 13 101 11 [1,4,0,10,8,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222530⟩, True.intro⟩, True.intro⟩, step222531⟩, True.intro⟩, step222532⟩, True.intro⟩, step222533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222534 : Forces 13 101 12 [1,4,0,0,8,10,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222535 : Forces 13 101 12 [1,4,11,0,8,10,6,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315905 : Forces 13 101 13 [1,4,0,11,8,10,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315906 : Forces 13 101 13 [1,4,12,11,8,10,6,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315907 : Forces 13 101 13 [1,4,0,11,8,10,6,12,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315908 : Forces 13 101 13 [1,4,0,11,8,10,6,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step222536 : Forces 13 101 12 [1,4,0,11,8,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315907⟩, True.intro⟩, step315908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315909 : Forces 13 101 13 [1,4,0,0,8,10,6,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315910 : Forces 13 101 13 [1,4,12,0,8,10,6,11,3,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step315911 : Forces 13 101 13 [1,4,0,12,8,10,6,11,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step315912 : Forces 13 101 13 [1,4,0,0,8,10,6,11,3,12,7,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step222537 : Forces 13 101 12 [1,4,0,0,8,10,6,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315910⟩, step315911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222538 : Forces 13 101 12 [1,4,0,0,8,10,6,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step144357 : Forces 13 101 11 [1,4,0,0,8,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222535⟩, step222536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222537⟩, True.intro⟩, step222538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222539 : Forces 13 101 12 [1,4,0,0,8,0,6,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step222540 : Forces 13 101 12 [1,4,11,0,8,0,6,10,3,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step222541 : Forces 13 101 12 [1,4,0,11,8,0,6,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step222542 : Forces 13 101 12 [1,4,0,0,8,11,6,10,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step222543 : Forces 13 101 12 [1,4,0,0,8,0,6,10,3,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step144358 : Forces 13 101 11 [1,4,0,0,8,0,6,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222540⟩, step222541⟩, True.intro⟩, step222542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144359 : Forces 13 101 11 [1,4,0,0,8,0,6,0,3,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step83470 : Forces 13 101 10 [1,4,0,0,8,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144355⟩, step144356⟩, True.intro⟩, step144357⟩, True.intro⟩, step144358⟩, True.intro⟩, step144359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40058 : Forces 13 101 9 [1,4,0,0,8,0,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83470
  decide +kernel

theorem step144360 : Forces 13 101 11 [1,4,0,0,0,8,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step144361 : Forces 13 101 11 [1,4,10,0,0,8,6,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step222544 : Forces 13 101 12 [1,4,0,10,0,8,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step315913 : Forces 13 101 13 [1,4,11,10,0,8,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315914 : Forces 13 101 13 [1,4,11,10,12,8,6,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step315915 : Forces 13 101 13 [1,4,11,10,0,8,6,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315916 : Forces 13 101 13 [1,4,11,10,0,8,6,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step222545 : Forces 13 101 12 [1,4,11,10,0,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315914⟩, True.intro⟩, True.intro⟩, step315915⟩, True.intro⟩, step315916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315917 : Forces 13 101 13 [1,4,0,10,11,8,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step385706 : Forces 13 101 14 [1,4,12,10,11,8,6,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385707 : Forces 13 101 14 [1,4,12,10,11,8,6,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step385708 : Forces 13 101 14 [1,4,12,10,11,8,6,0,3,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step315918 : Forces 13 101 13 [1,4,12,10,11,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step385706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385707⟩, True.intro⟩, step385708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315919 : Forces 13 101 13 [1,4,0,10,11,8,6,12,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step315920 : Forces 13 101 13 [1,4,0,10,11,8,6,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step222546 : Forces 13 101 12 [1,4,0,10,11,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315919⟩, True.intro⟩, step315920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222547 : Forces 13 101 12 [1,4,0,10,0,8,6,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222548 : Forces 13 101 12 [1,4,0,10,0,8,6,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144362 : Forces 13 101 11 [1,4,0,10,0,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222545⟩, True.intro⟩, step222546⟩, True.intro⟩, True.intro⟩, step222547⟩, True.intro⟩, step222548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222549 : Forces 13 101 12 [1,4,0,0,10,8,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step315921 : Forces 13 101 13 [1,4,11,0,10,8,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step385709 : Forces 13 101 14 [1,4,11,12,10,8,6,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385710 : Forces 13 101 14 [1,4,11,12,10,8,6,13,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step385711 : Forces 13 101 14 [1,4,11,12,10,8,6,0,3,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step315922 : Forces 13 101 13 [1,4,11,12,10,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step385709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385710⟩, True.intro⟩, step385711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315923 : Forces 13 101 13 [1,4,11,0,10,8,6,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315924 : Forces 13 101 13 [1,4,11,0,10,8,6,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step222550 : Forces 13 101 12 [1,4,11,0,10,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315923⟩, True.intro⟩, step315924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315925 : Forces 13 101 13 [1,4,0,11,10,8,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step385712 : Forces 13 101 14 [1,4,12,11,10,8,6,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385713 : Forces 13 101 14 [1,4,12,11,10,8,6,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step385714 : Forces 13 101 14 [1,4,12,11,10,8,6,0,3,13,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step315926 : Forces 13 101 13 [1,4,12,11,10,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step385712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385713⟩, True.intro⟩, step385714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315927 : Forces 13 101 13 [1,4,0,11,10,8,6,12,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step315928 : Forces 13 101 13 [1,4,0,11,10,8,6,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step222551 : Forces 13 101 12 [1,4,0,11,10,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315927⟩, True.intro⟩, step315928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222552 : Forces 13 101 12 [1,4,0,0,10,8,6,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222553 : Forces 13 101 12 [1,4,0,0,10,8,6,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step144363 : Forces 13 101 11 [1,4,0,0,10,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222550⟩, step222551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222552⟩, True.intro⟩, step222553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222554 : Forces 13 101 12 [1,4,0,0,0,8,6,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step222555 : Forces 13 101 12 [1,4,11,0,0,8,6,10,3,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step315929 : Forces 13 101 13 [1,4,0,11,0,8,6,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315930 : Forces 13 101 13 [1,4,12,11,0,8,6,10,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step440592 : Forces 13 101 16 [1,4,0,11,12,8,6,10,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440593 : Forces 13 101 16 [1,4,15,11,12,8,6,10,3,0,7,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step440594 : Forces 13 101 16 [1,4,0,11,12,8,6,10,3,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step423020 : Forces 13 101 15 [1,4,0,11,12,8,6,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step440592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385715 : Forces 13 101 14 [1,4,0,11,12,8,6,10,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step423020
  decide +kernel

theorem step315931 : Forces 13 101 13 [1,4,0,11,12,8,6,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385715
  decide +kernel

theorem step315932 : Forces 13 101 13 [1,4,0,11,0,8,6,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step222556 : Forces 13 101 12 [1,4,0,11,0,8,6,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315930⟩, True.intro⟩, step315931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222557 : Forces 13 101 12 [1,4,0,0,11,8,6,10,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step222558 : Forces 13 101 12 [1,4,0,0,0,8,6,10,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144364 : Forces 13 101 11 [1,4,0,0,0,8,6,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222555⟩, step222556⟩, step222557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144365 : Forces 13 101 11 [1,4,0,0,0,8,6,0,3,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x264a0e3cb24318818c2)] ?_
  decide +kernel

theorem step83471 : Forces 13 101 10 [1,4,0,0,0,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144361⟩, step144362⟩, step144363⟩, True.intro⟩, True.intro⟩, step144364⟩, True.intro⟩, step144365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40059 : Forces 13 101 9 [1,4,0,0,0,8,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83471
  decide +kernel

theorem step40060 : Forces 13 101 9 [1,4,0,0,0,0,6,8,3,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf2c518828c2),(769,p 0x14a50f2c91c318818c2),(770,p 0x1a59218c6),(769,p 0x2108)] ?_
  decide +kernel

theorem step40061 : Forces 13 101 9 [1,4,0,0,0,0,6,0,3,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step18027 : Forces 13 101 8 [1,4,0,0,0,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40056⟩, step40057⟩, step40058⟩, step40059⟩, True.intro⟩, step40060⟩, True.intro⟩, step40061⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
