import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45158 : Forces 13 101 9 [2,1,0,0,0,0,7,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45159 : Forces 13 101 9 [2,1,8,0,0,0,7,0,5,0,6,4] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c9a268a41852082902),(790,p 0x3262924c941c89e58841842082102),(263,p 0x3252924c941c89e58841842082102),(526,p 0x529421081a294a),(527,p 0x294a)] ?_
  decide +kernel

theorem step93131 : Forces 13 101 10 [2,1,0,8,0,0,7,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93132 : Forces 13 101 10 [2,1,9,8,0,0,7,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237996 : Forces 13 101 12 [2,1,0,8,9,0,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237997 : Forces 13 101 12 [2,1,11,8,9,0,7,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333340 : Forces 13 101 13 [2,1,0,8,9,11,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333341 : Forces 13 101 13 [2,1,12,8,9,11,7,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step333342 : Forces 13 101 13 [2,1,0,8,9,11,7,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333343 : Forces 13 101 13 [2,1,0,8,9,11,7,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step237998 : Forces 13 101 12 [2,1,0,8,9,11,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333342⟩, True.intro⟩, step333343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237999 : Forces 13 101 12 [2,1,0,8,9,0,7,11,5,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step238000 : Forces 13 101 12 [2,1,0,8,9,0,7,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step156071 : Forces 13 101 11 [2,1,0,8,9,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237997⟩, True.intro⟩, True.intro⟩, step237998⟩, True.intro⟩, step237999⟩, True.intro⟩, step238000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93133 : Forces 13 101 10 [2,1,0,8,9,0,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156071
  decide +kernel

theorem step238001 : Forces 13 101 12 [2,1,0,8,0,9,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238002 : Forces 13 101 12 [2,1,11,8,0,9,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step333344 : Forces 13 101 13 [2,1,0,8,11,9,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333345 : Forces 13 101 13 [2,1,12,8,11,9,7,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step333346 : Forces 13 101 13 [2,1,0,8,11,9,7,12,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step333347 : Forces 13 101 13 [2,1,0,8,11,9,7,0,5,12,6,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step238003 : Forces 13 101 12 [2,1,0,8,11,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333346⟩, True.intro⟩, step333347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238004 : Forces 13 101 12 [2,1,0,8,0,9,7,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step238005 : Forces 13 101 12 [2,1,0,8,0,9,7,0,5,11,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step156072 : Forces 13 101 11 [2,1,0,8,0,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step238001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238002⟩, True.intro⟩, step238003⟩, True.intro⟩, True.intro⟩, step238004⟩, True.intro⟩, step238005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93134 : Forces 13 101 10 [2,1,0,8,0,9,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156072
  decide +kernel

theorem step93135 : Forces 13 101 10 [2,1,0,8,0,0,7,9,5,0,6,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc98a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step93136 : Forces 13 101 10 [2,1,0,8,0,0,7,0,5,9,6,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45160 : Forces 13 101 9 [2,1,0,8,0,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93132⟩, True.intro⟩, step93133⟩, step93134⟩, True.intro⟩, step93135⟩, True.intro⟩, step93136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93137 : Forces 13 101 10 [2,1,0,0,8,0,7,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93138 : Forces 13 101 10 [2,1,9,0,8,0,7,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step238006 : Forces 13 101 12 [2,1,0,9,8,0,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238007 : Forces 13 101 12 [2,1,11,9,8,0,7,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333348 : Forces 13 101 13 [2,1,0,9,8,11,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333349 : Forces 13 101 13 [2,1,12,9,8,11,7,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step333350 : Forces 13 101 13 [2,1,0,9,8,11,7,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step333351 : Forces 13 101 13 [2,1,0,9,8,11,7,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step238008 : Forces 13 101 12 [2,1,0,9,8,11,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333350⟩, True.intro⟩, step333351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238009 : Forces 13 101 12 [2,1,0,9,8,0,7,11,5,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step238010 : Forces 13 101 12 [2,1,0,9,8,0,7,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step156073 : Forces 13 101 11 [2,1,0,9,8,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step238006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238007⟩, True.intro⟩, True.intro⟩, step238008⟩, True.intro⟩, step238009⟩, True.intro⟩, step238010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93139 : Forces 13 101 10 [2,1,0,9,8,0,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156073
  decide +kernel

theorem step238011 : Forces 13 101 12 [2,1,0,0,8,9,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395971 : Forces 13 101 14 [2,1,11,0,8,9,7,0,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395972 : Forces 13 101 14 [2,1,11,13,8,9,7,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step443279 : Forces 13 101 16 [2,1,11,0,8,9,7,13,5,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443280 : Forces 13 101 16 [2,1,11,15,8,9,7,13,5,0,6,4] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step443281 : Forces 13 101 16 [2,1,11,0,8,9,7,13,5,15,6,4] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step429083 : Forces 13 101 15 [2,1,11,0,8,9,7,13,5,0,6,4] [] Required := by
  refine splitGap ?_ step443279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395973 : Forces 13 101 14 [2,1,11,0,8,9,7,13,5,0,6,4] [] Required := by
  refine advance 0 3 ?_ step429083
  decide +kernel

theorem step395974 : Forces 13 101 14 [2,1,11,0,8,9,7,0,5,13,6,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step333352 : Forces 13 101 13 [2,1,11,0,8,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step395971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395973⟩, True.intro⟩, step395974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238012 : Forces 13 101 12 [2,1,11,0,8,9,7,0,5,0,6,4] [] Required := by
  refine advance 1 3 ?_ step333352
  decide +kernel

theorem step333353 : Forces 13 101 13 [2,1,0,11,8,9,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333354 : Forces 13 101 13 [2,1,12,11,8,9,7,0,5,0,6,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step333355 : Forces 13 101 13 [2,1,0,11,8,9,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step333356 : Forces 13 101 13 [2,1,0,11,8,9,7,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step238013 : Forces 13 101 12 [2,1,0,11,8,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333355⟩, True.intro⟩, step333356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238014 : Forces 13 101 12 [2,1,0,0,8,9,7,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step238015 : Forces 13 101 12 [2,1,0,0,8,9,7,0,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step156074 : Forces 13 101 11 [2,1,0,0,8,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step238011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238012⟩, step238013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238014⟩, True.intro⟩, step238015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93140 : Forces 13 101 10 [2,1,0,0,8,9,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156074
  decide +kernel

theorem step93141 : Forces 13 101 10 [2,1,0,0,8,0,7,9,5,0,6,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step93142 : Forces 13 101 10 [2,1,0,0,8,0,7,0,5,9,6,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45161 : Forces 13 101 9 [2,1,0,0,8,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93138⟩, step93139⟩, True.intro⟩, step93140⟩, True.intro⟩, step93141⟩, True.intro⟩, step93142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93143 : Forces 13 101 10 [2,1,0,0,0,8,7,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step93144 : Forces 13 101 10 [2,1,9,0,0,8,7,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step238016 : Forces 13 101 12 [2,1,0,9,0,8,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238017 : Forces 13 101 12 [2,1,11,9,0,8,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step333357 : Forces 13 101 13 [2,1,0,9,11,8,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333358 : Forces 13 101 13 [2,1,12,9,11,8,7,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333359 : Forces 13 101 13 [2,1,0,9,11,8,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step333360 : Forces 13 101 13 [2,1,0,9,11,8,7,0,5,12,6,4] [] Required := by
  refine priced 10002 [(833,p 0x54941c4a0c24418820c2),(834,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step238018 : Forces 13 101 12 [2,1,0,9,11,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333359⟩, True.intro⟩, step333360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333361 : Forces 13 101 13 [2,1,0,9,0,8,7,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333362 : Forces 13 101 13 [2,1,12,9,0,8,7,11,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step395975 : Forces 13 101 14 [2,1,0,9,12,8,7,11,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395976 : Forces 13 101 14 [2,1,13,9,12,8,7,11,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step395977 : Forces 13 101 14 [2,1,0,9,12,8,7,11,5,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step333363 : Forces 13 101 13 [2,1,0,9,12,8,7,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step395975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333364 : Forces 13 101 13 [2,1,0,9,0,8,7,11,5,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step238019 : Forces 13 101 12 [2,1,0,9,0,8,7,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step333361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333362⟩, True.intro⟩, step333363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238020 : Forces 13 101 12 [2,1,0,9,0,8,7,0,5,11,6,4] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step156075 : Forces 13 101 11 [2,1,0,9,0,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step238016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238017⟩, True.intro⟩, step238018⟩, True.intro⟩, True.intro⟩, step238019⟩, True.intro⟩, step238020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93145 : Forces 13 101 10 [2,1,0,9,0,8,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156075
  decide +kernel

theorem step238021 : Forces 13 101 12 [2,1,0,0,9,8,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395978 : Forces 13 101 14 [2,1,11,0,9,8,7,0,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395979 : Forces 13 101 14 [2,1,11,13,9,8,7,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step395980 : Forces 13 101 14 [2,1,11,0,9,8,7,13,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step395981 : Forces 13 101 14 [2,1,11,0,9,8,7,0,5,13,6,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step333365 : Forces 13 101 13 [2,1,11,0,9,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step395978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395980⟩, True.intro⟩, step395981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238022 : Forces 13 101 12 [2,1,11,0,9,8,7,0,5,0,6,4] [] Required := by
  refine advance 1 3 ?_ step333365
  decide +kernel

theorem step333366 : Forces 13 101 13 [2,1,0,11,9,8,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333367 : Forces 13 101 13 [2,1,12,11,9,8,7,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333368 : Forces 13 101 13 [2,1,0,11,9,8,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step333369 : Forces 13 101 13 [2,1,0,11,9,8,7,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step238023 : Forces 13 101 12 [2,1,0,11,9,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333368⟩, True.intro⟩, step333369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333370 : Forces 13 101 13 [2,1,0,0,9,8,7,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333371 : Forces 13 101 13 [2,1,12,0,9,8,7,11,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333372 : Forces 13 101 13 [2,1,0,12,9,8,7,11,5,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333373 : Forces 13 101 13 [2,1,0,0,9,8,7,11,5,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step238024 : Forces 13 101 12 [2,1,0,0,9,8,7,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step333370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333371⟩, step333372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238025 : Forces 13 101 12 [2,1,0,0,9,8,7,0,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step156076 : Forces 13 101 11 [2,1,0,0,9,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step238021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238022⟩, step238023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238024⟩, True.intro⟩, step238025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93146 : Forces 13 101 10 [2,1,0,0,9,8,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156076
  decide +kernel

theorem step93147 : Forces 13 101 10 [2,1,0,0,0,8,7,9,5,0,6,4] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40b51c528c4d134618830c2),(889,p 0x64c524529044d24418820c2),(222,p 0x325a923cd24418820c2),(223,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step93148 : Forces 13 101 10 [2,1,0,0,0,8,7,0,5,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step45162 : Forces 13 101 9 [2,1,0,0,0,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93144⟩, step93145⟩, step93146⟩, True.intro⟩, True.intro⟩, step93147⟩, True.intro⟩, step93148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45163 : Forces 13 101 9 [2,1,0,0,0,0,7,8,5,0,6,4] [] Required := by
  refine priced 9999 [(278,p 0x326292314816a3934cf2c518828c2),(139,p 0x326292314816a39344f2c518828c2),(416,p 0x3262922d4814a39344f2c518828c2),(278,p 0xc96a4933cb24418820c2),(278,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step45164 : Forces 13 101 9 [2,1,0,0,0,0,7,0,5,8,6,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step19981 : Forces 13 101 8 [2,1,0,0,0,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step45158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45159⟩, step45160⟩, step45161⟩, step45162⟩, True.intro⟩, step45163⟩, True.intro⟩, step45164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45165 : Forces 13 101 9 [2,1,0,0,0,0,0,7,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step45166 : Forces 13 101 9 [2,1,8,0,0,0,0,7,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step45167 : Forces 13 101 9 [2,1,0,8,0,0,0,7,5,0,6,4] [] Required := by
  refine priced 9998 [(725,p 0x32629231482a9a239482c518828c2),(289,p 0x3262922d482699e31482c518828c2),(145,p 0x1729492689a294824418820c2)] ?_
  decide +kernel

theorem step45168 : Forces 13 101 9 [2,1,0,0,8,0,0,7,5,0,6,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step93149 : Forces 13 101 10 [2,1,0,0,0,8,0,7,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93150 : Forces 13 101 10 [2,1,9,0,0,8,0,7,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step238026 : Forces 13 101 12 [2,1,0,9,0,8,0,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238027 : Forces 13 101 12 [2,1,11,9,0,8,0,7,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step238028 : Forces 13 101 12 [2,1,0,9,11,8,0,7,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step238029 : Forces 13 101 12 [2,1,0,9,0,8,11,7,5,0,6,4] [] Required := by
  refine priced 10001 [(472,p 0x64c5246290294726394834618828c2),(754,p 0x32629229481e314824418820c2),(95,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step238030 : Forces 13 101 12 [2,1,0,9,0,8,0,7,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156077 : Forces 13 101 11 [2,1,0,9,0,8,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step238026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238027⟩, True.intro⟩, step238028⟩, True.intro⟩, step238029⟩, True.intro⟩, True.intro⟩, step238030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93151 : Forces 13 101 10 [2,1,0,9,0,8,0,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156077
  decide +kernel

theorem step93152 : Forces 13 101 10 [2,1,0,0,9,8,0,7,5,0,6,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step93153 : Forces 13 101 10 [2,1,0,0,0,8,9,7,5,0,6,4] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40b51c528c4d134618830c2),(889,p 0x64c524529044d24418820c2),(222,p 0x325a923cd24418820c2),(223,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step93154 : Forces 13 101 10 [2,1,0,0,0,8,0,7,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45169 : Forces 13 101 9 [2,1,0,0,0,8,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step93149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93150⟩, step93151⟩, step93152⟩, True.intro⟩, step93153⟩, True.intro⟩, True.intro⟩, step93154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45170 : Forces 13 101 9 [2,1,0,0,0,0,8,7,5,0,6,4] [] Required := by
  refine priced 9999 [(278,p 0x326292314816a3934cf2c518828c2),(139,p 0x326292314816a39344f2c518828c2),(416,p 0x3262922d4814a39344f2c518828c2),(278,p 0xc96a4933cb24418820c2),(278,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step45171 : Forces 13 101 9 [2,1,0,0,0,0,0,7,5,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step19982 : Forces 13 101 8 [2,1,0,0,0,0,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step45165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45166⟩, step45167⟩, step45168⟩, step45169⟩, step45170⟩, True.intro⟩, True.intro⟩, step45171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19983 : Forces 13 101 8 [2,1,0,0,0,0,0,0,5,7,6,4] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step9029 : Forces 13 101 7 [2,1,0,0,0,0,0,0,0,5,0,4] [6] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f2c518828c2),(1,p 0x3262d46534d13cd24418820c2),(1,p 0x3262d44d344f34b1c318818c2)] ?_
  decide +kernel

theorem step9030 : Forces 13 101 7 [2,1,6,0,0,0,0,0,0,5,0,4] [] Required := by
  refine priced 5 [(1,p 0x19316a2eaa289e58841842082102)] ?_
  decide +kernel

theorem step19984 : Forces 13 101 8 [2,1,0,6,0,0,0,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step19985 : Forces 13 101 8 [2,1,7,6,0,0,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step19986 : Forces 13 101 8 [2,1,0,6,7,0,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(270,p 0xc98b519655448314398834518828c2),(541,p 0xc98b5195d544831439882c518828c2),(203,p 0xc98b51955344831439882c518828c2),(67,p 0xc98b51955344731439882c518828c2),(541,p 0x64c5a89a279a318a),(67,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step45172 : Forces 13 101 9 [2,1,0,6,0,7,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45173 : Forces 13 101 9 [2,1,8,6,0,7,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step45174 : Forces 13 101 9 [2,1,0,6,8,7,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step93155 : Forces 13 101 10 [2,1,0,6,0,7,8,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step93156 : Forces 13 101 10 [2,1,9,6,0,7,8,0,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step93157 : Forces 13 101 10 [2,1,0,6,9,7,8,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step93158 : Forces 13 101 10 [2,1,0,6,0,7,8,9,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step93159 : Forces 13 101 10 [2,1,0,6,0,7,8,0,9,5,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step156078 : Forces 13 101 11 [2,1,0,6,0,7,8,0,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156079 : Forces 13 101 11 [2,1,10,6,0,7,8,0,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156080 : Forces 13 101 11 [2,1,0,6,10,7,8,0,0,5,9,4] [] Required := by
  refine priced 17 [(1,p 0x6592907128308414420834618828c2),(1,p 0x1954841c420c24418820c2)] ?_
  decide +kernel

theorem step156081 : Forces 13 101 11 [2,1,0,6,0,7,8,10,0,5,9,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step156082 : Forces 13 101 11 [2,1,0,6,0,7,8,0,10,5,9,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93160 : Forces 13 101 10 [2,1,0,6,0,7,8,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step156078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156079⟩, True.intro⟩, step156080⟩, True.intro⟩, True.intro⟩, step156081⟩, step156082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45175 : Forces 13 101 9 [2,1,0,6,0,7,8,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step93155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93156⟩, True.intro⟩, step93157⟩, True.intro⟩, True.intro⟩, step93158⟩, step93159⟩, True.intro⟩, step93160⟩, True.intro⟩
  decide +kernel

theorem step93161 : Forces 13 101 10 [2,1,0,6,0,7,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93162 : Forces 13 101 10 [2,1,9,6,0,7,0,8,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a099273111ca40a51852882942),(1,p 0x64c5a8c92941320e61e3148),(1,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step93163 : Forces 13 101 10 [2,1,0,6,9,7,0,8,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93164 : Forces 13 101 10 [2,1,0,6,0,7,9,8,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(208,p 0x19316a32525025271e314824418820c2),(625,p 0xc98b51729281e314824418820c2)] ?_
  decide +kernel

theorem step93165 : Forces 13 101 10 [2,1,0,6,0,7,0,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156083 : Forces 13 101 11 [2,1,0,6,0,7,0,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156084 : Forces 13 101 11 [2,1,10,6,0,7,0,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156085 : Forces 13 101 11 [2,1,0,6,10,7,0,8,0,5,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step156086 : Forces 13 101 11 [2,1,0,6,0,7,10,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step156087 : Forces 13 101 11 [2,1,0,6,0,7,0,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step93166 : Forces 13 101 10 [2,1,0,6,0,7,0,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step156083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156084⟩, True.intro⟩, step156085⟩, True.intro⟩, step156086⟩, True.intro⟩, step156087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45176 : Forces 13 101 9 [2,1,0,6,0,7,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93162⟩, True.intro⟩, step93163⟩, True.intro⟩, step93164⟩, True.intro⟩, step93165⟩, True.intro⟩, step93166⟩, True.intro⟩
  decide +kernel

theorem step45177 : Forces 13 101 9 [2,1,0,6,0,7,0,0,8,5,0,4] [] Required := by
  refine priced 10002 [(408,p 0x64c5a862d265524e622394834618828c2),(102,p 0x64c5a862d25d320e61e394824418820c2),(612,p 0x64c5a862d255320e61e394824418820c2),(102,p 0x64c5a862d255320e61a314824418820c2),(103,p 0x64c5a862d255120e61a314824418820c2)] ?_
  decide +kernel

theorem step93167 : Forces 13 101 10 [2,1,0,6,0,7,0,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93168 : Forces 13 101 10 [2,1,9,6,0,7,0,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156088 : Forces 13 101 11 [2,1,0,6,9,7,0,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step156089 : Forces 13 101 11 [2,1,10,6,9,7,0,0,0,5,8,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step156090 : Forces 13 101 11 [2,1,0,6,9,7,10,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156091 : Forces 13 101 11 [2,1,0,6,9,7,0,10,0,5,8,4] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step156092 : Forces 13 101 11 [2,1,0,6,9,7,0,0,10,5,8,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step93169 : Forces 13 101 10 [2,1,0,6,9,7,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156090⟩, step156091⟩, step156092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156093 : Forces 13 101 11 [2,1,0,6,0,7,9,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156094 : Forces 13 101 11 [2,1,10,6,0,7,9,0,0,5,8,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step156095 : Forces 13 101 11 [2,1,0,6,10,7,9,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step238031 : Forces 13 101 12 [2,1,0,6,0,7,9,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238032 : Forces 13 101 12 [2,1,11,6,0,7,9,10,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238033 : Forces 13 101 12 [2,1,0,6,11,7,9,10,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238034 : Forces 13 101 12 [2,1,0,6,0,7,9,10,11,5,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step156096 : Forces 13 101 11 [2,1,0,6,0,7,9,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step238031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238032⟩, True.intro⟩, step238033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156097 : Forces 13 101 11 [2,1,0,6,0,7,9,0,10,5,8,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step93170 : Forces 13 101 10 [2,1,0,6,0,7,9,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156094⟩, True.intro⟩, step156095⟩, True.intro⟩, True.intro⟩, step156096⟩, step156097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156098 : Forces 13 101 11 [2,1,0,6,0,7,0,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156099 : Forces 13 101 11 [2,1,10,6,0,7,0,9,0,5,8,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step156100 : Forces 13 101 11 [2,1,0,6,10,7,0,9,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156101 : Forces 13 101 11 [2,1,0,6,0,7,10,9,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156102 : Forces 13 101 11 [2,1,0,6,0,7,0,9,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93171 : Forces 13 101 10 [2,1,0,6,0,7,0,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step156098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156099⟩, True.intro⟩, step156100⟩, True.intro⟩, step156101⟩, True.intro⟩, step156102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93172 : Forces 13 101 10 [2,1,0,6,0,7,0,0,9,5,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45178 : Forces 13 101 9 [2,1,0,6,0,7,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step93167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93168⟩, True.intro⟩, step93169⟩, True.intro⟩, step93170⟩, step93171⟩, step93172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19987 : Forces 13 101 8 [2,1,0,6,0,7,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45173⟩, True.intro⟩, step45174⟩, True.intro⟩, step45175⟩, step45176⟩, step45177⟩, True.intro⟩, step45178⟩, True.intro⟩
  decide +kernel

end Pure13L101
