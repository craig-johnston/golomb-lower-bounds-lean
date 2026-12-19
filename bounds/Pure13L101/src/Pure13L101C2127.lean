import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21237 : Forces 13 101 8 [3,0,0,0,1,0,5,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step48501 : Forces 13 101 9 [3,7,0,0,1,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98994 : Forces 13 101 10 [3,7,8,0,1,0,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98995 : Forces 13 101 10 [3,7,8,9,1,0,5,0,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98996 : Forces 13 101 10 [3,7,8,0,1,9,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 15 ?_
  decide +kernel

theorem step252346 : Forces 13 101 12 [3,7,8,0,1,0,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252347 : Forces 13 101 12 [3,7,8,11,1,0,5,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252348 : Forces 13 101 12 [3,7,8,0,1,11,5,9,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252349 : Forces 13 101 12 [3,7,8,0,1,0,5,9,11,0,4,2] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c520628e4c931488e41862083102),(625,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step252350 : Forces 13 101 12 [3,7,8,0,1,0,5,9,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165130 : Forces 13 101 11 [3,7,8,0,1,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step252346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252347⟩, True.intro⟩, step252348⟩, True.intro⟩, True.intro⟩, step252349⟩, step252350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98997 : Forces 13 101 10 [3,7,8,0,1,0,5,9,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165130
  decide +kernel

theorem step252351 : Forces 13 101 12 [3,7,8,0,1,0,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252352 : Forces 13 101 12 [3,7,8,11,1,0,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403566 : Forces 13 101 14 [3,7,8,0,1,11,5,0,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403567 : Forces 13 101 14 [3,7,8,13,1,11,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step403568 : Forces 13 101 14 [3,7,8,0,1,11,5,13,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step403569 : Forces 13 101 14 [3,7,8,0,1,11,5,0,9,13,4,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step348523 : Forces 13 101 13 [3,7,8,0,1,11,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step403566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403568⟩, True.intro⟩, step403569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252353 : Forces 13 101 12 [3,7,8,0,1,11,5,0,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348523
  decide +kernel

theorem step252354 : Forces 13 101 12 [3,7,8,0,1,0,5,11,9,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step252355 : Forces 13 101 12 [3,7,8,0,1,0,5,0,9,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165131 : Forces 13 101 11 [3,7,8,0,1,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step252351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252352⟩, True.intro⟩, step252353⟩, True.intro⟩, step252354⟩, True.intro⟩, step252355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98998 : Forces 13 101 10 [3,7,8,0,1,0,5,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165131
  decide +kernel

theorem step98999 : Forces 13 101 10 [3,7,8,0,1,0,5,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48502 : Forces 13 101 9 [3,7,8,0,1,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98995⟩, True.intro⟩, step98996⟩, True.intro⟩, step98997⟩, step98998⟩, step98999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48503 : Forces 13 101 9 [3,7,0,8,1,0,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(220,p 0x32cb2620e4c831441882c518828c2),(110,p 0x32caa520e44831439882c518828c2),(769,p 0x32caa4a0e44831439882c518820c2),(110,p 0x32caa4a0e44731439882c518820c2),(110,p 0x2a4a52)] ?_
  decide +kernel

theorem step48504 : Forces 13 101 9 [3,7,0,0,1,8,5,0,0,0,4,2] [] Required := by
  refine priced 10001 [(43,p 0x32cb2620e31061882933c718838c2),(427,p 0x32cb2620e29061282913c718838c2),(256,p 0xcaa990838b1c318818c2),(471,p 0xcaa890838b1c318818c2),(256,p 0xca6890838b1c318818c2),(726,p 0x4a52)] ?_
  decide +kernel

theorem step99000 : Forces 13 101 10 [3,7,0,0,1,0,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252356 : Forces 13 101 12 [3,7,9,0,1,0,5,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252357 : Forces 13 101 12 [3,7,9,11,1,0,5,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252358 : Forces 13 101 12 [3,7,9,0,1,11,5,8,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step252359 : Forces 13 101 12 [3,7,9,0,1,0,5,8,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step348524 : Forces 13 101 13 [3,7,9,0,1,0,5,8,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348525 : Forces 13 101 13 [3,7,9,12,1,0,5,8,0,11,4,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step348526 : Forces 13 101 13 [3,7,9,0,1,12,5,8,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step348527 : Forces 13 101 13 [3,7,9,0,1,0,5,8,12,11,4,2] [] Required := by
  refine priced 9996 [(76,p 0x54a31499041882084102),(687,p 0x4c931478a41852082902),(153,p 0x4c831478a41852082902)] ?_
  decide +kernel

theorem step252360 : Forces 13 101 12 [3,7,9,0,1,0,5,8,0,11,4,2] [] Required := by
  refine splitGap ?_ step348524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348525⟩, True.intro⟩, step348526⟩, True.intro⟩, True.intro⟩, step348527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165132 : Forces 13 101 11 [3,7,9,0,1,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step252356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252357⟩, True.intro⟩, step252358⟩, True.intro⟩, True.intro⟩, step252359⟩, step252360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99001 : Forces 13 101 10 [3,7,9,0,1,0,5,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165132
  decide +kernel

theorem step99002 : Forces 13 101 10 [3,7,0,9,1,0,5,8,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99003 : Forces 13 101 10 [3,7,0,0,1,9,5,8,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99004 : Forces 13 101 10 [3,7,0,0,1,0,5,8,9,0,4,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99005 : Forces 13 101 10 [3,7,0,0,1,0,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48505 : Forces 13 101 9 [3,7,0,0,1,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step99000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99001⟩, step99002⟩, True.intro⟩, step99003⟩, True.intro⟩, True.intro⟩, step99004⟩, step99005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99006 : Forces 13 101 10 [3,7,0,0,1,0,5,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252361 : Forces 13 101 12 [3,7,9,0,1,0,5,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252362 : Forces 13 101 12 [3,7,9,11,1,0,5,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252363 : Forces 13 101 12 [3,7,9,0,1,11,5,0,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step252364 : Forces 13 101 12 [3,7,9,0,1,0,5,11,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252365 : Forces 13 101 12 [3,7,9,0,1,0,5,0,8,11,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step165133 : Forces 13 101 11 [3,7,9,0,1,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step252361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252362⟩, True.intro⟩, step252363⟩, True.intro⟩, step252364⟩, True.intro⟩, step252365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99007 : Forces 13 101 10 [3,7,9,0,1,0,5,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165133
  decide +kernel

theorem step99008 : Forces 13 101 10 [3,7,0,9,1,0,5,0,8,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99009 : Forces 13 101 10 [3,7,0,0,1,9,5,0,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99010 : Forces 13 101 10 [3,7,0,0,1,0,5,9,8,0,4,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99011 : Forces 13 101 10 [3,7,0,0,1,0,5,0,8,9,4,2] [] Required := by
  refine priced 10001 [(625,p 0x64a41c890628f2c518828c2),(313,p 0x4c841c78e628d2c318818c2),(312,p 0x4c841c78e628d1c318818c2),(625,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48506 : Forces 13 101 9 [3,7,0,0,1,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step99006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99007⟩, step99008⟩, True.intro⟩, step99009⟩, True.intro⟩, step99010⟩, True.intro⟩, step99011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99012 : Forces 13 101 10 [3,7,0,0,1,0,5,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step99013 : Forces 13 101 10 [3,7,9,0,1,0,5,0,0,8,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x32990838f1cc5162906),(1666,p 0x9a2420e3463142908),(1667,p 0x4210)] ?_
  decide +kernel

theorem step99014 : Forces 13 101 10 [3,7,0,9,1,0,5,0,0,8,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99015 : Forces 13 101 10 [3,7,0,0,1,9,5,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step99016 : Forces 13 101 10 [3,7,0,0,1,0,5,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step99017 : Forces 13 101 10 [3,7,0,0,1,0,5,0,9,8,4,2] [] Required := by
  refine priced 10001 [(625,p 0x64a41c890628f2c518828c2),(313,p 0x4c841c78e628d2c318818c2),(312,p 0x4c841c78e628d1c318818c2),(625,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48507 : Forces 13 101 9 [3,7,0,0,1,0,5,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step99012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99013⟩, step99014⟩, True.intro⟩, step99015⟩, True.intro⟩, step99016⟩, step99017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21238 : Forces 13 101 8 [3,7,0,0,1,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48502⟩, step48503⟩, True.intro⟩, step48504⟩, True.intro⟩, step48505⟩, step48506⟩, step48507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48508 : Forces 13 101 9 [3,0,7,0,1,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step99018 : Forces 13 101 10 [3,8,7,0,1,0,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step99019 : Forces 13 101 10 [3,8,7,9,1,0,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step99020 : Forces 13 101 10 [3,8,7,0,1,9,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 15 ?_
  decide +kernel

theorem step165134 : Forces 13 101 11 [3,8,7,0,1,0,5,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165135 : Forces 13 101 11 [3,8,7,10,1,0,5,9,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165136 : Forces 13 101 11 [3,8,7,0,1,10,5,9,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step165137 : Forces 13 101 11 [3,8,7,0,1,0,5,9,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165138 : Forces 13 101 11 [3,8,7,0,1,0,5,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step99021 : Forces 13 101 10 [3,8,7,0,1,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step165134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165135⟩, True.intro⟩, step165136⟩, True.intro⟩, True.intro⟩, step165137⟩, step165138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165139 : Forces 13 101 11 [3,8,7,0,1,0,5,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step165140 : Forces 13 101 11 [3,8,7,10,1,0,5,0,9,0,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165141 : Forces 13 101 11 [3,8,7,0,1,10,5,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step165142 : Forces 13 101 11 [3,8,7,0,1,0,5,10,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step165143 : Forces 13 101 11 [3,8,7,0,1,0,5,0,9,10,4,2] [] Required := by
  refine priced 10000 [(588,p 0x32520e44831478a41852082902),(588,p 0x992838f1cc51a2906),(589,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step99022 : Forces 13 101 10 [3,8,7,0,1,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step165139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165140⟩, True.intro⟩, step165141⟩, True.intro⟩, step165142⟩, True.intro⟩, step165143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99023 : Forces 13 101 10 [3,8,7,0,1,0,5,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48509 : Forces 13 101 9 [3,8,7,0,1,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step99018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99019⟩, True.intro⟩, step99020⟩, True.intro⟩, step99021⟩, step99022⟩, step99023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48510 : Forces 13 101 9 [3,0,7,8,1,0,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48511 : Forces 13 101 9 [3,0,7,0,1,8,5,0,0,0,4,2] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step99024 : Forces 13 101 10 [3,0,7,0,1,0,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step165144 : Forces 13 101 11 [3,9,7,0,1,0,5,8,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165145 : Forces 13 101 11 [3,9,7,10,1,0,5,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step165146 : Forces 13 101 11 [3,9,7,0,1,10,5,8,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step165147 : Forces 13 101 11 [3,9,7,0,1,0,5,8,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165148 : Forces 13 101 11 [3,9,7,0,1,0,5,8,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step99025 : Forces 13 101 10 [3,9,7,0,1,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step165144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165145⟩, True.intro⟩, step165146⟩, True.intro⟩, True.intro⟩, step165147⟩, step165148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99026 : Forces 13 101 10 [3,0,7,9,1,0,5,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step99027 : Forces 13 101 10 [3,0,7,0,1,9,5,8,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step99028 : Forces 13 101 10 [3,0,7,0,1,0,5,8,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step99029 : Forces 13 101 10 [3,0,7,0,1,0,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48512 : Forces 13 101 9 [3,0,7,0,1,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step99024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step99025⟩, True.intro⟩, step99026⟩, True.intro⟩, step99027⟩, True.intro⟩, True.intro⟩, step99028⟩, step99029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48513 : Forces 13 101 9 [3,0,7,0,1,0,5,0,8,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48514 : Forces 13 101 9 [3,0,7,0,1,0,5,0,0,8,4,2] [] Required := by
  refine priced 10000 [(588,p 0x1964b41c890628f1883162882),(588,p 0x194c841c78e628b14830e1882),(589,p 0x4d121071e398a14840e1882),(588,p 0x84201084)] ?_
  decide +kernel

theorem step21239 : Forces 13 101 8 [3,0,7,0,1,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48509⟩, True.intro⟩, step48510⟩, True.intro⟩, step48511⟩, True.intro⟩, step48512⟩, step48513⟩, step48514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21240 : Forces 13 101 8 [3,0,0,7,1,0,5,0,0,0,4,2] [] Required := by
  refine priced 9997 [(196,p 0x65964c41c990628831079a2882),(588,p 0x65964a41c89062883106962882),(196,p 0x6594c841c88e62873106962082),(589,p 0xa5281084)] ?_
  decide +kernel

theorem step21241 : Forces 13 101 8 [3,0,0,0,1,7,5,0,0,0,4,2] [] Required := by
  refine priced 10007 [(330,p 0x65964c41c620c31052679e3882),(28,p 0x6594c941c4a0c25051e79e3882),(152,p 0x1965321071e38e1882),(587,p 0x194d321071638e1882),(153,p 0x194d121071638e1082),(764,p 0x1525291638e1082)] ?_
  decide +kernel

theorem step48515 : Forces 13 101 9 [3,0,0,0,1,0,5,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step99030 : Forces 13 101 10 [3,8,0,0,1,0,5,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165149 : Forces 13 101 11 [3,8,9,0,1,0,5,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165150 : Forces 13 101 11 [3,8,9,10,1,0,5,7,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165151 : Forces 13 101 11 [3,8,9,0,1,10,5,7,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step165152 : Forces 13 101 11 [3,8,9,0,1,0,5,7,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step403570 : Forces 13 101 14 [3,8,9,0,1,0,5,7,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step403571 : Forces 13 101 14 [3,8,9,13,1,0,5,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step403572 : Forces 13 101 14 [3,8,9,0,1,13,5,7,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403573 : Forces 13 101 14 [3,8,9,0,1,0,5,7,13,10,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step348528 : Forces 13 101 13 [3,8,9,0,1,0,5,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step403570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403571⟩, True.intro⟩, step403572⟩, True.intro⟩, True.intro⟩, step403573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252366 : Forces 13 101 12 [3,8,9,0,1,0,5,7,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step348528
  decide +kernel

theorem step165153 : Forces 13 101 11 [3,8,9,0,1,0,5,7,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step252366
  decide +kernel

theorem step99031 : Forces 13 101 10 [3,8,9,0,1,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step165149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165150⟩, True.intro⟩, step165151⟩, True.intro⟩, True.intro⟩, step165152⟩, step165153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99032 : Forces 13 101 10 [3,8,0,9,1,0,5,7,0,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x1964c4a04a4e4c8314418834518828c2),(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x1964b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step99033 : Forces 13 101 10 [3,8,0,0,1,9,5,7,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0524e25261292913c618830c2),(2,p 0x32992940b1c318818c2),(3,p 0x6494a458e18c4),(6,p 0x4a52)] ?_
  decide +kernel

theorem step99034 : Forces 13 101 10 [3,8,0,0,1,0,5,7,9,0,4,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99035 : Forces 13 101 10 [3,8,0,0,1,0,5,7,0,9,4,2] [] Required := by
  refine priced 10002 [(370,p 0xc98940c49c99262913c518828c2),(371,p 0xc98940c49c890629134518828c2),(370,p 0x94a478e628b1c318818c2)] ?_
  decide +kernel

theorem step48516 : Forces 13 101 9 [3,8,0,0,1,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step99030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99031⟩, step99032⟩, True.intro⟩, step99033⟩, True.intro⟩, True.intro⟩, step99034⟩, step99035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48517 : Forces 13 101 9 [3,0,8,0,1,0,5,7,0,0,4,2] [] Required := by
  refine priced 5002 [(349,p 0x32c98940c49c99262911c83162882),(116,p 0x6494a478e628b14830e1882),(465,p 0xa5281084)] ?_
  decide +kernel

theorem step48518 : Forces 13 101 9 [3,0,0,8,1,0,5,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step48519 : Forces 13 101 9 [3,0,0,0,1,8,5,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step48520 : Forces 13 101 9 [3,0,0,0,1,0,5,7,8,0,4,2] [] Required := by
  refine priced 10002 [(217,p 0x326292314814a39324c51e5962882),(653,p 0x19314918a41320c51e5962882),(217,p 0x19314918a41320c51e58e1882)] ?_
  decide +kernel

theorem step48521 : Forces 13 101 9 [3,0,0,0,1,0,5,7,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step21242 : Forces 13 101 8 [3,0,0,0,1,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step48515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48516⟩, step48517⟩, step48518⟩, True.intro⟩, step48519⟩, True.intro⟩, True.intro⟩, step48520⟩, step48521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21243 : Forces 13 101 8 [3,0,0,0,1,0,5,0,7,0,4,2] [] Required := by
  refine priced 9998 [(114,p 0x64c524c98839324c51e79e3882),(341,p 0x64c524c98839324c51e79a2882),(113,p 0x64c524c94839324c51e79a2882),(568,p 0x64c524992838f1cc51658e1882)] ?_
  decide +kernel

theorem step21244 : Forces 13 101 8 [3,0,0,0,1,0,5,0,0,7,4,2] [] Required := by
  refine priced 9998 [(385,p 0x32c98839120c51e6962882),(384,p 0x32c94839120c51e6962882),(769,p 0x2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step9823 : Forces 13 101 7 [3,0,0,0,1,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21238⟩, step21239⟩, step21240⟩, True.intro⟩, step21241⟩, True.intro⟩, step21242⟩, step21243⟩, step21244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3861 : Forces 13 101 6 [3,0,0,0,1,0,5,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9823
  decide +kernel

end Pure13L101
