import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94005 : Forces 13 101 10 [3,1,0,0,0,0,8,0,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step94006 : Forces 13 101 10 [3,1,9,0,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step158097 : Forces 13 101 11 [3,1,0,9,0,0,8,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158098 : Forces 13 101 11 [3,1,10,9,0,0,8,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step158099 : Forces 13 101 11 [3,1,0,9,10,0,8,0,6,0,2,5] [] Required := by
  refine priced 10000 [(417,p 0x19314932520e4c831439882c518828c2),(416,p 0x1931492e4a0e4c731439882c518828c2),(417,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step241469 : Forces 13 101 12 [3,1,0,9,0,10,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241470 : Forces 13 101 12 [3,1,11,9,0,10,8,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step336967 : Forces 13 101 13 [3,1,0,9,11,10,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336968 : Forces 13 101 13 [3,1,12,9,11,10,8,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step336969 : Forces 13 101 13 [3,1,0,9,11,10,8,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336970 : Forces 13 101 13 [3,1,0,9,11,10,8,0,6,12,2,5] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step241471 : Forces 13 101 12 [3,1,0,9,11,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336969⟩, True.intro⟩, step336970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336971 : Forces 13 101 13 [3,1,0,9,0,10,8,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336972 : Forces 13 101 13 [3,1,12,9,0,10,8,11,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step397563 : Forces 13 101 14 [3,1,0,9,12,10,8,11,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397564 : Forces 13 101 14 [3,1,13,9,12,10,8,11,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397565 : Forces 13 101 14 [3,1,0,9,12,10,8,11,6,13,2,5] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step336973 : Forces 13 101 13 [3,1,0,9,12,10,8,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step397563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336974 : Forces 13 101 13 [3,1,0,9,0,10,8,11,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step241472 : Forces 13 101 12 [3,1,0,9,0,10,8,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step336971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336972⟩, True.intro⟩, step336973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241473 : Forces 13 101 12 [3,1,0,9,0,10,8,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158100 : Forces 13 101 11 [3,1,0,9,0,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241470⟩, True.intro⟩, step241471⟩, True.intro⟩, True.intro⟩, step241472⟩, True.intro⟩, step241473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158101 : Forces 13 101 11 [3,1,0,9,0,0,8,10,6,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40a51c9a239482c518828c2),(2,p 0xc98a48c5209a239482c518828c2),(1,p 0x64b52489a294824418820c2)] ?_
  decide +kernel

theorem step158102 : Forces 13 101 11 [3,1,0,9,0,0,8,0,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step94007 : Forces 13 101 10 [3,1,0,9,0,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158098⟩, True.intro⟩, step158099⟩, step158100⟩, True.intro⟩, step158101⟩, True.intro⟩, step158102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158103 : Forces 13 101 11 [3,1,0,0,9,0,8,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158104 : Forces 13 101 11 [3,1,10,0,9,0,8,0,6,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x1931492a4a0e44731468a41852082902),(1053,p 0x193149264a0e44731458841842082102),(1579,p 0x8420318c)] ?_
  decide +kernel

theorem step241474 : Forces 13 101 12 [3,1,0,10,9,0,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241475 : Forces 13 101 12 [3,1,11,10,9,0,8,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step241476 : Forces 13 101 12 [3,1,0,10,9,11,8,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241477 : Forces 13 101 12 [3,1,0,10,9,0,8,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step241478 : Forces 13 101 12 [3,1,0,10,9,0,8,0,6,11,2,5] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step158105 : Forces 13 101 11 [3,1,0,10,9,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241475⟩, True.intro⟩, True.intro⟩, step241476⟩, True.intro⟩, step241477⟩, True.intro⟩, step241478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241479 : Forces 13 101 12 [3,1,0,0,9,10,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397566 : Forces 13 101 14 [3,1,11,0,9,10,8,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397567 : Forces 13 101 14 [3,1,11,13,9,10,8,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step397568 : Forces 13 101 14 [3,1,11,0,9,10,8,13,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step397569 : Forces 13 101 14 [3,1,11,0,9,10,8,0,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336975 : Forces 13 101 13 [3,1,11,0,9,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step397566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397568⟩, True.intro⟩, step397569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241480 : Forces 13 101 12 [3,1,11,0,9,10,8,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336975
  decide +kernel

theorem step336976 : Forces 13 101 13 [3,1,0,11,9,10,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336977 : Forces 13 101 13 [3,1,12,11,9,10,8,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step336978 : Forces 13 101 13 [3,1,0,11,9,10,8,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336979 : Forces 13 101 13 [3,1,0,11,9,10,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241481 : Forces 13 101 12 [3,1,0,11,9,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336978⟩, True.intro⟩, step336979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241482 : Forces 13 101 12 [3,1,0,0,9,10,8,11,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step241483 : Forces 13 101 12 [3,1,0,0,9,10,8,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158106 : Forces 13 101 11 [3,1,0,0,9,10,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241480⟩, step241481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241482⟩, True.intro⟩, step241483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241484 : Forces 13 101 12 [3,1,0,0,9,0,8,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step241485 : Forces 13 101 12 [3,1,11,0,9,0,8,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step241486 : Forces 13 101 12 [3,1,0,11,9,0,8,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step336980 : Forces 13 101 13 [3,1,0,0,9,11,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336981 : Forces 13 101 13 [3,1,12,0,9,11,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336982 : Forces 13 101 13 [3,1,0,12,9,11,8,10,6,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336983 : Forces 13 101 13 [3,1,0,0,9,11,8,10,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241487 : Forces 13 101 12 [3,1,0,0,9,11,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step336980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336981⟩, step336982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241488 : Forces 13 101 12 [3,1,0,0,9,0,8,10,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step158107 : Forces 13 101 11 [3,1,0,0,9,0,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step241484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241485⟩, step241486⟩, True.intro⟩, step241487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158108 : Forces 13 101 11 [3,1,0,0,9,0,8,0,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94008 : Forces 13 101 10 [3,1,0,0,9,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158104⟩, step158105⟩, True.intro⟩, step158106⟩, True.intro⟩, step158107⟩, True.intro⟩, step158108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158109 : Forces 13 101 11 [3,1,0,0,0,9,8,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step158110 : Forces 13 101 11 [3,1,10,0,0,9,8,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e68841842082102),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step241489 : Forces 13 101 12 [3,1,0,10,0,9,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241490 : Forces 13 101 12 [3,1,11,10,0,9,8,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step336984 : Forces 13 101 13 [3,1,0,10,11,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336985 : Forces 13 101 13 [3,1,12,10,11,9,8,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step336986 : Forces 13 101 13 [3,1,0,10,11,9,8,12,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step336987 : Forces 13 101 13 [3,1,0,10,11,9,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step241491 : Forces 13 101 12 [3,1,0,10,11,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336986⟩, True.intro⟩, step336987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241492 : Forces 13 101 12 [3,1,0,10,0,9,8,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241493 : Forces 13 101 12 [3,1,0,10,0,9,8,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158111 : Forces 13 101 11 [3,1,0,10,0,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241490⟩, True.intro⟩, step241491⟩, True.intro⟩, True.intro⟩, step241492⟩, True.intro⟩, step241493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241494 : Forces 13 101 12 [3,1,0,0,10,9,8,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397570 : Forces 13 101 14 [3,1,11,0,10,9,8,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397571 : Forces 13 101 14 [3,1,11,13,10,9,8,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step397572 : Forces 13 101 14 [3,1,11,0,10,9,8,13,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step397573 : Forces 13 101 14 [3,1,11,0,10,9,8,0,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336988 : Forces 13 101 13 [3,1,11,0,10,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step397570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397572⟩, True.intro⟩, step397573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241495 : Forces 13 101 12 [3,1,11,0,10,9,8,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336988
  decide +kernel

theorem step336989 : Forces 13 101 13 [3,1,0,11,10,9,8,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336990 : Forces 13 101 13 [3,1,12,11,10,9,8,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step397574 : Forces 13 101 14 [3,1,0,11,10,9,8,12,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397575 : Forces 13 101 14 [3,1,13,11,10,9,8,12,6,0,2,5] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step397576 : Forces 13 101 14 [3,1,0,11,10,9,8,12,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step336991 : Forces 13 101 13 [3,1,0,11,10,9,8,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step397574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336992 : Forces 13 101 13 [3,1,0,11,10,9,8,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241496 : Forces 13 101 12 [3,1,0,11,10,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336991⟩, True.intro⟩, step336992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241497 : Forces 13 101 12 [3,1,0,0,10,9,8,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241498 : Forces 13 101 12 [3,1,0,0,10,9,8,0,6,11,2,5] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step158112 : Forces 13 101 11 [3,1,0,0,10,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241495⟩, step241496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241497⟩, True.intro⟩, step241498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241499 : Forces 13 101 12 [3,1,0,0,0,9,8,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241500 : Forces 13 101 12 [3,1,11,0,0,9,8,10,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step336993 : Forces 13 101 13 [3,1,0,11,0,9,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336994 : Forces 13 101 13 [3,1,12,11,0,9,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397577 : Forces 13 101 14 [3,1,0,11,12,9,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397578 : Forces 13 101 14 [3,1,13,11,12,9,8,10,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step397579 : Forces 13 101 14 [3,1,0,11,12,9,8,10,6,13,2,5] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step336995 : Forces 13 101 13 [3,1,0,11,12,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step397577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336996 : Forces 13 101 13 [3,1,0,11,0,9,8,10,6,12,2,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step241501 : Forces 13 101 12 [3,1,0,11,0,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step336993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336994⟩, True.intro⟩, step336995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336997 : Forces 13 101 13 [3,1,0,0,11,9,8,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336998 : Forces 13 101 13 [3,1,12,0,11,9,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397580 : Forces 13 101 14 [3,1,0,12,11,9,8,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397581 : Forces 13 101 14 [3,1,13,12,11,9,8,10,6,0,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step397582 : Forces 13 101 14 [3,1,0,12,11,9,8,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336999 : Forces 13 101 13 [3,1,0,12,11,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step397580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337000 : Forces 13 101 13 [3,1,0,0,11,9,8,10,6,12,2,5] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step241502 : Forces 13 101 12 [3,1,0,0,11,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step336997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336998⟩, step336999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241503 : Forces 13 101 12 [3,1,0,0,0,9,8,10,6,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step158113 : Forces 13 101 11 [3,1,0,0,0,9,8,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step241499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241500⟩, step241501⟩, step241502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158114 : Forces 13 101 11 [3,1,0,0,0,9,8,0,6,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step94009 : Forces 13 101 10 [3,1,0,0,0,9,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158110⟩, step158111⟩, step158112⟩, True.intro⟩, True.intro⟩, step158113⟩, True.intro⟩, step158114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158115 : Forces 13 101 11 [3,1,0,0,0,0,8,9,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step158116 : Forces 13 101 11 [3,1,10,0,0,0,8,9,6,0,2,5] [] Required := by
  refine priced 10001 [(1667,p 0x64b52489a58841842082102),(1666,p 0xa5287962108)] ?_
  decide +kernel

theorem step158117 : Forces 13 101 11 [3,1,0,10,0,0,8,9,6,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40a51c9a239482c518828c2),(2,p 0xc98a48c5209a239482c518828c2),(1,p 0x64b52489a294824418820c2)] ?_
  decide +kernel

theorem step158118 : Forces 13 101 11 [3,1,0,0,10,0,8,9,6,0,2,5] [] Required := by
  refine priced 10001 [(130,p 0x19314918a40b51c992629134618828c2),(779,p 0x19314918a40b51c992628f2c518828c2),(520,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step241504 : Forces 13 101 12 [3,1,0,0,0,10,8,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241505 : Forces 13 101 12 [3,1,11,0,0,10,8,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step337001 : Forces 13 101 13 [3,1,0,11,0,10,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337002 : Forces 13 101 13 [3,1,12,11,0,10,8,9,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step337003 : Forces 13 101 13 [3,1,0,11,12,10,8,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step337004 : Forces 13 101 13 [3,1,0,11,0,10,8,9,6,12,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step241506 : Forces 13 101 12 [3,1,0,11,0,10,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step337001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337002⟩, True.intro⟩, step337003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337005 : Forces 13 101 13 [3,1,0,0,11,10,8,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429700 : Forces 13 101 15 [3,1,12,0,11,10,8,9,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429701 : Forces 13 101 15 [3,1,12,14,11,10,8,9,6,0,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step429702 : Forces 13 101 15 [3,1,12,0,11,10,8,9,6,14,2,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step397583 : Forces 13 101 14 [3,1,12,0,11,10,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step429700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337006 : Forces 13 101 13 [3,1,12,0,11,10,8,9,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397583
  decide +kernel

theorem step337007 : Forces 13 101 13 [3,1,0,12,11,10,8,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step337008 : Forces 13 101 13 [3,1,0,0,11,10,8,9,6,12,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step241507 : Forces 13 101 12 [3,1,0,0,11,10,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step337005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337006⟩, step337007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241508 : Forces 13 101 12 [3,1,0,0,0,10,8,9,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158119 : Forces 13 101 11 [3,1,0,0,0,10,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step241504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241505⟩, step241506⟩, step241507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158120 : Forces 13 101 11 [3,1,0,0,0,0,8,9,6,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step94010 : Forces 13 101 10 [3,1,0,0,0,0,8,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step158115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158116⟩, step158117⟩, step158118⟩, step158119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94011 : Forces 13 101 10 [3,1,0,0,0,0,8,0,6,9,2,5] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45810 : Forces 13 101 9 [3,1,0,0,0,0,8,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step94005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94006⟩, step94007⟩, step94008⟩, step94009⟩, True.intro⟩, step94010⟩, True.intro⟩, step94011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45811 : Forces 13 101 9 [3,1,0,0,0,0,0,8,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904d344d2c518820c2)] ?_
  decide +kernel

theorem step45812 : Forces 13 101 9 [3,1,0,0,0,0,0,0,6,8,2,5] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step9120 : Forces 13 101 7 [3,1,0,0,0,0,0,0,0,6,2,5] [] Required := by
  refine priced 10000 [(909,p 0x65344f34d24418818c2),(1818,p 0x4d144d2c91c318818c2),(3637,p 0x2689e6962108),(909,p 0x1a294a)] ?_
  decide +kernel

theorem step238 : Forces 13 101 4 [0,1,3,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0xc98c5996594d344f14830a410b),(1,p 0xc98c5996534d13cd1083084109),(1,p 0x19318b329a689e68a4207),(6,p 0x18c603)] ?_
  decide +kernel

theorem step239 : Forces 13 101 4 [0,1,0,3,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0xc98c5996595d344829068a310b),(117,p 0xc98c5996574d13c729058a3109),(118,p 0xc98c5996534d13c72905883109),(118,p 0xc98c5996534d13c62904883109),(117,p 0xc98c5996534513c62904883109),(353,p 0xc98c5995d34513462904883109),(1177,p 0xc98c583),(2353,p 0x18c603)] ?_
  decide +kernel

theorem step240 : Forces 13 101 4 [0,1,0,0,3,0,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0xc98c59965955324c51e68a310b),(294,p 0xc98c5996574d120c51e58a310b),(294,p 0xc98c5996574d120c51a58a310b),(589,p 0xc98c59955344f1cc5163863107),(3823,p 0x18c603)] ?_
  decide +kernel

theorem step241 : Forces 13 101 4 [0,1,0,0,0,3,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(444,p 0xc98c5996594c939889e68c3109),(223,p 0xc98c5996574c939889a4883109),(222,p 0xc98c5996534c839879a4883109),(444,p 0xc98c5995d344839879a4883107),(223,p 0xc98c5994d34473986923863107),(2000,p 0xc98c585)] ?_
  decide +kernel

theorem step242 : Forces 13 101 4 [0,1,0,0,0,0,3,0,0,0,2,0] [] Required := by
  refine priced 10001 [(78,p 0xc98c5996593107269a278e310b),(313,p 0xc98c5996592d072689e58a310b),(156,p 0xc98c59965525072289e58a3109),(312,p 0xc98c59965325072279a4883109),(391,p 0xc98c5995d32507227964883109),(234,p 0xc98c5994d121071e7963863107),(157,p 0x19318b0a5285),(1796,p 0xc98c585)] ?_
  decide +kernel

theorem step243 : Forces 13 101 4 [0,1,0,0,0,0,0,3,0,0,2,0] [] Required := by
  refine priced 10003 [(311,p 0xc98c59964c4a0ba68a268c310b),(62,p 0xc98c59964c4a0aa689e58a310b),(62,p 0xc98c59964c4a09a689e58a310b),(62,p 0xc98c59964c4a09a689a58a3109),(373,p 0xc98c59964c4a09a289a58a3109),(248,p 0xc98c5994c94a08a26964883107),(248,p 0xc98c5994c94a08a26923863107),(63,p 0x19318b0c6305),(2018,p 0xc98c585)] ?_
  decide +kernel

theorem step244 : Forces 13 101 4 [0,1,0,0,0,0,0,0,3,0,2,0] [] Required := by
  refine priced 10001 [(435,p 0xc98c599314932aa699e68c310b),(217,p 0xc98c59931492a9a679a58a3109),(218,p 0xc98c59931492a9a679a4883109),(434,p 0xc98c59931492699e7964883107),(1305,p 0x18c605),(2174,p 0x18c603)] ?_
  decide +kernel

theorem step245 : Forces 13 101 4 [0,1,0,0,0,0,0,0,0,3,2,0] [] Required := by
  refine priced 10000 [(588,p 0xc98c58c628cb2aa289e58a3109),(588,p 0xc98c58c628baa8a279a4883109),(589,p 0xc98c58c628aa289e6963863107),(3529,p 0x18c603)] ?_
  decide +kernel

end Pure13L101
