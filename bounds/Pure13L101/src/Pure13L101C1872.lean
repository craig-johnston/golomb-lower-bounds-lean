import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93935 : Forces 13 101 10 [3,1,0,0,8,0,6,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93936 : Forces 13 101 10 [3,1,9,0,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 9998 [(833,p 0x32ca64a0e44731468a41852082902),(2500,p 0x2e99084063182108),(2500,p 0x4c8420318c)] ?_
  decide +kernel

theorem step157875 : Forces 13 101 11 [3,1,0,9,8,0,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step157876 : Forces 13 101 11 [3,1,10,9,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step240939 : Forces 13 101 12 [3,1,0,9,8,10,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240940 : Forces 13 101 12 [3,1,11,9,8,10,6,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step240941 : Forces 13 101 12 [3,1,0,9,8,10,6,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step336459 : Forces 13 101 13 [3,1,0,9,8,10,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336460 : Forces 13 101 13 [3,1,12,9,8,10,6,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336461 : Forces 13 101 13 [3,1,0,9,8,10,6,12,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step397393 : Forces 13 101 14 [3,1,0,9,8,10,6,0,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step397394 : Forces 13 101 14 [3,1,13,9,8,10,6,0,11,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397395 : Forces 13 101 14 [3,1,0,9,8,10,6,13,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step336462 : Forces 13 101 13 [3,1,0,9,8,10,6,0,11,12,2,5] [] Required := by
  refine splitGap ?_ step397393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240942 : Forces 13 101 12 [3,1,0,9,8,10,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336461⟩, True.intro⟩, step336462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240943 : Forces 13 101 12 [3,1,0,9,8,10,6,0,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157877 : Forces 13 101 11 [3,1,0,9,8,10,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240941⟩, step240942⟩, step240943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240944 : Forces 13 101 12 [3,1,0,9,8,0,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240945 : Forces 13 101 12 [3,1,11,9,8,0,6,10,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step240946 : Forces 13 101 12 [3,1,0,9,8,11,6,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step240947 : Forces 13 101 12 [3,1,0,9,8,0,6,10,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step336463 : Forces 13 101 13 [3,1,0,9,8,0,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step336464 : Forces 13 101 13 [3,1,12,9,8,0,6,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336465 : Forces 13 101 13 [3,1,0,9,8,12,6,10,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336466 : Forces 13 101 13 [3,1,0,9,8,0,6,10,12,11,2,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step240948 : Forces 13 101 12 [3,1,0,9,8,0,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step336463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336464⟩, True.intro⟩, True.intro⟩, step336465⟩, True.intro⟩, True.intro⟩, step336466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157878 : Forces 13 101 11 [3,1,0,9,8,0,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240945⟩, True.intro⟩, True.intro⟩, step240946⟩, True.intro⟩, True.intro⟩, step240947⟩, step240948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240949 : Forces 13 101 12 [3,1,0,9,8,0,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240950 : Forces 13 101 12 [3,1,11,9,8,0,6,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step240951 : Forces 13 101 12 [3,1,0,9,8,11,6,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step240952 : Forces 13 101 12 [3,1,0,9,8,0,6,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step336467 : Forces 13 101 13 [3,1,0,9,8,0,6,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step336468 : Forces 13 101 13 [3,1,12,9,8,0,6,0,10,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336469 : Forces 13 101 13 [3,1,0,9,8,12,6,0,10,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336470 : Forces 13 101 13 [3,1,0,9,8,0,6,12,10,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step240953 : Forces 13 101 12 [3,1,0,9,8,0,6,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step336467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336468⟩, True.intro⟩, True.intro⟩, step336469⟩, True.intro⟩, step336470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157879 : Forces 13 101 11 [3,1,0,9,8,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240950⟩, True.intro⟩, True.intro⟩, step240951⟩, True.intro⟩, step240952⟩, True.intro⟩, step240953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157880 : Forces 13 101 11 [3,1,0,9,8,0,6,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step93937 : Forces 13 101 10 [3,1,0,9,8,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157876⟩, True.intro⟩, True.intro⟩, step157877⟩, True.intro⟩, step157878⟩, step157879⟩, step157880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157881 : Forces 13 101 11 [3,1,0,0,8,9,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157882 : Forces 13 101 11 [3,1,10,0,8,9,6,0,0,0,2,5] [] Required := by
  refine priced 10004 [(455,p 0x19653250710830841478a41852082902),(1818,p 0x5d344841c2108),(1818,p 0x174c84202108),(1818,p 0x4c84202108),(1818,p 0x4a52)] ?_
  decide +kernel

theorem step240954 : Forces 13 101 12 [3,1,0,10,8,9,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240955 : Forces 13 101 12 [3,1,11,10,8,9,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step240956 : Forces 13 101 12 [3,1,0,10,8,9,6,11,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step336471 : Forces 13 101 13 [3,1,0,10,8,9,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336472 : Forces 13 101 13 [3,1,12,10,8,9,6,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step336473 : Forces 13 101 13 [3,1,0,10,8,9,6,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step336474 : Forces 13 101 13 [3,1,0,10,8,9,6,0,11,12,2,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step240957 : Forces 13 101 12 [3,1,0,10,8,9,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336473⟩, True.intro⟩, step336474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240958 : Forces 13 101 12 [3,1,0,10,8,9,6,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157883 : Forces 13 101 11 [3,1,0,10,8,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240956⟩, step240957⟩, step240958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240959 : Forces 13 101 12 [3,1,0,0,8,9,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240960 : Forces 13 101 12 [3,1,11,0,8,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336475 : Forces 13 101 13 [3,1,0,11,8,9,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336476 : Forces 13 101 13 [3,1,12,11,8,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336477 : Forces 13 101 13 [3,1,0,11,8,9,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336478 : Forces 13 101 13 [3,1,0,11,8,9,6,10,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240961 : Forces 13 101 12 [3,1,0,11,8,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step336475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336477⟩, step336478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336479 : Forces 13 101 13 [3,1,0,0,8,9,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336480 : Forces 13 101 13 [3,1,12,0,8,9,6,10,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397396 : Forces 13 101 14 [3,1,0,12,8,9,6,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397397 : Forces 13 101 14 [3,1,13,12,8,9,6,10,11,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step397398 : Forces 13 101 14 [3,1,0,12,8,9,6,10,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336481 : Forces 13 101 13 [3,1,0,12,8,9,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step397396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336482 : Forces 13 101 13 [3,1,0,0,8,9,6,10,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240962 : Forces 13 101 12 [3,1,0,0,8,9,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336480⟩, step336481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240963 : Forces 13 101 12 [3,1,0,0,8,9,6,10,0,11,2,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step157884 : Forces 13 101 11 [3,1,0,0,8,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240960⟩, step240961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240962⟩, step240963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240964 : Forces 13 101 12 [3,1,0,0,8,9,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240965 : Forces 13 101 12 [3,1,11,0,8,9,6,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336483 : Forces 13 101 13 [3,1,0,11,8,9,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336484 : Forces 13 101 13 [3,1,12,11,8,9,6,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step336485 : Forces 13 101 13 [3,1,0,11,8,9,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336486 : Forces 13 101 13 [3,1,0,11,8,9,6,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240966 : Forces 13 101 12 [3,1,0,11,8,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336485⟩, True.intro⟩, step336486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240967 : Forces 13 101 12 [3,1,0,0,8,9,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step240968 : Forces 13 101 12 [3,1,0,0,8,9,6,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step157885 : Forces 13 101 11 [3,1,0,0,8,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240965⟩, step240966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240967⟩, True.intro⟩, step240968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157886 : Forces 13 101 11 [3,1,0,0,8,9,6,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step93938 : Forces 13 101 10 [3,1,0,0,8,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157882⟩, step157883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157884⟩, step157885⟩, step157886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157887 : Forces 13 101 11 [3,1,0,0,8,0,6,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157888 : Forces 13 101 11 [3,1,10,0,8,0,6,9,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb9294863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step240969 : Forces 13 101 12 [3,1,0,10,8,0,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240970 : Forces 13 101 12 [3,1,11,10,8,0,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336487 : Forces 13 101 13 [3,1,0,10,8,11,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336488 : Forces 13 101 13 [3,1,12,10,8,11,6,9,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step336489 : Forces 13 101 13 [3,1,0,10,8,11,6,9,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336490 : Forces 13 101 13 [3,1,0,10,8,11,6,9,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240971 : Forces 13 101 12 [3,1,0,10,8,11,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336489⟩, step336490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240972 : Forces 13 101 12 [3,1,0,10,8,0,6,9,11,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step240973 : Forces 13 101 12 [3,1,0,10,8,0,6,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157889 : Forces 13 101 11 [3,1,0,10,8,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240970⟩, True.intro⟩, True.intro⟩, step240971⟩, True.intro⟩, True.intro⟩, step240972⟩, step240973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240974 : Forces 13 101 12 [3,1,0,0,8,10,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240975 : Forces 13 101 12 [3,1,11,0,8,10,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336491 : Forces 13 101 13 [3,1,0,11,8,10,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336492 : Forces 13 101 13 [3,1,12,11,8,10,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336493 : Forces 13 101 13 [3,1,0,11,8,10,6,9,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336494 : Forces 13 101 13 [3,1,0,11,8,10,6,9,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240976 : Forces 13 101 12 [3,1,0,11,8,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336493⟩, step336494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336495 : Forces 13 101 13 [3,1,0,0,8,10,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336496 : Forces 13 101 13 [3,1,12,0,8,10,6,9,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336497 : Forces 13 101 13 [3,1,0,12,8,10,6,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336498 : Forces 13 101 13 [3,1,0,0,8,10,6,9,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240977 : Forces 13 101 12 [3,1,0,0,8,10,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336496⟩, step336497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240978 : Forces 13 101 12 [3,1,0,0,8,10,6,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157890 : Forces 13 101 11 [3,1,0,0,8,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240975⟩, step240976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240977⟩, step240978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240979 : Forces 13 101 12 [3,1,0,0,8,0,6,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step240980 : Forces 13 101 12 [3,1,11,0,8,0,6,9,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step240981 : Forces 13 101 12 [3,1,0,11,8,0,6,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step240982 : Forces 13 101 12 [3,1,0,0,8,11,6,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step240983 : Forces 13 101 12 [3,1,0,0,8,0,6,9,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157891 : Forces 13 101 11 [3,1,0,0,8,0,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240980⟩, step240981⟩, True.intro⟩, step240982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240984 : Forces 13 101 12 [3,1,0,0,8,0,6,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step240985 : Forces 13 101 12 [3,1,11,0,8,0,6,9,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397399 : Forces 13 101 14 [3,1,0,11,8,0,6,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397400 : Forces 13 101 14 [3,1,13,11,8,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397401 : Forces 13 101 14 [3,1,0,11,8,13,6,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step397402 : Forces 13 101 14 [3,1,0,11,8,0,6,9,13,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step336499 : Forces 13 101 13 [3,1,0,11,8,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step397399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397400⟩, True.intro⟩, True.intro⟩, step397401⟩, True.intro⟩, True.intro⟩, step397402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240986 : Forces 13 101 12 [3,1,0,11,8,0,6,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336499
  decide +kernel

theorem step240987 : Forces 13 101 12 [3,1,0,0,8,11,6,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step240988 : Forces 13 101 12 [3,1,0,0,8,0,6,9,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157892 : Forces 13 101 11 [3,1,0,0,8,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step240984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240985⟩, step240986⟩, True.intro⟩, step240987⟩, True.intro⟩, True.intro⟩, step240988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93939 : Forces 13 101 10 [3,1,0,0,8,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157888⟩, step157889⟩, True.intro⟩, step157890⟩, True.intro⟩, True.intro⟩, step157891⟩, step157892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157893 : Forces 13 101 11 [3,1,0,0,8,0,6,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step336500 : Forces 13 101 13 [3,1,10,0,8,0,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step336501 : Forces 13 101 13 [3,1,10,12,8,0,6,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step397403 : Forces 13 101 14 [3,1,10,0,8,12,6,0,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397404 : Forces 13 101 14 [3,1,10,13,8,12,6,0,9,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step443432 : Forces 13 101 16 [3,1,10,0,8,12,6,13,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443433 : Forces 13 101 16 [3,1,10,15,8,12,6,13,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step443434 : Forces 13 101 16 [3,1,10,0,8,12,6,13,9,15,2,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step429646 : Forces 13 101 15 [3,1,10,0,8,12,6,13,9,0,2,5] [] Required := by
  refine splitGap ?_ step443432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397405 : Forces 13 101 14 [3,1,10,0,8,12,6,13,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step429646
  decide +kernel

theorem step397406 : Forces 13 101 14 [3,1,10,0,8,12,6,0,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336502 : Forces 13 101 13 [3,1,10,0,8,12,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step397403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397405⟩, True.intro⟩, step397406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397407 : Forces 13 101 14 [3,1,10,0,8,0,6,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397408 : Forces 13 101 14 [3,1,10,13,8,0,6,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step397409 : Forces 13 101 14 [3,1,10,0,8,13,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step397410 : Forces 13 101 14 [3,1,10,0,8,0,6,12,9,13,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3c731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step336503 : Forces 13 101 13 [3,1,10,0,8,0,6,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397408⟩, True.intro⟩, step397409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336504 : Forces 13 101 13 [3,1,10,0,8,0,6,0,9,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step240989 : Forces 13 101 12 [3,1,10,0,8,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step336501⟩, True.intro⟩, step336502⟩, True.intro⟩, step336503⟩, True.intro⟩, step336504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157894 : Forces 13 101 11 [3,1,10,0,8,0,6,0,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step240989
  decide +kernel

theorem step240990 : Forces 13 101 12 [3,1,0,10,8,0,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240991 : Forces 13 101 12 [3,1,11,10,8,0,6,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step336505 : Forces 13 101 13 [3,1,0,10,8,11,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336506 : Forces 13 101 13 [3,1,12,10,8,11,6,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336507 : Forces 13 101 13 [3,1,0,10,8,11,6,12,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step336508 : Forces 13 101 13 [3,1,0,10,8,11,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240992 : Forces 13 101 12 [3,1,0,10,8,11,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336507⟩, True.intro⟩, step336508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240993 : Forces 13 101 12 [3,1,0,10,8,0,6,11,9,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step240994 : Forces 13 101 12 [3,1,0,10,8,0,6,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157895 : Forces 13 101 11 [3,1,0,10,8,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240991⟩, True.intro⟩, True.intro⟩, step240992⟩, True.intro⟩, step240993⟩, True.intro⟩, step240994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240995 : Forces 13 101 12 [3,1,0,0,8,10,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397411 : Forces 13 101 14 [3,1,11,0,8,10,6,0,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397412 : Forces 13 101 14 [3,1,11,13,8,10,6,0,9,0,2,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step429647 : Forces 13 101 15 [3,1,11,0,8,10,6,13,9,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429648 : Forces 13 101 15 [3,1,11,14,8,10,6,13,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step429649 : Forces 13 101 15 [3,1,11,0,8,10,6,13,9,14,2,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step397413 : Forces 13 101 14 [3,1,11,0,8,10,6,13,9,0,2,5] [] Required := by
  refine splitGap ?_ step429647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397414 : Forces 13 101 14 [3,1,11,0,8,10,6,0,9,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336509 : Forces 13 101 13 [3,1,11,0,8,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step397411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397413⟩, True.intro⟩, step397414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240996 : Forces 13 101 12 [3,1,11,0,8,10,6,0,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336509
  decide +kernel

theorem step336510 : Forces 13 101 13 [3,1,0,11,8,10,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336511 : Forces 13 101 13 [3,1,12,11,8,10,6,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336512 : Forces 13 101 13 [3,1,0,11,8,10,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step336513 : Forces 13 101 13 [3,1,0,11,8,10,6,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240997 : Forces 13 101 12 [3,1,0,11,8,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336512⟩, True.intro⟩, step336513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336514 : Forces 13 101 13 [3,1,0,0,8,10,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336515 : Forces 13 101 13 [3,1,12,0,8,10,6,11,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336516 : Forces 13 101 13 [3,1,0,12,8,10,6,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336517 : Forces 13 101 13 [3,1,0,0,8,10,6,11,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step240998 : Forces 13 101 12 [3,1,0,0,8,10,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336515⟩, step336516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240999 : Forces 13 101 12 [3,1,0,0,8,10,6,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157896 : Forces 13 101 11 [3,1,0,0,8,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240996⟩, step240997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240998⟩, True.intro⟩, step240999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241000 : Forces 13 101 12 [3,1,0,0,8,0,6,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397415 : Forces 13 101 14 [3,1,11,0,8,0,6,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397416 : Forces 13 101 14 [3,1,11,13,8,0,6,10,9,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step397417 : Forces 13 101 14 [3,1,11,0,8,13,6,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step397418 : Forces 13 101 14 [3,1,11,0,8,0,6,10,9,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336518 : Forces 13 101 13 [3,1,11,0,8,0,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step397415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397416⟩, True.intro⟩, step397417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241001 : Forces 13 101 12 [3,1,11,0,8,0,6,10,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336518
  decide +kernel

theorem step241002 : Forces 13 101 12 [3,1,0,11,8,0,6,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step241003 : Forces 13 101 12 [3,1,0,0,8,11,6,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step241004 : Forces 13 101 12 [3,1,0,0,8,0,6,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157897 : Forces 13 101 11 [3,1,0,0,8,0,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step241000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241001⟩, step241002⟩, True.intro⟩, step241003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157898 : Forces 13 101 11 [3,1,0,0,8,0,6,0,9,10,2,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93940 : Forces 13 101 10 [3,1,0,0,8,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157894⟩, step157895⟩, True.intro⟩, step157896⟩, True.intro⟩, step157897⟩, True.intro⟩, step157898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157899 : Forces 13 101 11 [3,1,0,0,8,0,6,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157900 : Forces 13 101 11 [3,1,10,0,8,0,6,0,0,9,2,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step336519 : Forces 13 101 13 [3,1,0,10,8,0,6,0,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step336520 : Forces 13 101 13 [3,1,12,10,8,0,6,0,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step336521 : Forces 13 101 13 [3,1,0,10,8,12,6,0,0,9,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step336522 : Forces 13 101 13 [3,1,0,10,8,0,6,12,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step336523 : Forces 13 101 13 [3,1,0,10,8,0,6,0,12,9,2,5] [] Required := by
  refine priced 5002 [(278,p 0x325a0e44831439882c518828c2),(833,p 0x1121071e318a1c318818c2),(278,p 0x8420318c)] ?_
  decide +kernel

theorem step241005 : Forces 13 101 12 [3,1,0,10,8,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step336519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336520⟩, True.intro⟩, True.intro⟩, step336521⟩, True.intro⟩, step336522⟩, step336523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157901 : Forces 13 101 11 [3,1,0,10,8,0,6,0,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step241005
  decide +kernel

theorem step157902 : Forces 13 101 11 [3,1,0,0,8,10,6,0,0,9,2,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step157903 : Forces 13 101 11 [3,1,0,0,8,0,6,10,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157904 : Forces 13 101 11 [3,1,0,0,8,0,6,0,10,9,2,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93941 : Forces 13 101 10 [3,1,0,0,8,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step157899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157900⟩, step157901⟩, True.intro⟩, step157902⟩, True.intro⟩, step157903⟩, step157904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45792 : Forces 13 101 9 [3,1,0,0,8,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93936⟩, step93937⟩, True.intro⟩, step93938⟩, True.intro⟩, step93939⟩, step93940⟩, step93941⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
