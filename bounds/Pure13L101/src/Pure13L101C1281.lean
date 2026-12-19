import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37859 : Forces 13 101 9 [1,4,0,0,0,0,3,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step140049 : Forces 13 101 11 [1,4,8,0,0,0,3,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step217465 : Forces 13 101 12 [1,4,8,10,0,0,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step217466 : Forces 13 101 12 [1,4,8,10,11,0,3,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step217467 : Forces 13 101 12 [1,4,8,10,0,11,3,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c3c52902946),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step217468 : Forces 13 101 12 [1,4,8,10,0,0,3,11,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step217469 : Forces 13 101 12 [1,4,8,10,0,0,3,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step140050 : Forces 13 101 11 [1,4,8,10,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217466⟩, step217467⟩, True.intro⟩, step217468⟩, True.intro⟩, step217469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217470 : Forces 13 101 12 [1,4,8,0,10,0,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step420971 : Forces 13 101 15 [1,4,8,11,10,0,3,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step420972 : Forces 13 101 15 [1,4,8,11,10,14,3,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step420973 : Forces 13 101 15 [1,4,8,11,10,0,3,14,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step420974 : Forces 13 101 15 [1,4,8,11,10,0,3,0,6,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step381980 : Forces 13 101 14 [1,4,8,11,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step420971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420972⟩, True.intro⟩, step420973⟩, True.intro⟩, step420974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310429 : Forces 13 101 13 [1,4,8,11,10,0,3,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step381980
  decide +kernel

theorem step217471 : Forces 13 101 12 [1,4,8,11,10,0,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step310429
  decide +kernel

theorem step439642 : Forces 13 101 16 [1,4,8,0,10,11,3,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447326 : Forces 13 101 17 [1,4,8,15,10,11,3,0,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447327 : Forces 13 101 17 [1,4,8,15,10,11,3,16,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step447328 : Forces 13 101 17 [1,4,8,15,10,11,3,0,6,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step439643 : Forces 13 101 16 [1,4,8,15,10,11,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step447326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447327⟩, True.intro⟩, step447328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439644 : Forces 13 101 16 [1,4,8,0,10,11,3,15,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step439645 : Forces 13 101 16 [1,4,8,0,10,11,3,0,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step420975 : Forces 13 101 15 [1,4,8,0,10,11,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step439642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439644⟩, True.intro⟩, step439645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381981 : Forces 13 101 14 [1,4,8,0,10,11,3,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step420975
  decide +kernel

theorem step310430 : Forces 13 101 13 [1,4,8,0,10,11,3,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step381981
  decide +kernel

theorem step217472 : Forces 13 101 12 [1,4,8,0,10,11,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step310430
  decide +kernel

theorem step217473 : Forces 13 101 12 [1,4,8,0,10,0,3,11,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step217474 : Forces 13 101 12 [1,4,8,0,10,0,3,0,6,11,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step140051 : Forces 13 101 11 [1,4,8,0,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217471⟩, True.intro⟩, step217472⟩, True.intro⟩, step217473⟩, True.intro⟩, step217474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140052 : Forces 13 101 11 [1,4,8,0,0,10,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140053 : Forces 13 101 11 [1,4,8,0,0,0,3,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140054 : Forces 13 101 11 [1,4,8,0,0,0,3,0,6,10,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x44841c7962108)] ?_
  decide +kernel

theorem step79581 : Forces 13 101 10 [1,4,8,0,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step140049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140050⟩, step140051⟩, step140052⟩, True.intro⟩, step140053⟩, True.intro⟩, step140054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37860 : Forces 13 101 9 [1,4,8,0,0,0,3,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79581
  decide +kernel

theorem step140055 : Forces 13 101 11 [1,4,0,8,0,0,3,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217475 : Forces 13 101 12 [1,4,10,8,0,0,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step310431 : Forces 13 101 13 [1,4,10,8,11,0,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step310432 : Forces 13 101 13 [1,4,10,8,11,12,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step310433 : Forces 13 101 13 [1,4,10,8,11,0,3,12,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step310434 : Forces 13 101 13 [1,4,10,8,11,0,3,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step217476 : Forces 13 101 12 [1,4,10,8,11,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310432⟩, True.intro⟩, step310433⟩, True.intro⟩, step310434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217477 : Forces 13 101 12 [1,4,10,8,0,11,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217478 : Forces 13 101 12 [1,4,10,8,0,0,3,11,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step217479 : Forces 13 101 12 [1,4,10,8,0,0,3,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step140056 : Forces 13 101 11 [1,4,10,8,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217476⟩, step217477⟩, True.intro⟩, step217478⟩, True.intro⟩, step217479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217480 : Forces 13 101 12 [1,4,0,8,10,0,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310435 : Forces 13 101 13 [1,4,11,8,10,0,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step310436 : Forces 13 101 13 [1,4,11,8,10,12,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step310437 : Forces 13 101 13 [1,4,11,8,10,0,3,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310438 : Forces 13 101 13 [1,4,11,8,10,0,3,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step217481 : Forces 13 101 12 [1,4,11,8,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310436⟩, True.intro⟩, step310437⟩, True.intro⟩, step310438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310439 : Forces 13 101 13 [1,4,0,8,10,11,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310440 : Forces 13 101 13 [1,4,12,8,10,11,3,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step310441 : Forces 13 101 13 [1,4,0,8,10,11,3,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310442 : Forces 13 101 13 [1,4,0,8,10,11,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step217482 : Forces 13 101 12 [1,4,0,8,10,11,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310441⟩, True.intro⟩, step310442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310443 : Forces 13 101 13 [1,4,0,8,10,0,3,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310444 : Forces 13 101 13 [1,4,12,8,10,0,3,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step381982 : Forces 13 101 14 [1,4,0,8,10,12,3,11,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step381983 : Forces 13 101 14 [1,4,13,8,10,12,3,11,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step381984 : Forces 13 101 14 [1,4,0,8,10,12,3,11,6,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step310445 : Forces 13 101 13 [1,4,0,8,10,12,3,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step381982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310446 : Forces 13 101 13 [1,4,0,8,10,0,3,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217483 : Forces 13 101 12 [1,4,0,8,10,0,3,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step310443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310444⟩, True.intro⟩, True.intro⟩, step310445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217484 : Forces 13 101 12 [1,4,0,8,10,0,3,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step140057 : Forces 13 101 11 [1,4,0,8,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217481⟩, True.intro⟩, True.intro⟩, step217482⟩, True.intro⟩, step217483⟩, True.intro⟩, step217484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217485 : Forces 13 101 12 [1,4,0,8,0,10,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step310447 : Forces 13 101 13 [1,4,11,8,0,10,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step310448 : Forces 13 101 13 [1,4,11,8,12,10,3,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step310449 : Forces 13 101 13 [1,4,11,8,0,10,3,12,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step310450 : Forces 13 101 13 [1,4,11,8,0,10,3,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step217486 : Forces 13 101 12 [1,4,11,8,0,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310448⟩, True.intro⟩, True.intro⟩, step310449⟩, True.intro⟩, step310450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310451 : Forces 13 101 13 [1,4,0,8,11,10,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310452 : Forces 13 101 13 [1,4,12,8,11,10,3,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step310453 : Forces 13 101 13 [1,4,0,8,11,10,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step310454 : Forces 13 101 13 [1,4,0,8,11,10,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step217487 : Forces 13 101 12 [1,4,0,8,11,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310453⟩, True.intro⟩, step310454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310455 : Forces 13 101 13 [1,4,0,8,0,10,3,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step310456 : Forces 13 101 13 [1,4,12,8,0,10,3,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step310457 : Forces 13 101 13 [1,4,0,8,12,10,3,11,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step310458 : Forces 13 101 13 [1,4,0,8,0,10,3,11,6,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step217488 : Forces 13 101 12 [1,4,0,8,0,10,3,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step310455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310456⟩, True.intro⟩, step310457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310459 : Forces 13 101 13 [1,4,0,8,0,10,3,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310460 : Forces 13 101 13 [1,4,12,8,0,10,3,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step310461 : Forces 13 101 13 [1,4,0,8,12,10,3,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step310462 : Forces 13 101 13 [1,4,0,8,0,10,3,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217489 : Forces 13 101 12 [1,4,0,8,0,10,3,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step310459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310460⟩, True.intro⟩, step310461⟩, True.intro⟩, True.intro⟩, step310462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140058 : Forces 13 101 11 [1,4,0,8,0,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217486⟩, True.intro⟩, step217487⟩, True.intro⟩, True.intro⟩, step217488⟩, True.intro⟩, step217489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217490 : Forces 13 101 12 [1,4,0,8,0,0,3,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step217491 : Forces 13 101 12 [1,4,11,8,0,0,3,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step217492 : Forces 13 101 12 [1,4,0,8,11,0,3,10,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step310463 : Forces 13 101 13 [1,4,0,8,0,11,3,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step310464 : Forces 13 101 13 [1,4,12,8,0,11,3,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step439646 : Forces 13 101 16 [1,4,0,8,12,11,3,10,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439647 : Forces 13 101 16 [1,4,15,8,12,11,3,10,6,0,7,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step439648 : Forces 13 101 16 [1,4,0,8,12,11,3,10,6,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step420976 : Forces 13 101 15 [1,4,0,8,12,11,3,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step439646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381985 : Forces 13 101 14 [1,4,0,8,12,11,3,10,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step420976
  decide +kernel

theorem step310465 : Forces 13 101 13 [1,4,0,8,12,11,3,10,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step381985
  decide +kernel

theorem step310466 : Forces 13 101 13 [1,4,0,8,0,11,3,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step217493 : Forces 13 101 12 [1,4,0,8,0,11,3,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step310463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310464⟩, True.intro⟩, step310465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217494 : Forces 13 101 12 [1,4,0,8,0,0,3,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140059 : Forces 13 101 11 [1,4,0,8,0,0,3,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step217490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217491⟩, True.intro⟩, step217492⟩, step217493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217495 : Forces 13 101 12 [1,4,0,8,0,0,3,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217496 : Forces 13 101 12 [1,4,11,8,0,0,3,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step217497 : Forces 13 101 12 [1,4,0,8,11,0,3,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step310467 : Forces 13 101 13 [1,4,0,8,0,11,3,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310468 : Forces 13 101 13 [1,4,12,8,0,11,3,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310469 : Forces 13 101 13 [1,4,0,8,12,11,3,0,6,10,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step310470 : Forces 13 101 13 [1,4,0,8,0,11,3,12,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step217498 : Forces 13 101 12 [1,4,0,8,0,11,3,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step310467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310468⟩, True.intro⟩, step310469⟩, True.intro⟩, True.intro⟩, step310470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217499 : Forces 13 101 12 [1,4,0,8,0,0,3,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step140060 : Forces 13 101 11 [1,4,0,8,0,0,3,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step217495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217496⟩, True.intro⟩, step217497⟩, step217498⟩, True.intro⟩, step217499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79582 : Forces 13 101 10 [1,4,0,8,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step140055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140056⟩, True.intro⟩, step140057⟩, step140058⟩, True.intro⟩, step140059⟩, True.intro⟩, step140060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37861 : Forces 13 101 9 [1,4,0,8,0,0,3,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79582
  decide +kernel

theorem step140061 : Forces 13 101 11 [1,4,0,0,8,0,3,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217500 : Forces 13 101 12 [1,4,10,0,8,0,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step310471 : Forces 13 101 13 [1,4,10,11,8,0,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step310472 : Forces 13 101 13 [1,4,10,11,8,12,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step310473 : Forces 13 101 13 [1,4,10,11,8,0,3,12,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step310474 : Forces 13 101 13 [1,4,10,11,8,0,3,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step217501 : Forces 13 101 12 [1,4,10,11,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310472⟩, True.intro⟩, step310473⟩, True.intro⟩, step310474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217502 : Forces 13 101 12 [1,4,10,0,8,11,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217503 : Forces 13 101 12 [1,4,10,0,8,0,3,11,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step217504 : Forces 13 101 12 [1,4,10,0,8,0,3,0,6,11,7,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step140062 : Forces 13 101 11 [1,4,10,0,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217501⟩, True.intro⟩, step217502⟩, True.intro⟩, step217503⟩, True.intro⟩, step217504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217505 : Forces 13 101 12 [1,4,0,10,8,0,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310475 : Forces 13 101 13 [1,4,11,10,8,0,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step310476 : Forces 13 101 13 [1,4,11,10,8,12,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step310477 : Forces 13 101 13 [1,4,11,10,8,0,3,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310478 : Forces 13 101 13 [1,4,11,10,8,0,3,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step217506 : Forces 13 101 12 [1,4,11,10,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310476⟩, True.intro⟩, step310477⟩, True.intro⟩, step310478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310479 : Forces 13 101 13 [1,4,0,10,8,11,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310480 : Forces 13 101 13 [1,4,12,10,8,11,3,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step310481 : Forces 13 101 13 [1,4,0,10,8,11,3,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310482 : Forces 13 101 13 [1,4,0,10,8,11,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step217507 : Forces 13 101 12 [1,4,0,10,8,11,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310481⟩, True.intro⟩, step310482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310483 : Forces 13 101 13 [1,4,0,10,8,0,3,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310484 : Forces 13 101 13 [1,4,12,10,8,0,3,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step310485 : Forces 13 101 13 [1,4,0,10,8,12,3,11,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step310486 : Forces 13 101 13 [1,4,0,10,8,0,3,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217508 : Forces 13 101 12 [1,4,0,10,8,0,3,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step310483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310484⟩, True.intro⟩, True.intro⟩, step310485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217509 : Forces 13 101 12 [1,4,0,10,8,0,3,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step140063 : Forces 13 101 11 [1,4,0,10,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217506⟩, True.intro⟩, True.intro⟩, step217507⟩, True.intro⟩, step217508⟩, True.intro⟩, step217509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217510 : Forces 13 101 12 [1,4,0,0,8,10,3,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step310487 : Forces 13 101 13 [1,4,11,0,8,10,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step310488 : Forces 13 101 13 [1,4,11,12,8,10,3,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step310489 : Forces 13 101 13 [1,4,11,0,8,10,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310490 : Forces 13 101 13 [1,4,11,0,8,10,3,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step217511 : Forces 13 101 12 [1,4,11,0,8,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310489⟩, True.intro⟩, step310490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310491 : Forces 13 101 13 [1,4,0,11,8,10,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310492 : Forces 13 101 13 [1,4,12,11,8,10,3,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step310493 : Forces 13 101 13 [1,4,0,11,8,10,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310494 : Forces 13 101 13 [1,4,0,11,8,10,3,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step217512 : Forces 13 101 12 [1,4,0,11,8,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310493⟩, True.intro⟩, step310494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310495 : Forces 13 101 13 [1,4,0,0,8,10,3,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step310496 : Forces 13 101 13 [1,4,12,0,8,10,3,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step310497 : Forces 13 101 13 [1,4,0,12,8,10,3,11,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step310498 : Forces 13 101 13 [1,4,0,0,8,10,3,11,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step217513 : Forces 13 101 12 [1,4,0,0,8,10,3,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step310495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310496⟩, step310497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217514 : Forces 13 101 12 [1,4,0,0,8,10,3,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step140064 : Forces 13 101 11 [1,4,0,0,8,10,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step217510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217511⟩, step217512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217513⟩, True.intro⟩, step217514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217515 : Forces 13 101 12 [1,4,0,0,8,0,3,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step217516 : Forces 13 101 12 [1,4,11,0,8,0,3,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step217517 : Forces 13 101 12 [1,4,0,11,8,0,3,10,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step217518 : Forces 13 101 12 [1,4,0,0,8,11,3,10,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step217519 : Forces 13 101 12 [1,4,0,0,8,0,3,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140065 : Forces 13 101 11 [1,4,0,0,8,0,3,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step217515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217516⟩, step217517⟩, True.intro⟩, step217518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217520 : Forces 13 101 12 [1,4,0,0,8,0,3,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217521 : Forces 13 101 12 [1,4,11,0,8,0,3,0,6,10,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step217522 : Forces 13 101 12 [1,4,0,11,8,0,3,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step217523 : Forces 13 101 12 [1,4,0,0,8,11,3,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step217524 : Forces 13 101 12 [1,4,0,0,8,0,3,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step140066 : Forces 13 101 11 [1,4,0,0,8,0,3,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step217520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217521⟩, step217522⟩, True.intro⟩, step217523⟩, True.intro⟩, step217524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79583 : Forces 13 101 10 [1,4,0,0,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step140061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140062⟩, step140063⟩, True.intro⟩, step140064⟩, True.intro⟩, step140065⟩, True.intro⟩, step140066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37862 : Forces 13 101 9 [1,4,0,0,8,0,3,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79583
  decide +kernel

theorem step140067 : Forces 13 101 11 [1,4,0,0,0,8,3,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310499 : Forces 13 101 13 [1,4,10,0,0,8,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step381986 : Forces 13 101 14 [1,4,10,12,0,8,3,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step447329 : Forces 13 101 17 [1,4,10,12,13,8,3,0,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447330 : Forces 13 101 17 [1,4,10,12,13,8,3,16,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step447331 : Forces 13 101 17 [1,4,10,12,13,8,3,0,6,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step439649 : Forces 13 101 16 [1,4,10,12,13,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step447329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447330⟩, True.intro⟩, step447331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420977 : Forces 13 101 15 [1,4,10,12,13,8,3,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step439649
  decide +kernel

theorem step381987 : Forces 13 101 14 [1,4,10,12,13,8,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step420977
  decide +kernel

theorem step381988 : Forces 13 101 14 [1,4,10,12,0,8,3,13,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step381989 : Forces 13 101 14 [1,4,10,12,0,8,3,0,6,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step310500 : Forces 13 101 13 [1,4,10,12,0,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step381986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381987⟩, True.intro⟩, True.intro⟩, step381988⟩, True.intro⟩, step381989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381990 : Forces 13 101 14 [1,4,10,0,12,8,3,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381991 : Forces 13 101 14 [1,4,10,13,12,8,3,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step381992 : Forces 13 101 14 [1,4,10,0,12,8,3,13,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step381993 : Forces 13 101 14 [1,4,10,0,12,8,3,0,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step310501 : Forces 13 101 13 [1,4,10,0,12,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step381990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381992⟩, True.intro⟩, step381993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310502 : Forces 13 101 13 [1,4,10,0,0,8,3,12,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step310503 : Forces 13 101 13 [1,4,10,0,0,8,3,0,6,12,7,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step217525 : Forces 13 101 12 [1,4,10,0,0,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310500⟩, step310501⟩, True.intro⟩, True.intro⟩, step310502⟩, True.intro⟩, step310503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140068 : Forces 13 101 11 [1,4,10,0,0,8,3,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217525
  decide +kernel

theorem step310504 : Forces 13 101 13 [1,4,0,10,0,8,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step381994 : Forces 13 101 14 [1,4,12,10,0,8,3,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step420978 : Forces 13 101 15 [1,4,12,10,13,8,3,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420979 : Forces 13 101 15 [1,4,12,10,13,8,3,14,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step420980 : Forces 13 101 15 [1,4,12,10,13,8,3,0,6,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step381995 : Forces 13 101 14 [1,4,12,10,13,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step420978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420979⟩, True.intro⟩, step420980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381996 : Forces 13 101 14 [1,4,12,10,0,8,3,13,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step381997 : Forces 13 101 14 [1,4,12,10,0,8,3,0,6,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step310505 : Forces 13 101 13 [1,4,12,10,0,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step381994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381995⟩, True.intro⟩, True.intro⟩, step381996⟩, True.intro⟩, step381997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381998 : Forces 13 101 14 [1,4,0,10,12,8,3,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381999 : Forces 13 101 14 [1,4,13,10,12,8,3,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step382000 : Forces 13 101 14 [1,4,0,10,12,8,3,13,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step382001 : Forces 13 101 14 [1,4,0,10,12,8,3,0,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step310506 : Forces 13 101 13 [1,4,0,10,12,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step381998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382000⟩, True.intro⟩, step382001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382002 : Forces 13 101 14 [1,4,0,10,0,8,3,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382003 : Forces 13 101 14 [1,4,13,10,0,8,3,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step382004 : Forces 13 101 14 [1,4,0,10,13,8,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step382005 : Forces 13 101 14 [1,4,0,10,0,8,3,12,6,13,7,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step310507 : Forces 13 101 13 [1,4,0,10,0,8,3,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step382002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382003⟩, True.intro⟩, step382004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382006 : Forces 13 101 14 [1,4,0,10,0,8,3,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382007 : Forces 13 101 14 [1,4,13,10,0,8,3,0,6,12,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step382008 : Forces 13 101 14 [1,4,0,10,13,8,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step382009 : Forces 13 101 14 [1,4,0,10,0,8,3,13,6,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310508 : Forces 13 101 13 [1,4,0,10,0,8,3,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step382006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382007⟩, True.intro⟩, step382008⟩, True.intro⟩, True.intro⟩, step382009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217526 : Forces 13 101 12 [1,4,0,10,0,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310505⟩, True.intro⟩, step310506⟩, True.intro⟩, True.intro⟩, step310507⟩, True.intro⟩, step310508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140069 : Forces 13 101 11 [1,4,0,10,0,8,3,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217526
  decide +kernel

theorem step310509 : Forces 13 101 13 [1,4,0,0,10,8,3,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step382010 : Forces 13 101 14 [1,4,12,0,10,8,3,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420981 : Forces 13 101 15 [1,4,12,13,10,8,3,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420982 : Forces 13 101 15 [1,4,12,13,10,8,3,14,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step420983 : Forces 13 101 15 [1,4,12,13,10,8,3,0,6,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step382011 : Forces 13 101 14 [1,4,12,13,10,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step420981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420982⟩, True.intro⟩, step420983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382012 : Forces 13 101 14 [1,4,12,0,10,8,3,13,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step420984 : Forces 13 101 15 [1,4,12,0,10,8,3,0,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step420985 : Forces 13 101 15 [1,4,12,14,10,8,3,0,6,13,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step420986 : Forces 13 101 15 [1,4,12,0,10,8,3,14,6,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step382013 : Forces 13 101 14 [1,4,12,0,10,8,3,0,6,13,7,2] [] Required := by
  refine splitGap ?_ step420984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310510 : Forces 13 101 13 [1,4,12,0,10,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step382010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382012⟩, True.intro⟩, step382013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382014 : Forces 13 101 14 [1,4,0,12,10,8,3,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382015 : Forces 13 101 14 [1,4,13,12,10,8,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step382016 : Forces 13 101 14 [1,4,0,12,10,8,3,13,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step382017 : Forces 13 101 14 [1,4,0,12,10,8,3,0,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step310511 : Forces 13 101 13 [1,4,0,12,10,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step382014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382016⟩, True.intro⟩, step382017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310512 : Forces 13 101 13 [1,4,0,0,10,8,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310513 : Forces 13 101 13 [1,4,0,0,10,8,3,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step217527 : Forces 13 101 12 [1,4,0,0,10,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step310509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310510⟩, step310511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310512⟩, True.intro⟩, step310513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140070 : Forces 13 101 11 [1,4,0,0,10,8,3,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217527
  decide +kernel

theorem step310514 : Forces 13 101 13 [1,4,0,0,0,8,3,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step310515 : Forces 13 101 13 [1,4,12,0,0,8,3,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step420987 : Forces 13 101 15 [1,4,0,12,0,8,3,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step420988 : Forces 13 101 15 [1,4,14,12,0,8,3,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step420989 : Forces 13 101 15 [1,4,0,12,14,8,3,10,6,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e24418820c2)] ?_
  decide +kernel

theorem step420990 : Forces 13 101 15 [1,4,0,12,0,8,3,10,6,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step382018 : Forces 13 101 14 [1,4,0,12,0,8,3,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step420987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420988⟩, True.intro⟩, step420989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310516 : Forces 13 101 13 [1,4,0,12,0,8,3,10,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step382018
  decide +kernel

theorem step310517 : Forces 13 101 13 [1,4,0,0,12,8,3,10,6,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x19314914a40f24418820c2),(1,p 0xc94a48b1c318818c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step310518 : Forces 13 101 13 [1,4,0,0,0,8,3,10,6,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step217528 : Forces 13 101 12 [1,4,0,0,0,8,3,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step310514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310515⟩, step310516⟩, step310517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140071 : Forces 13 101 11 [1,4,0,0,0,8,3,10,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217528
  decide +kernel

theorem step310519 : Forces 13 101 13 [1,4,0,0,0,8,3,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310520 : Forces 13 101 13 [1,4,12,0,0,8,3,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step382019 : Forces 13 101 14 [1,4,0,12,0,8,3,0,6,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382020 : Forces 13 101 14 [1,4,13,12,0,8,3,0,6,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382021 : Forces 13 101 14 [1,4,0,12,13,8,3,0,6,10,7,2] [] Required := by
  refine collision 3 5 8 12 25 ?_
  decide +kernel

theorem step382022 : Forces 13 101 14 [1,4,0,12,0,8,3,13,6,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step310521 : Forces 13 101 13 [1,4,0,12,0,8,3,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step382019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382020⟩, True.intro⟩, step382021⟩, True.intro⟩, True.intro⟩, step382022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310522 : Forces 13 101 13 [1,4,0,0,12,8,3,0,6,10,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step310523 : Forces 13 101 13 [1,4,0,0,0,8,3,12,6,10,7,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step217529 : Forces 13 101 12 [1,4,0,0,0,8,3,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step310519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310520⟩, step310521⟩, step310522⟩, True.intro⟩, True.intro⟩, step310523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140072 : Forces 13 101 11 [1,4,0,0,0,8,3,0,6,10,7,2] [] Required := by
  refine advance 5 7 ?_ step217529
  decide +kernel

theorem step79584 : Forces 13 101 10 [1,4,0,0,0,8,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step140067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140068⟩, step140069⟩, step140070⟩, True.intro⟩, True.intro⟩, step140071⟩, True.intro⟩, step140072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37863 : Forces 13 101 9 [1,4,0,0,0,8,3,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79584
  decide +kernel

theorem step37864 : Forces 13 101 9 [1,4,0,0,0,0,3,8,6,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf2c518828c2),(769,p 0x14a50f2c91c318818c2),(770,p 0x1a59218c6),(769,p 0x2108)] ?_
  decide +kernel

theorem step37865 : Forces 13 101 9 [1,4,0,0,0,0,3,0,6,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step16953 : Forces 13 101 8 [1,4,0,0,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step37859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37860⟩, step37861⟩, step37862⟩, step37863⟩, True.intro⟩, step37864⟩, True.intro⟩, step37865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16954 : Forces 13 101 8 [1,4,0,0,0,0,3,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
