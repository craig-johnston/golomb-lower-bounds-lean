import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63684 : Forces 13 101 10 [1,7,0,0,0,3,0,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117536 : Forces 13 101 11 [1,7,9,0,0,3,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step187433 : Forces 13 101 12 [1,7,9,10,0,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step187434 : Forces 13 101 12 [1,7,9,10,11,3,0,0,5,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314932992730839439c8),(3,p 0xc96a49344839839ca)] ?_
  decide +kernel

theorem step187435 : Forces 13 101 12 [1,7,9,10,0,3,11,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step187436 : Forces 13 101 12 [1,7,9,10,0,3,0,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187437 : Forces 13 101 12 [1,7,9,10,0,3,0,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117537 : Forces 13 101 11 [1,7,9,10,0,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187434⟩, True.intro⟩, step187435⟩, step187436⟩, True.intro⟩, step187437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187438 : Forces 13 101 12 [1,7,9,0,10,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step187439 : Forces 13 101 12 [1,7,9,11,10,3,0,0,5,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314932992730839439c8),(3,p 0xc96a49344839839ca)] ?_
  decide +kernel

theorem step275533 : Forces 13 101 13 [1,7,9,0,10,3,11,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275534 : Forces 13 101 13 [1,7,9,12,10,3,11,0,5,0,2,4] [] Required := by
  refine priced 10002 [(417,p 0x64c5249928389418420a),(1250,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step275535 : Forces 13 101 13 [1,7,9,0,10,3,11,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275536 : Forces 13 101 13 [1,7,9,0,10,3,11,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187440 : Forces 13 101 12 [1,7,9,0,10,3,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275535⟩, True.intro⟩, step275536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187441 : Forces 13 101 12 [1,7,9,0,10,3,0,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187442 : Forces 13 101 12 [1,7,9,0,10,3,0,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117538 : Forces 13 101 11 [1,7,9,0,10,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187439⟩, True.intro⟩, True.intro⟩, step187440⟩, step187441⟩, True.intro⟩, step187442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187443 : Forces 13 101 12 [1,7,9,0,0,3,10,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step187444 : Forces 13 101 12 [1,7,9,11,0,3,10,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step275537 : Forces 13 101 13 [1,7,9,0,11,3,10,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275538 : Forces 13 101 13 [1,7,9,12,11,3,10,0,5,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step275539 : Forces 13 101 13 [1,7,9,0,11,3,10,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275540 : Forces 13 101 13 [1,7,9,0,11,3,10,0,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187445 : Forces 13 101 12 [1,7,9,0,11,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275539⟩, True.intro⟩, step275540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187446 : Forces 13 101 12 [1,7,9,0,0,3,10,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187447 : Forces 13 101 12 [1,7,9,0,0,3,10,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117539 : Forces 13 101 11 [1,7,9,0,0,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187444⟩, step187445⟩, True.intro⟩, True.intro⟩, step187446⟩, True.intro⟩, step187447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187448 : Forces 13 101 12 [1,7,9,0,0,3,0,10,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step275541 : Forces 13 101 13 [1,7,9,11,0,3,0,10,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275542 : Forces 13 101 13 [1,7,9,11,12,3,0,10,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step275543 : Forces 13 101 13 [1,7,9,11,0,3,12,10,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step275544 : Forces 13 101 13 [1,7,9,11,0,3,0,10,5,12,2,4] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step187449 : Forces 13 101 12 [1,7,9,11,0,3,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step275541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275542⟩, True.intro⟩, step275543⟩, True.intro⟩, True.intro⟩, step275544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275545 : Forces 13 101 13 [1,7,9,0,11,3,0,10,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275546 : Forces 13 101 13 [1,7,9,12,11,3,0,10,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275547 : Forces 13 101 13 [1,7,9,0,11,3,12,10,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step275548 : Forces 13 101 13 [1,7,9,0,11,3,0,10,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187450 : Forces 13 101 12 [1,7,9,0,11,3,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step275545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275546⟩, True.intro⟩, True.intro⟩, step275547⟩, True.intro⟩, True.intro⟩, step275548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275549 : Forces 13 101 13 [1,7,9,0,0,3,11,10,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step275550 : Forces 13 101 13 [1,7,9,12,0,3,11,10,5,0,2,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step275551 : Forces 13 101 13 [1,7,9,0,12,3,11,10,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step275552 : Forces 13 101 13 [1,7,9,0,0,3,11,10,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187451 : Forces 13 101 12 [1,7,9,0,0,3,11,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step275549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275550⟩, step275551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187452 : Forces 13 101 12 [1,7,9,0,0,3,0,10,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117540 : Forces 13 101 11 [1,7,9,0,0,3,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step187448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187449⟩, step187450⟩, True.intro⟩, step187451⟩, True.intro⟩, True.intro⟩, step187452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117541 : Forces 13 101 11 [1,7,9,0,0,3,0,0,5,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63685 : Forces 13 101 10 [1,7,9,0,0,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117537⟩, step117538⟩, True.intro⟩, step117539⟩, step117540⟩, True.intro⟩, step117541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117542 : Forces 13 101 11 [1,7,0,9,0,3,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187453 : Forces 13 101 12 [1,7,10,9,0,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step187454 : Forces 13 101 12 [1,7,10,9,11,3,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step187455 : Forces 13 101 12 [1,7,10,9,0,3,11,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step275553 : Forces 13 101 13 [1,7,10,9,0,3,0,11,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275554 : Forces 13 101 13 [1,7,10,9,12,3,0,11,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step275555 : Forces 13 101 13 [1,7,10,9,0,3,12,11,5,0,2,4] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step275556 : Forces 13 101 13 [1,7,10,9,0,3,0,11,5,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187456 : Forces 13 101 12 [1,7,10,9,0,3,0,11,5,0,2,4] [] Required := by
  refine splitGap ?_ step275553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275554⟩, True.intro⟩, step275555⟩, True.intro⟩, True.intro⟩, step275556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187457 : Forces 13 101 12 [1,7,10,9,0,3,0,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117543 : Forces 13 101 11 [1,7,10,9,0,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187454⟩, True.intro⟩, step187455⟩, step187456⟩, True.intro⟩, step187457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187458 : Forces 13 101 12 [1,7,0,9,10,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step187459 : Forces 13 101 12 [1,7,11,9,10,3,0,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step275557 : Forces 13 101 13 [1,7,0,9,10,3,11,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275558 : Forces 13 101 13 [1,7,12,9,10,3,11,0,5,0,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step275559 : Forces 13 101 13 [1,7,0,9,10,3,11,12,5,0,2,4] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step275560 : Forces 13 101 13 [1,7,0,9,10,3,11,0,5,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187460 : Forces 13 101 12 [1,7,0,9,10,3,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275559⟩, True.intro⟩, step275560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187461 : Forces 13 101 12 [1,7,0,9,10,3,0,11,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187462 : Forces 13 101 12 [1,7,0,9,10,3,0,0,5,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117544 : Forces 13 101 11 [1,7,0,9,10,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187460⟩, step187461⟩, True.intro⟩, step187462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187463 : Forces 13 101 12 [1,7,0,9,0,3,10,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step187464 : Forces 13 101 12 [1,7,11,9,0,3,10,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step275561 : Forces 13 101 13 [1,7,0,9,11,3,10,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275562 : Forces 13 101 13 [1,7,12,9,11,3,10,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step275563 : Forces 13 101 13 [1,7,0,9,11,3,10,12,5,0,2,4] [] Required := by
  refine priced 9996 [(370,p 0x19314918a40c51c628c3c618830c2),(741,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step275564 : Forces 13 101 13 [1,7,0,9,11,3,10,0,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187465 : Forces 13 101 12 [1,7,0,9,11,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275563⟩, True.intro⟩, step275564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187466 : Forces 13 101 12 [1,7,0,9,0,3,10,11,5,0,2,4] [] Required := by
  refine priced 9998 [(385,p 0x3262922d482239482c418820c2),(384,p 0x1931491e39482c418820c2),(385,p 0x1931491e394824418820c2),(384,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step187467 : Forces 13 101 12 [1,7,0,9,0,3,10,0,5,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117545 : Forces 13 101 11 [1,7,0,9,0,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187464⟩, True.intro⟩, step187465⟩, True.intro⟩, True.intro⟩, step187466⟩, True.intro⟩, step187467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187468 : Forces 13 101 12 [1,7,0,9,0,3,0,10,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275565 : Forces 13 101 13 [1,7,11,9,0,3,0,10,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275566 : Forces 13 101 13 [1,7,11,9,12,3,0,10,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step275567 : Forces 13 101 13 [1,7,11,9,0,3,12,10,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step275568 : Forces 13 101 13 [1,7,11,9,0,3,0,10,5,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187469 : Forces 13 101 12 [1,7,11,9,0,3,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step275565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275566⟩, True.intro⟩, step275567⟩, True.intro⟩, True.intro⟩, step275568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187470 : Forces 13 101 12 [1,7,0,9,11,3,0,10,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187471 : Forces 13 101 12 [1,7,0,9,0,3,11,10,5,0,2,4] [] Required := by
  refine priced 10002 [(714,p 0x3262922d4822394834418820c2),(715,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step187472 : Forces 13 101 12 [1,7,0,9,0,3,0,10,5,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117546 : Forces 13 101 11 [1,7,0,9,0,3,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step187468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187469⟩, True.intro⟩, step187470⟩, True.intro⟩, step187471⟩, True.intro⟩, True.intro⟩, step187472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117547 : Forces 13 101 11 [1,7,0,9,0,3,0,0,5,10,2,4] [] Required := by
  refine priced 16 [(2,p 0x5d320e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step63686 : Forces 13 101 10 [1,7,0,9,0,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117543⟩, True.intro⟩, step117544⟩, True.intro⟩, step117545⟩, step117546⟩, True.intro⟩, step117547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117548 : Forces 13 101 11 [1,7,0,0,9,3,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step187473 : Forces 13 101 12 [1,7,10,0,9,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step187474 : Forces 13 101 12 [1,7,10,11,9,3,0,0,5,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314932992730839439c8),(3,p 0xc96a49344839839ca)] ?_
  decide +kernel

theorem step361256 : Forces 13 101 14 [1,7,10,0,9,3,11,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361257 : Forces 13 101 14 [1,7,10,13,9,3,11,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step361258 : Forces 13 101 14 [1,7,10,0,9,3,11,13,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step361259 : Forces 13 101 14 [1,7,10,0,9,3,11,0,5,13,2,4] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step275569 : Forces 13 101 13 [1,7,10,0,9,3,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361258⟩, True.intro⟩, step361259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187475 : Forces 13 101 12 [1,7,10,0,9,3,11,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275569
  decide +kernel

theorem step361260 : Forces 13 101 14 [1,7,10,0,9,3,0,11,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361261 : Forces 13 101 14 [1,7,10,13,9,3,0,11,5,0,2,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step361262 : Forces 13 101 14 [1,7,10,0,9,3,13,11,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step361263 : Forces 13 101 14 [1,7,10,0,9,3,0,11,5,13,2,4] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step275570 : Forces 13 101 13 [1,7,10,0,9,3,0,11,5,0,2,4] [] Required := by
  refine splitGap ?_ step361260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361261⟩, True.intro⟩, True.intro⟩, step361262⟩, True.intro⟩, True.intro⟩, step361263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187476 : Forces 13 101 12 [1,7,10,0,9,3,0,11,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275570
  decide +kernel

theorem step187477 : Forces 13 101 12 [1,7,10,0,9,3,0,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117549 : Forces 13 101 11 [1,7,10,0,9,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187474⟩, True.intro⟩, True.intro⟩, step187475⟩, step187476⟩, True.intro⟩, step187477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187478 : Forces 13 101 12 [1,7,0,10,9,3,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step187479 : Forces 13 101 12 [1,7,11,10,9,3,0,0,5,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step361264 : Forces 13 101 14 [1,7,0,10,9,3,11,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361265 : Forces 13 101 14 [1,7,13,10,9,3,11,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step361266 : Forces 13 101 14 [1,7,0,10,9,3,11,13,5,0,2,4] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step361267 : Forces 13 101 14 [1,7,0,10,9,3,11,0,5,13,2,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step275571 : Forces 13 101 13 [1,7,0,10,9,3,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361266⟩, True.intro⟩, step361267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187480 : Forces 13 101 12 [1,7,0,10,9,3,11,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275571
  decide +kernel

theorem step187481 : Forces 13 101 12 [1,7,0,10,9,3,0,11,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187482 : Forces 13 101 12 [1,7,0,10,9,3,0,0,5,11,2,4] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step117550 : Forces 13 101 11 [1,7,0,10,9,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187480⟩, step187481⟩, True.intro⟩, step187482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187483 : Forces 13 101 12 [1,7,0,0,9,3,10,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step410053 : Forces 13 101 15 [1,7,11,0,9,3,10,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434818 : Forces 13 101 16 [1,7,11,14,9,3,10,0,5,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434819 : Forces 13 101 16 [1,7,11,14,9,3,10,15,5,0,2,4] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step434820 : Forces 13 101 16 [1,7,11,14,9,3,10,0,5,15,2,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step410054 : Forces 13 101 15 [1,7,11,14,9,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step434818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434819⟩, True.intro⟩, step434820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410055 : Forces 13 101 15 [1,7,11,0,9,3,10,14,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step410056 : Forces 13 101 15 [1,7,11,0,9,3,10,0,5,14,2,4] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step361268 : Forces 13 101 14 [1,7,11,0,9,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step410053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410055⟩, True.intro⟩, step410056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275572 : Forces 13 101 13 [1,7,11,0,9,3,10,0,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step361268
  decide +kernel

theorem step187484 : Forces 13 101 12 [1,7,11,0,9,3,10,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275572
  decide +kernel

theorem step410057 : Forces 13 101 15 [1,7,0,11,9,3,10,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step410058 : Forces 13 101 15 [1,7,14,11,9,3,10,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step410059 : Forces 13 101 15 [1,7,0,11,9,3,10,14,5,0,2,4] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step410060 : Forces 13 101 15 [1,7,0,11,9,3,10,0,5,14,2,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step361269 : Forces 13 101 14 [1,7,0,11,9,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step410057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410059⟩, True.intro⟩, step410060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275573 : Forces 13 101 13 [1,7,0,11,9,3,10,0,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step361269
  decide +kernel

theorem step187485 : Forces 13 101 12 [1,7,0,11,9,3,10,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275573
  decide +kernel

theorem step187486 : Forces 13 101 12 [1,7,0,0,9,3,10,11,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step187487 : Forces 13 101 12 [1,7,0,0,9,3,10,0,5,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117551 : Forces 13 101 11 [1,7,0,0,9,3,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187484⟩, step187485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187486⟩, True.intro⟩, step187487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187488 : Forces 13 101 12 [1,7,0,0,9,3,0,10,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step361270 : Forces 13 101 14 [1,7,11,0,9,3,0,10,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361271 : Forces 13 101 14 [1,7,11,13,9,3,0,10,5,0,2,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step410061 : Forces 13 101 15 [1,7,11,0,9,3,13,10,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410062 : Forces 13 101 15 [1,7,11,14,9,3,13,10,5,0,2,4] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step410063 : Forces 13 101 15 [1,7,11,0,9,3,13,10,5,14,2,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step361272 : Forces 13 101 14 [1,7,11,0,9,3,13,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step410061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361273 : Forces 13 101 14 [1,7,11,0,9,3,0,10,5,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step275574 : Forces 13 101 13 [1,7,11,0,9,3,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step361270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361271⟩, True.intro⟩, True.intro⟩, step361272⟩, True.intro⟩, True.intro⟩, step361273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187489 : Forces 13 101 12 [1,7,11,0,9,3,0,10,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275574
  decide +kernel

theorem step187490 : Forces 13 101 12 [1,7,0,11,9,3,0,10,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187491 : Forces 13 101 12 [1,7,0,0,9,3,11,10,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step187492 : Forces 13 101 12 [1,7,0,0,9,3,0,10,5,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step117552 : Forces 13 101 11 [1,7,0,0,9,3,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step187488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187489⟩, step187490⟩, True.intro⟩, True.intro⟩, step187491⟩, True.intro⟩, True.intro⟩, step187492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117553 : Forces 13 101 11 [1,7,0,0,9,3,0,0,5,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63687 : Forces 13 101 10 [1,7,0,0,9,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117549⟩, step117550⟩, True.intro⟩, True.intro⟩, step117551⟩, step117552⟩, True.intro⟩, step117553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117554 : Forces 13 101 11 [1,7,0,0,0,3,9,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step187493 : Forces 13 101 12 [1,7,10,0,0,3,9,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step187494 : Forces 13 101 12 [1,7,10,11,0,3,9,0,5,0,2,4] [] Required := by
  refine priced 10003 [(417,p 0x3262924c941c4a0c4472903146),(833,p 0x193149264a0e25061e3148),(417,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step361274 : Forces 13 101 14 [1,7,10,0,11,3,9,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361275 : Forces 13 101 14 [1,7,10,13,11,3,9,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step361276 : Forces 13 101 14 [1,7,10,0,11,3,9,13,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step361277 : Forces 13 101 14 [1,7,10,0,11,3,9,0,5,13,2,4] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step275575 : Forces 13 101 13 [1,7,10,0,11,3,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361276⟩, True.intro⟩, step361277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187495 : Forces 13 101 12 [1,7,10,0,11,3,9,0,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275575
  decide +kernel

theorem step187496 : Forces 13 101 12 [1,7,10,0,0,3,9,11,5,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e68841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step187497 : Forces 13 101 12 [1,7,10,0,0,3,9,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117555 : Forces 13 101 11 [1,7,10,0,0,3,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187494⟩, step187495⟩, True.intro⟩, True.intro⟩, step187496⟩, True.intro⟩, step187497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117556 : Forces 13 101 11 [1,7,0,10,0,3,9,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step187498 : Forces 13 101 12 [1,7,0,0,10,3,9,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step410064 : Forces 13 101 15 [1,7,11,0,10,3,9,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434821 : Forces 13 101 16 [1,7,11,14,10,3,9,0,5,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434822 : Forces 13 101 16 [1,7,11,14,10,3,9,15,5,0,2,4] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step434823 : Forces 13 101 16 [1,7,11,14,10,3,9,0,5,15,2,4] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step410065 : Forces 13 101 15 [1,7,11,14,10,3,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step434821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434822⟩, True.intro⟩, step434823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410066 : Forces 13 101 15 [1,7,11,0,10,3,9,14,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step410067 : Forces 13 101 15 [1,7,11,0,10,3,9,0,5,14,2,4] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step361278 : Forces 13 101 14 [1,7,11,0,10,3,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step410064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410066⟩, True.intro⟩, step410067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275576 : Forces 13 101 13 [1,7,11,0,10,3,9,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step361278
  decide +kernel

theorem step187499 : Forces 13 101 12 [1,7,11,0,10,3,9,0,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275576
  decide +kernel

theorem step410068 : Forces 13 101 15 [1,7,0,11,10,3,9,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step410069 : Forces 13 101 15 [1,7,14,11,10,3,9,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step410070 : Forces 13 101 15 [1,7,0,11,10,3,9,14,5,0,2,4] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step410071 : Forces 13 101 15 [1,7,0,11,10,3,9,0,5,14,2,4] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step361279 : Forces 13 101 14 [1,7,0,11,10,3,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step410068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410070⟩, True.intro⟩, step410071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275577 : Forces 13 101 13 [1,7,0,11,10,3,9,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step361279
  decide +kernel

theorem step187500 : Forces 13 101 12 [1,7,0,11,10,3,9,0,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275577
  decide +kernel

theorem step187501 : Forces 13 101 12 [1,7,0,0,10,3,9,11,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step187502 : Forces 13 101 12 [1,7,0,0,10,3,9,0,5,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117557 : Forces 13 101 11 [1,7,0,0,10,3,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187499⟩, step187500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187501⟩, True.intro⟩, step187502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117558 : Forces 13 101 11 [1,7,0,0,0,3,9,10,5,0,2,4] [] Required := by
  refine priced 9996 [(370,p 0x19314918a40c51c628c4d33c618830c2),(556,p 0x3262923cd24418820c2),(185,p 0x3262923cd24318818c2)] ?_
  decide +kernel

theorem step117559 : Forces 13 101 11 [1,7,0,0,0,3,9,0,5,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63688 : Forces 13 101 10 [1,7,0,0,0,3,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117555⟩, step117556⟩, step117557⟩, True.intro⟩, True.intro⟩, step117558⟩, True.intro⟩, step117559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117560 : Forces 13 101 11 [1,7,0,0,0,3,0,9,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step187503 : Forces 13 101 12 [1,7,10,0,0,3,0,9,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step275578 : Forces 13 101 13 [1,7,10,11,0,3,0,9,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275579 : Forces 13 101 13 [1,7,10,11,12,3,0,9,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275580 : Forces 13 101 13 [1,7,10,11,0,3,12,9,5,0,2,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step275581 : Forces 13 101 13 [1,7,10,11,0,3,0,9,5,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187504 : Forces 13 101 12 [1,7,10,11,0,3,0,9,5,0,2,4] [] Required := by
  refine splitGap ?_ step275578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275579⟩, True.intro⟩, step275580⟩, True.intro⟩, True.intro⟩, step275581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187505 : Forces 13 101 12 [1,7,10,0,11,3,0,9,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step187506 : Forces 13 101 12 [1,7,10,0,0,3,11,9,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step187507 : Forces 13 101 12 [1,7,10,0,0,3,0,9,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117561 : Forces 13 101 11 [1,7,10,0,0,3,0,9,5,0,2,4] [] Required := by
  refine splitGap ?_ step187503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187504⟩, step187505⟩, True.intro⟩, step187506⟩, True.intro⟩, True.intro⟩, step187507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187508 : Forces 13 101 12 [1,7,0,10,0,3,0,9,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275582 : Forces 13 101 13 [1,7,11,10,0,3,0,9,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275583 : Forces 13 101 13 [1,7,11,10,12,3,0,9,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275584 : Forces 13 101 13 [1,7,11,10,0,3,12,9,5,0,2,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step275585 : Forces 13 101 13 [1,7,11,10,0,3,0,9,5,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187509 : Forces 13 101 12 [1,7,11,10,0,3,0,9,5,0,2,4] [] Required := by
  refine splitGap ?_ step275582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275583⟩, True.intro⟩, step275584⟩, True.intro⟩, True.intro⟩, step275585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187510 : Forces 13 101 12 [1,7,0,10,11,3,0,9,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step187511 : Forces 13 101 12 [1,7,0,10,0,3,11,9,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step187512 : Forces 13 101 12 [1,7,0,10,0,3,0,9,5,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117562 : Forces 13 101 11 [1,7,0,10,0,3,0,9,5,0,2,4] [] Required := by
  refine splitGap ?_ step187508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187509⟩, True.intro⟩, step187510⟩, True.intro⟩, step187511⟩, True.intro⟩, True.intro⟩, step187512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187513 : Forces 13 101 12 [1,7,0,0,10,3,0,9,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step275586 : Forces 13 101 13 [1,7,11,0,10,3,0,9,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275587 : Forces 13 101 13 [1,7,11,12,10,3,0,9,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step275588 : Forces 13 101 13 [1,7,11,0,10,3,12,9,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step275589 : Forces 13 101 13 [1,7,11,0,10,3,0,9,5,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187514 : Forces 13 101 12 [1,7,11,0,10,3,0,9,5,0,2,4] [] Required := by
  refine splitGap ?_ step275586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275587⟩, True.intro⟩, True.intro⟩, step275588⟩, True.intro⟩, True.intro⟩, step275589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187515 : Forces 13 101 12 [1,7,0,11,10,3,0,9,5,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187516 : Forces 13 101 12 [1,7,0,0,10,3,11,9,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step187517 : Forces 13 101 12 [1,7,0,0,10,3,0,9,5,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117563 : Forces 13 101 11 [1,7,0,0,10,3,0,9,5,0,2,4] [] Required := by
  refine splitGap ?_ step187513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187514⟩, step187515⟩, True.intro⟩, True.intro⟩, step187516⟩, True.intro⟩, True.intro⟩, step187517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117564 : Forces 13 101 11 [1,7,0,0,0,3,10,9,5,0,2,4] [] Required := by
  refine priced 10003 [(278,p 0x19314918a40c51c628c4d33c618830c2),(278,p 0x64c52462904cf2c418820c2),(555,p 0x3262923cd24418820c2)] ?_
  decide +kernel

theorem step117565 : Forces 13 101 11 [1,7,0,0,0,3,0,9,5,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step63689 : Forces 13 101 10 [1,7,0,0,0,3,0,9,5,0,2,4] [] Required := by
  refine splitGap ?_ step117560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117561⟩, step117562⟩, step117563⟩, True.intro⟩, step117564⟩, True.intro⟩, True.intro⟩, step117565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63690 : Forces 13 101 10 [1,7,0,0,0,3,0,0,5,9,2,4] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29977 : Forces 13 101 9 [1,7,0,0,0,3,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63685⟩, step63686⟩, step63687⟩, True.intro⟩, step63688⟩, step63689⟩, True.intro⟩, step63690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13795 : Forces 13 101 8 [1,7,0,0,0,3,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29977
  decide +kernel

end Pure13L101
