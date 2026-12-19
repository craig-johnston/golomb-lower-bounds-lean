import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31835 : Forces 13 101 9 [1,3,0,5,0,0,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step31836 : Forces 13 101 9 [1,3,8,5,0,0,7,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step67543 : Forces 13 101 10 [1,3,0,5,8,0,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67544 : Forces 13 101 10 [1,3,9,5,8,0,7,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step123508 : Forces 13 101 11 [1,3,0,5,8,9,7,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step123509 : Forces 13 101 11 [1,3,10,5,8,9,7,0,6,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step123510 : Forces 13 101 11 [1,3,0,5,8,9,7,10,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step123511 : Forces 13 101 11 [1,3,0,5,8,9,7,0,6,10,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step197181 : Forces 13 101 12 [1,3,0,5,8,9,7,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step197182 : Forces 13 101 12 [1,3,11,5,8,9,7,0,6,0,10,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step197183 : Forces 13 101 12 [1,3,0,5,8,9,7,11,6,0,10,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197184 : Forces 13 101 12 [1,3,0,5,8,9,7,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step123512 : Forces 13 101 11 [1,3,0,5,8,9,7,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step197181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197183⟩, True.intro⟩, step197184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67545 : Forces 13 101 10 [1,3,0,5,8,9,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step123508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123510⟩, True.intro⟩, step123511⟩, step123512⟩, True.intro⟩
  decide +kernel

theorem step67546 : Forces 13 101 10 [1,3,0,5,8,0,7,9,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step123513 : Forces 13 101 11 [1,3,0,5,8,0,7,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123514 : Forces 13 101 11 [1,3,10,5,8,0,7,0,6,9,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step197185 : Forces 13 101 12 [1,3,0,5,8,10,7,0,6,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197186 : Forces 13 101 12 [1,3,11,5,8,10,7,0,6,9,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step197187 : Forces 13 101 12 [1,3,0,5,8,10,7,11,6,9,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step197188 : Forces 13 101 12 [1,3,0,5,8,10,7,0,6,9,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step123515 : Forces 13 101 11 [1,3,0,5,8,10,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step197185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197187⟩, True.intro⟩, True.intro⟩, step197188⟩, True.intro⟩
  decide +kernel

theorem step123516 : Forces 13 101 11 [1,3,0,5,8,0,7,10,6,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step197189 : Forces 13 101 12 [1,3,0,5,8,0,7,0,6,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197190 : Forces 13 101 12 [1,3,11,5,8,0,7,0,6,9,10,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step197191 : Forces 13 101 12 [1,3,0,5,8,11,7,0,6,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step197192 : Forces 13 101 12 [1,3,0,5,8,0,7,11,6,9,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step123517 : Forces 13 101 11 [1,3,0,5,8,0,7,0,6,9,10,2] [] Required := by
  refine splitGap ?_ step197189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197190⟩, True.intro⟩, True.intro⟩, step197191⟩, True.intro⟩, step197192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67547 : Forces 13 101 10 [1,3,0,5,8,0,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step123513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123514⟩, True.intro⟩, True.intro⟩, step123515⟩, True.intro⟩, step123516⟩, True.intro⟩, True.intro⟩, step123517⟩, True.intro⟩
  decide +kernel

theorem step123518 : Forces 13 101 11 [1,3,0,5,8,0,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123519 : Forces 13 101 11 [1,3,10,5,8,0,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step286614 : Forces 13 101 13 [1,3,0,5,8,10,7,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286615 : Forces 13 101 13 [1,3,12,5,8,10,7,0,6,0,9,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286616 : Forces 13 101 13 [1,3,0,5,8,10,7,12,6,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step286617 : Forces 13 101 13 [1,3,0,5,8,10,7,0,6,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step197193 : Forces 13 101 12 [1,3,0,5,8,10,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step286614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286616⟩, True.intro⟩, step286617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123520 : Forces 13 101 11 [1,3,0,5,8,10,7,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197193
  decide +kernel

theorem step123521 : Forces 13 101 11 [1,3,0,5,8,0,7,10,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step286618 : Forces 13 101 13 [1,3,0,5,8,0,7,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286619 : Forces 13 101 13 [1,3,12,5,8,0,7,0,6,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286620 : Forces 13 101 13 [1,3,0,5,8,12,7,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step286621 : Forces 13 101 13 [1,3,0,5,8,0,7,12,6,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step197194 : Forces 13 101 12 [1,3,0,5,8,0,7,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step286618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286619⟩, True.intro⟩, True.intro⟩, step286620⟩, True.intro⟩, step286621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123522 : Forces 13 101 11 [1,3,0,5,8,0,7,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step197194
  decide +kernel

theorem step67548 : Forces 13 101 10 [1,3,0,5,8,0,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step123518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123519⟩, True.intro⟩, True.intro⟩, step123520⟩, True.intro⟩, step123521⟩, True.intro⟩, step123522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31837 : Forces 13 101 9 [1,3,0,5,8,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step67543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67544⟩, True.intro⟩, True.intro⟩, step67545⟩, True.intro⟩, step67546⟩, True.intro⟩, step67547⟩, step67548⟩, True.intro⟩
  decide +kernel

theorem step67549 : Forces 13 101 10 [1,3,0,5,0,8,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step67550 : Forces 13 101 10 [1,3,9,5,0,8,7,0,6,0,0,2] [] Required := by
  refine priced 5000 [(135,p 0x32c98a495250712830f1ca40c51852882942),(608,p 0x6593149264a0e21061e3148),(203,p 0x6552949264a0e21061a2948)] ?_
  decide +kernel

theorem step123523 : Forces 13 101 11 [1,3,0,5,9,8,7,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step123524 : Forces 13 101 11 [1,3,10,5,9,8,7,0,6,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123525 : Forces 13 101 11 [1,3,0,5,9,8,7,10,6,0,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123526 : Forces 13 101 11 [1,3,0,5,9,8,7,0,6,10,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a18b499310714830a4144a083c718838c2),(833,p 0x64c5a862d254941c420c2c418820c2)] ?_
  decide +kernel

theorem step197195 : Forces 13 101 12 [1,3,0,5,9,8,7,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step197196 : Forces 13 101 12 [1,3,11,5,9,8,7,0,6,0,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step197197 : Forces 13 101 12 [1,3,0,5,9,8,7,11,6,0,10,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197198 : Forces 13 101 12 [1,3,0,5,9,8,7,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step123527 : Forces 13 101 11 [1,3,0,5,9,8,7,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step197195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197197⟩, True.intro⟩, step197198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67551 : Forces 13 101 10 [1,3,0,5,9,8,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step123523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123525⟩, True.intro⟩, step123526⟩, step123527⟩, True.intro⟩
  decide +kernel

theorem step67552 : Forces 13 101 10 [1,3,0,5,0,8,7,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step67553 : Forces 13 101 10 [1,3,0,5,0,8,7,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step123528 : Forces 13 101 11 [1,3,0,5,0,8,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step123529 : Forces 13 101 11 [1,3,10,5,0,8,7,0,6,0,9,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123530 : Forces 13 101 11 [1,3,0,5,10,8,7,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step286622 : Forces 13 101 13 [1,3,0,5,0,8,7,10,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286623 : Forces 13 101 13 [1,3,12,5,0,8,7,10,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step286624 : Forces 13 101 13 [1,3,0,5,12,8,7,10,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286625 : Forces 13 101 13 [1,3,0,5,0,8,7,10,6,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step197199 : Forces 13 101 12 [1,3,0,5,0,8,7,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step286622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286623⟩, True.intro⟩, step286624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123531 : Forces 13 101 11 [1,3,0,5,0,8,7,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197199
  decide +kernel

theorem step286626 : Forces 13 101 13 [1,3,0,5,0,8,7,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286627 : Forces 13 101 13 [1,3,12,5,0,8,7,0,6,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286628 : Forces 13 101 13 [1,3,0,5,12,8,7,0,6,10,9,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step286629 : Forces 13 101 13 [1,3,0,5,0,8,7,12,6,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step197200 : Forces 13 101 12 [1,3,0,5,0,8,7,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step286626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286627⟩, True.intro⟩, step286628⟩, True.intro⟩, True.intro⟩, step286629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123532 : Forces 13 101 11 [1,3,0,5,0,8,7,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step197200
  decide +kernel

theorem step67554 : Forces 13 101 10 [1,3,0,5,0,8,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step123528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123529⟩, True.intro⟩, step123530⟩, True.intro⟩, True.intro⟩, step123531⟩, True.intro⟩, step123532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31838 : Forces 13 101 9 [1,3,0,5,0,8,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step67549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67550⟩, True.intro⟩, step67551⟩, True.intro⟩, True.intro⟩, step67552⟩, True.intro⟩, step67553⟩, step67554⟩, True.intro⟩
  decide +kernel

theorem step67555 : Forces 13 101 10 [1,3,0,5,0,0,7,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step67556 : Forces 13 101 10 [1,3,9,5,0,0,7,8,6,0,0,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step67557 : Forces 13 101 10 [1,3,0,5,9,0,7,8,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step123533 : Forces 13 101 11 [1,3,0,5,0,9,7,8,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123534 : Forces 13 101 11 [1,3,10,5,0,9,7,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123535 : Forces 13 101 11 [1,3,0,5,10,9,7,8,6,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123536 : Forces 13 101 11 [1,3,0,5,0,9,7,8,6,10,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step197201 : Forces 13 101 12 [1,3,0,5,0,9,7,8,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step197202 : Forces 13 101 12 [1,3,11,5,0,9,7,8,6,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step197203 : Forces 13 101 12 [1,3,0,5,11,9,7,8,6,0,10,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step197204 : Forces 13 101 12 [1,3,0,5,0,9,7,8,6,11,10,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step123537 : Forces 13 101 11 [1,3,0,5,0,9,7,8,6,0,10,2] [] Required := by
  refine splitGap ?_ step197201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197202⟩, True.intro⟩, step197203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67558 : Forces 13 101 10 [1,3,0,5,0,9,7,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step123533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123534⟩, True.intro⟩, step123535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123536⟩, step123537⟩, True.intro⟩
  decide +kernel

theorem step67559 : Forces 13 101 10 [1,3,0,5,0,0,7,8,6,9,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step123538 : Forces 13 101 11 [1,3,0,5,0,0,7,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step123539 : Forces 13 101 11 [1,3,10,5,0,0,7,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step123540 : Forces 13 101 11 [1,3,0,5,10,0,7,8,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step286630 : Forces 13 101 13 [1,3,0,5,0,10,7,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286631 : Forces 13 101 13 [1,3,12,5,0,10,7,8,6,0,9,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step286632 : Forces 13 101 13 [1,3,0,5,12,10,7,8,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step286633 : Forces 13 101 13 [1,3,0,5,0,10,7,8,6,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step197205 : Forces 13 101 12 [1,3,0,5,0,10,7,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step286630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286631⟩, True.intro⟩, step286632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123541 : Forces 13 101 11 [1,3,0,5,0,10,7,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197205
  decide +kernel

theorem step123542 : Forces 13 101 11 [1,3,0,5,0,0,7,8,6,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step67560 : Forces 13 101 10 [1,3,0,5,0,0,7,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step123538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123539⟩, True.intro⟩, step123540⟩, step123541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31839 : Forces 13 101 9 [1,3,0,5,0,0,7,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step67555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67556⟩, True.intro⟩, step67557⟩, step67558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67559⟩, step67560⟩, True.intro⟩
  decide +kernel

theorem step67561 : Forces 13 101 10 [1,3,0,5,0,0,7,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67562 : Forces 13 101 10 [1,3,9,5,0,0,7,0,6,8,0,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step67563 : Forces 13 101 10 [1,3,0,5,9,0,7,0,6,8,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step67564 : Forces 13 101 10 [1,3,0,5,0,9,7,0,6,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step67565 : Forces 13 101 10 [1,3,0,5,0,0,7,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step123543 : Forces 13 101 11 [1,3,0,5,0,0,7,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123544 : Forces 13 101 11 [1,3,10,5,0,0,7,0,6,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step286634 : Forces 13 101 13 [1,3,0,5,10,0,7,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286635 : Forces 13 101 13 [1,3,12,5,10,0,7,0,6,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286636 : Forces 13 101 13 [1,3,0,5,10,12,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step286637 : Forces 13 101 13 [1,3,0,5,10,0,7,12,6,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197206 : Forces 13 101 12 [1,3,0,5,10,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step286634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286635⟩, True.intro⟩, True.intro⟩, step286636⟩, True.intro⟩, step286637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123545 : Forces 13 101 11 [1,3,0,5,10,0,7,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step197206
  decide +kernel

theorem step123546 : Forces 13 101 11 [1,3,0,5,0,10,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123547 : Forces 13 101 11 [1,3,0,5,0,0,7,10,6,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step67566 : Forces 13 101 10 [1,3,0,5,0,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step123543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123544⟩, True.intro⟩, step123545⟩, step123546⟩, True.intro⟩, step123547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31840 : Forces 13 101 9 [1,3,0,5,0,0,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step67561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67562⟩, True.intro⟩, step67563⟩, step67564⟩, True.intro⟩, step67565⟩, True.intro⟩, True.intro⟩, step67566⟩, True.intro⟩
  decide +kernel

theorem step67567 : Forces 13 101 10 [1,3,0,5,0,0,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67568 : Forces 13 101 10 [1,3,9,5,0,0,7,0,6,0,8,2] [] Required := by
  refine priced 10000 [(339,p 0x1931492a4a0e4cf18a40a51852882942),(847,p 0x64c52499283933c62902946),(509,p 0x64b524992838f3452902946),(169,p 0x1321071a294a)] ?_
  decide +kernel

theorem step197207 : Forces 13 101 12 [1,3,0,5,9,0,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197208 : Forces 13 101 12 [1,3,11,5,9,0,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step286638 : Forces 13 101 13 [1,3,0,5,9,11,7,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286639 : Forces 13 101 13 [1,3,12,5,9,11,7,0,6,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step286640 : Forces 13 101 13 [1,3,0,5,9,11,7,12,6,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286641 : Forces 13 101 13 [1,3,0,5,9,11,7,0,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step197209 : Forces 13 101 12 [1,3,0,5,9,11,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step286638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286640⟩, True.intro⟩, step286641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286642 : Forces 13 101 13 [1,3,0,5,9,0,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286643 : Forces 13 101 13 [1,3,12,5,9,0,7,11,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367081 : Forces 13 101 14 [1,3,0,5,9,12,7,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367082 : Forces 13 101 14 [1,3,13,5,9,12,7,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367083 : Forces 13 101 14 [1,3,0,5,9,12,7,11,6,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step286644 : Forces 13 101 13 [1,3,0,5,9,12,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step367081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286645 : Forces 13 101 13 [1,3,0,5,9,0,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197210 : Forces 13 101 12 [1,3,0,5,9,0,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step286642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286643⟩, True.intro⟩, True.intro⟩, step286644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286646 : Forces 13 101 13 [1,3,0,5,9,0,7,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286647 : Forces 13 101 13 [1,3,12,5,9,0,7,0,6,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286648 : Forces 13 101 13 [1,3,0,5,9,12,7,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286649 : Forces 13 101 13 [1,3,0,5,9,0,7,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step197211 : Forces 13 101 12 [1,3,0,5,9,0,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step286646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286647⟩, True.intro⟩, True.intro⟩, step286648⟩, True.intro⟩, step286649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123548 : Forces 13 101 11 [1,3,0,5,9,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step197207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197208⟩, True.intro⟩, True.intro⟩, step197209⟩, True.intro⟩, step197210⟩, True.intro⟩, step197211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67569 : Forces 13 101 10 [1,3,0,5,9,0,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123548
  decide +kernel

theorem step197212 : Forces 13 101 12 [1,3,0,5,0,9,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197213 : Forces 13 101 12 [1,3,11,5,0,9,7,0,6,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step197214 : Forces 13 101 12 [1,3,0,5,11,9,7,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step286650 : Forces 13 101 13 [1,3,0,5,0,9,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286651 : Forces 13 101 13 [1,3,12,5,0,9,7,11,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286652 : Forces 13 101 13 [1,3,0,5,12,9,7,11,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286653 : Forces 13 101 13 [1,3,0,5,0,9,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197215 : Forces 13 101 12 [1,3,0,5,0,9,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step286650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286651⟩, True.intro⟩, step286652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286654 : Forces 13 101 13 [1,3,0,5,0,9,7,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286655 : Forces 13 101 13 [1,3,12,5,0,9,7,0,6,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286656 : Forces 13 101 13 [1,3,0,5,12,9,7,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286657 : Forces 13 101 13 [1,3,0,5,0,9,7,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step197216 : Forces 13 101 12 [1,3,0,5,0,9,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step286654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286655⟩, True.intro⟩, step286656⟩, True.intro⟩, True.intro⟩, step286657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123549 : Forces 13 101 11 [1,3,0,5,0,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step197212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197213⟩, True.intro⟩, step197214⟩, True.intro⟩, True.intro⟩, step197215⟩, True.intro⟩, step197216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67570 : Forces 13 101 10 [1,3,0,5,0,9,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123549
  decide +kernel

theorem step197217 : Forces 13 101 12 [1,3,0,5,0,0,7,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197218 : Forces 13 101 12 [1,3,11,5,0,0,7,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step197219 : Forces 13 101 12 [1,3,0,5,11,0,7,9,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step286658 : Forces 13 101 13 [1,3,0,5,0,11,7,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286659 : Forces 13 101 13 [1,3,12,5,0,11,7,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step367084 : Forces 13 101 14 [1,3,0,5,12,11,7,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367085 : Forces 13 101 14 [1,3,13,5,12,11,7,9,6,0,8,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step367086 : Forces 13 101 14 [1,3,0,5,12,11,7,9,6,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step286660 : Forces 13 101 13 [1,3,0,5,12,11,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step367084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286661 : Forces 13 101 13 [1,3,0,5,0,11,7,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step197220 : Forces 13 101 12 [1,3,0,5,0,11,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step286658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286659⟩, True.intro⟩, step286660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197221 : Forces 13 101 12 [1,3,0,5,0,0,7,9,6,11,8,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step123550 : Forces 13 101 11 [1,3,0,5,0,0,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step197217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197218⟩, True.intro⟩, step197219⟩, step197220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67571 : Forces 13 101 10 [1,3,0,5,0,0,7,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123550
  decide +kernel

theorem step197222 : Forces 13 101 12 [1,3,0,5,0,0,7,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197223 : Forces 13 101 12 [1,3,11,5,0,0,7,0,6,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286662 : Forces 13 101 13 [1,3,0,5,11,0,7,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286663 : Forces 13 101 13 [1,3,12,5,11,0,7,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286664 : Forces 13 101 13 [1,3,0,5,11,12,7,0,6,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step286665 : Forces 13 101 13 [1,3,0,5,11,0,7,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197224 : Forces 13 101 12 [1,3,0,5,11,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step286662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286663⟩, True.intro⟩, True.intro⟩, step286664⟩, True.intro⟩, step286665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286666 : Forces 13 101 13 [1,3,0,5,0,11,7,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286667 : Forces 13 101 13 [1,3,12,5,0,11,7,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286668 : Forces 13 101 13 [1,3,0,5,12,11,7,0,6,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step286669 : Forces 13 101 13 [1,3,0,5,0,11,7,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197225 : Forces 13 101 12 [1,3,0,5,0,11,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step286666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286667⟩, True.intro⟩, step286668⟩, True.intro⟩, True.intro⟩, step286669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197226 : Forces 13 101 12 [1,3,0,5,0,0,7,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123551 : Forces 13 101 11 [1,3,0,5,0,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step197222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197223⟩, True.intro⟩, step197224⟩, step197225⟩, True.intro⟩, step197226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67572 : Forces 13 101 10 [1,3,0,5,0,0,7,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123551
  decide +kernel

theorem step31841 : Forces 13 101 9 [1,3,0,5,0,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step67567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67568⟩, True.intro⟩, step67569⟩, step67570⟩, True.intro⟩, step67571⟩, True.intro⟩, step67572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14367 : Forces 13 101 8 [1,3,0,5,0,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step31835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31836⟩, True.intro⟩, step31837⟩, step31838⟩, True.intro⟩, step31839⟩, True.intro⟩, step31840⟩, step31841⟩, True.intro⟩
  decide +kernel

theorem step31842 : Forces 13 101 9 [1,3,0,5,0,0,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step31843 : Forces 13 101 9 [1,3,8,5,0,0,0,7,6,0,0,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step31844 : Forces 13 101 9 [1,3,0,5,8,0,0,7,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step67573 : Forces 13 101 10 [1,3,0,5,0,8,0,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67574 : Forces 13 101 10 [1,3,9,5,0,8,0,7,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step67575 : Forces 13 101 10 [1,3,0,5,9,8,0,7,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step123552 : Forces 13 101 11 [1,3,0,5,0,8,9,7,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123553 : Forces 13 101 11 [1,3,10,5,0,8,9,7,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123554 : Forces 13 101 11 [1,3,0,5,10,8,9,7,6,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98a48c520528e34518828c2),(588,p 0x1964c5245a902c518828c2),(589,p 0xcb252921c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step123555 : Forces 13 101 11 [1,3,0,5,0,8,9,7,6,10,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step197227 : Forces 13 101 12 [1,3,0,5,0,8,9,7,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step197228 : Forces 13 101 12 [1,3,11,5,0,8,9,7,6,0,10,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step197229 : Forces 13 101 12 [1,3,0,5,11,8,9,7,6,0,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step197230 : Forces 13 101 12 [1,3,0,5,0,8,9,7,6,11,10,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step123556 : Forces 13 101 11 [1,3,0,5,0,8,9,7,6,0,10,2] [] Required := by
  refine splitGap ?_ step197227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197228⟩, True.intro⟩, step197229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67576 : Forces 13 101 10 [1,3,0,5,0,8,9,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step123552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123553⟩, True.intro⟩, step123554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123555⟩, step123556⟩, True.intro⟩
  decide +kernel

theorem step67577 : Forces 13 101 10 [1,3,0,5,0,8,0,7,6,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e61e39482c518828c2)] ?_
  decide +kernel

theorem step123557 : Forces 13 101 11 [1,3,0,5,0,8,0,7,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123558 : Forces 13 101 11 [1,3,10,5,0,8,0,7,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123559 : Forces 13 101 11 [1,3,0,5,10,8,0,7,6,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step286670 : Forces 13 101 13 [1,3,0,5,0,8,10,7,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286671 : Forces 13 101 13 [1,3,12,5,0,8,10,7,6,0,9,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286672 : Forces 13 101 13 [1,3,0,5,12,8,10,7,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286673 : Forces 13 101 13 [1,3,0,5,0,8,10,7,6,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step197231 : Forces 13 101 12 [1,3,0,5,0,8,10,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step286670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286671⟩, True.intro⟩, step286672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123560 : Forces 13 101 11 [1,3,0,5,0,8,10,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197231
  decide +kernel

theorem step123561 : Forces 13 101 11 [1,3,0,5,0,8,0,7,6,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step67578 : Forces 13 101 10 [1,3,0,5,0,8,0,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step123557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123558⟩, True.intro⟩, step123559⟩, True.intro⟩, step123560⟩, True.intro⟩, True.intro⟩, step123561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31845 : Forces 13 101 9 [1,3,0,5,0,8,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step67573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67574⟩, True.intro⟩, step67575⟩, True.intro⟩, step67576⟩, True.intro⟩, True.intro⟩, step67577⟩, step67578⟩, True.intro⟩
  decide +kernel

theorem step67579 : Forces 13 101 10 [1,3,0,5,0,0,8,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step67580 : Forces 13 101 10 [1,3,9,5,0,0,8,7,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step67581 : Forces 13 101 10 [1,3,0,5,9,0,8,7,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step123562 : Forces 13 101 11 [1,3,0,5,0,9,8,7,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123563 : Forces 13 101 11 [1,3,10,5,0,9,8,7,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123564 : Forces 13 101 11 [1,3,0,5,10,9,8,7,6,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123565 : Forces 13 101 11 [1,3,0,5,0,9,8,7,6,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step197232 : Forces 13 101 12 [1,3,0,5,0,9,8,7,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step197233 : Forces 13 101 12 [1,3,11,5,0,9,8,7,6,0,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step197234 : Forces 13 101 12 [1,3,0,5,11,9,8,7,6,0,10,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520528e34618830c2),(1,p 0xc98a48c520528e2c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step197235 : Forces 13 101 12 [1,3,0,5,0,9,8,7,6,11,10,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step123566 : Forces 13 101 11 [1,3,0,5,0,9,8,7,6,0,10,2] [] Required := by
  refine splitGap ?_ step197232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197233⟩, True.intro⟩, step197234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67582 : Forces 13 101 10 [1,3,0,5,0,9,8,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step123562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123563⟩, True.intro⟩, step123564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123565⟩, step123566⟩, True.intro⟩
  decide +kernel

theorem step67583 : Forces 13 101 10 [1,3,0,5,0,0,8,7,6,9,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step123567 : Forces 13 101 11 [1,3,0,5,0,0,8,7,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step123568 : Forces 13 101 11 [1,3,10,5,0,0,8,7,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step123569 : Forces 13 101 11 [1,3,0,5,10,0,8,7,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step286674 : Forces 13 101 13 [1,3,0,5,0,10,8,7,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286675 : Forces 13 101 13 [1,3,12,5,0,10,8,7,6,0,9,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step286676 : Forces 13 101 13 [1,3,0,5,12,10,8,7,6,0,9,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step286677 : Forces 13 101 13 [1,3,0,5,0,10,8,7,6,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step197236 : Forces 13 101 12 [1,3,0,5,0,10,8,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step286674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286675⟩, True.intro⟩, step286676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123570 : Forces 13 101 11 [1,3,0,5,0,10,8,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197236
  decide +kernel

theorem step123571 : Forces 13 101 11 [1,3,0,5,0,0,8,7,6,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step67584 : Forces 13 101 10 [1,3,0,5,0,0,8,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step123567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123568⟩, True.intro⟩, step123569⟩, step123570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31846 : Forces 13 101 9 [1,3,0,5,0,0,8,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step67579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67580⟩, True.intro⟩, step67581⟩, step67582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67583⟩, step67584⟩, True.intro⟩
  decide +kernel

theorem step31847 : Forces 13 101 9 [1,3,0,5,0,0,0,7,6,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step67585 : Forces 13 101 10 [1,3,0,5,0,0,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step67586 : Forces 13 101 10 [1,3,9,5,0,0,0,7,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step197237 : Forces 13 101 12 [1,3,0,5,9,0,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197238 : Forces 13 101 12 [1,3,11,5,9,0,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step286678 : Forces 13 101 13 [1,3,0,5,9,11,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286679 : Forces 13 101 13 [1,3,12,5,9,11,0,7,6,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step286680 : Forces 13 101 13 [1,3,0,5,9,11,12,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286681 : Forces 13 101 13 [1,3,0,5,9,11,0,7,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step197239 : Forces 13 101 12 [1,3,0,5,9,11,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step286678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286680⟩, True.intro⟩, True.intro⟩, step286681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286682 : Forces 13 101 13 [1,3,0,5,9,0,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286683 : Forces 13 101 13 [1,3,12,5,9,0,11,7,6,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e318a),(5000,p 0x318c)] ?_
  decide +kernel

theorem step286684 : Forces 13 101 13 [1,3,0,5,9,12,11,7,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step286685 : Forces 13 101 13 [1,3,0,5,9,0,11,7,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197240 : Forces 13 101 12 [1,3,0,5,9,0,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step286682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286683⟩, True.intro⟩, True.intro⟩, step286684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197241 : Forces 13 101 12 [1,3,0,5,9,0,0,7,6,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step123572 : Forces 13 101 11 [1,3,0,5,9,0,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step197237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197238⟩, True.intro⟩, True.intro⟩, step197239⟩, step197240⟩, True.intro⟩, True.intro⟩, step197241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67587 : Forces 13 101 10 [1,3,0,5,9,0,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123572
  decide +kernel

theorem step197242 : Forces 13 101 12 [1,3,0,5,0,9,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197243 : Forces 13 101 12 [1,3,11,5,0,9,0,7,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520992730d18a40a51852882942),(1,p 0xa94a4911ce6162948)] ?_
  decide +kernel

theorem step286686 : Forces 13 101 13 [1,3,0,5,11,9,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286687 : Forces 13 101 13 [1,3,12,5,11,9,0,7,6,0,8,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step286688 : Forces 13 101 13 [1,3,0,5,11,9,12,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286689 : Forces 13 101 13 [1,3,0,5,11,9,0,7,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step197244 : Forces 13 101 12 [1,3,0,5,11,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step286686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286688⟩, True.intro⟩, True.intro⟩, step286689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286690 : Forces 13 101 13 [1,3,0,5,0,9,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286691 : Forces 13 101 13 [1,3,12,5,0,9,11,7,6,0,8,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step413151 : Forces 13 101 15 [1,3,0,5,12,9,11,7,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413152 : Forces 13 101 15 [1,3,14,5,12,9,11,7,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413153 : Forces 13 101 15 [1,3,0,5,12,9,11,7,6,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step367087 : Forces 13 101 14 [1,3,0,5,12,9,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step413151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286692 : Forces 13 101 13 [1,3,0,5,12,9,11,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step367087
  decide +kernel

theorem step286693 : Forces 13 101 13 [1,3,0,5,0,9,11,7,6,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step197245 : Forces 13 101 12 [1,3,0,5,0,9,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step286690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286691⟩, True.intro⟩, step286692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197246 : Forces 13 101 12 [1,3,0,5,0,9,0,7,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step123573 : Forces 13 101 11 [1,3,0,5,0,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step197242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197243⟩, True.intro⟩, step197244⟩, True.intro⟩, step197245⟩, True.intro⟩, True.intro⟩, step197246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67588 : Forces 13 101 10 [1,3,0,5,0,9,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123573
  decide +kernel

theorem step197247 : Forces 13 101 12 [1,3,0,5,0,0,9,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197248 : Forces 13 101 12 [1,3,11,5,0,0,9,7,6,0,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step197249 : Forces 13 101 12 [1,3,0,5,11,0,9,7,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step286694 : Forces 13 101 13 [1,3,0,5,0,11,9,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286695 : Forces 13 101 13 [1,3,12,5,0,11,9,7,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step413154 : Forces 13 101 15 [1,3,0,5,12,11,9,7,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413155 : Forces 13 101 15 [1,3,14,5,12,11,9,7,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step413156 : Forces 13 101 15 [1,3,0,5,12,11,9,7,6,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step367088 : Forces 13 101 14 [1,3,0,5,12,11,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step413154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286696 : Forces 13 101 13 [1,3,0,5,12,11,9,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step367088
  decide +kernel

theorem step286697 : Forces 13 101 13 [1,3,0,5,0,11,9,7,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step197250 : Forces 13 101 12 [1,3,0,5,0,11,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step286694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286695⟩, True.intro⟩, step286696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197251 : Forces 13 101 12 [1,3,0,5,0,0,9,7,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step123574 : Forces 13 101 11 [1,3,0,5,0,0,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step197247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197248⟩, True.intro⟩, step197249⟩, step197250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67589 : Forces 13 101 10 [1,3,0,5,0,0,9,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123574
  decide +kernel

theorem step67590 : Forces 13 101 10 [1,3,0,5,0,0,0,7,6,9,8,2] [] Required := by
  refine priced 9999 [(769,p 0x2689e31482c418820c2),(769,p 0x2679e314824418820c2),(770,p 0x1e6962948)] ?_
  decide +kernel

theorem step31848 : Forces 13 101 9 [1,3,0,5,0,0,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step67585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67586⟩, True.intro⟩, step67587⟩, step67588⟩, step67589⟩, True.intro⟩, True.intro⟩, step67590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14368 : Forces 13 101 8 [1,3,0,5,0,0,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step31842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31843⟩, True.intro⟩, step31844⟩, step31845⟩, step31846⟩, True.intro⟩, True.intro⟩, step31847⟩, step31848⟩, True.intro⟩
  decide +kernel

end Pure13L101
