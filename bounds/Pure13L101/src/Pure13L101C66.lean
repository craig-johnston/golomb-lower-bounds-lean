import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22872 : Forces 13 101 9 [1,2,0,0,0,6,0,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22873 : Forces 13 101 9 [1,2,8,0,0,6,0,0,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x325a924d120e61a58841842082102),(1,p 0x325a924cf1ce61a58841842082102),(4,p 0x44739c294a)] ?_
  decide +kernel

theorem step101780 : Forces 13 101 11 [1,2,0,8,0,6,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101781 : Forces 13 101 11 [1,2,10,8,0,6,0,0,7,0,4,5] [] Required := by
  refine priced 9999 [(256,p 0x19314932992730f1ca40c51862883142),(770,p 0x3262924d320e61e3148),(1025,p 0x62944d11ce61a2948),(770,p 0x4210)] ?_
  decide +kernel

theorem step167369 : Forces 13 101 12 [1,2,0,8,10,6,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167370 : Forces 13 101 12 [1,2,11,8,10,6,0,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step254544 : Forces 13 101 13 [1,2,0,8,10,6,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254545 : Forces 13 101 13 [1,2,12,8,10,6,11,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step349730 : Forces 13 101 14 [1,2,0,8,10,6,11,12,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349731 : Forces 13 101 14 [1,2,13,8,10,6,11,12,7,0,4,5] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step349732 : Forces 13 101 14 [1,2,0,8,10,6,11,12,7,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step254546 : Forces 13 101 13 [1,2,0,8,10,6,11,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step349730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254547 : Forces 13 101 13 [1,2,0,8,10,6,11,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167371 : Forces 13 101 12 [1,2,0,8,10,6,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254546⟩, True.intro⟩, step254547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167372 : Forces 13 101 12 [1,2,0,8,10,6,0,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step167373 : Forces 13 101 12 [1,2,0,8,10,6,0,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101782 : Forces 13 101 11 [1,2,0,8,10,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167371⟩, step167372⟩, True.intro⟩, step167373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167374 : Forces 13 101 12 [1,2,0,8,0,6,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167375 : Forces 13 101 12 [1,2,11,8,0,6,10,0,7,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step254548 : Forces 13 101 13 [1,2,0,8,11,6,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254549 : Forces 13 101 13 [1,2,12,8,11,6,10,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step254550 : Forces 13 101 13 [1,2,0,8,11,6,10,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254551 : Forces 13 101 13 [1,2,0,8,11,6,10,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167376 : Forces 13 101 12 [1,2,0,8,11,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254550⟩, True.intro⟩, step254551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254552 : Forces 13 101 13 [1,2,0,8,0,6,10,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254553 : Forces 13 101 13 [1,2,12,8,0,6,10,11,7,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d491e3148)] ?_
  decide +kernel

theorem step254554 : Forces 13 101 13 [1,2,0,8,12,6,10,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254555 : Forces 13 101 13 [1,2,0,8,0,6,10,11,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step167377 : Forces 13 101 12 [1,2,0,8,0,6,10,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step254552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254553⟩, True.intro⟩, step254554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167378 : Forces 13 101 12 [1,2,0,8,0,6,10,0,7,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step101783 : Forces 13 101 11 [1,2,0,8,0,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167375⟩, True.intro⟩, step167376⟩, True.intro⟩, True.intro⟩, step167377⟩, True.intro⟩, step167378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167379 : Forces 13 101 12 [1,2,0,8,0,6,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167380 : Forces 13 101 12 [1,2,11,8,0,6,0,10,7,0,4,5] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step167381 : Forces 13 101 12 [1,2,0,8,11,6,0,10,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step167382 : Forces 13 101 12 [1,2,0,8,0,6,11,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step167383 : Forces 13 101 12 [1,2,0,8,0,6,0,10,7,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101784 : Forces 13 101 11 [1,2,0,8,0,6,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167380⟩, True.intro⟩, step167381⟩, True.intro⟩, step167382⟩, True.intro⟩, True.intro⟩, step167383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101785 : Forces 13 101 11 [1,2,0,8,0,6,0,0,7,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e314824418820c2),(417,p 0x4d11ce61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step51295 : Forces 13 101 10 [1,2,0,8,0,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101781⟩, True.intro⟩, step101782⟩, True.intro⟩, step101783⟩, step101784⟩, True.intro⟩, step101785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22874 : Forces 13 101 9 [1,2,0,8,0,6,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51295
  decide +kernel

theorem step101786 : Forces 13 101 11 [1,2,0,0,8,6,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step101787 : Forces 13 101 11 [1,2,10,0,8,6,0,0,7,0,4,5] [] Required := by
  refine priced 10005 [(556,p 0x19314932992730839478c41862083102),(555,p 0x16a5113c73982108),(1667,p 0x5a9444739c2108),(555,p 0x529444739c2108),(1667,p 0x2239ce)] ?_
  decide +kernel

theorem step167384 : Forces 13 101 12 [1,2,0,10,8,6,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167385 : Forces 13 101 12 [1,2,11,10,8,6,0,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254556 : Forces 13 101 13 [1,2,0,10,8,6,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254557 : Forces 13 101 13 [1,2,12,10,8,6,11,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step349733 : Forces 13 101 14 [1,2,0,10,8,6,11,12,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349734 : Forces 13 101 14 [1,2,13,10,8,6,11,12,7,0,4,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step349735 : Forces 13 101 14 [1,2,0,10,8,6,11,12,7,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step254558 : Forces 13 101 13 [1,2,0,10,8,6,11,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step349733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349736 : Forces 13 101 14 [1,2,0,10,8,6,11,0,7,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349737 : Forces 13 101 14 [1,2,13,10,8,6,11,0,7,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349738 : Forces 13 101 14 [1,2,0,10,8,6,11,13,7,12,4,5] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step254559 : Forces 13 101 13 [1,2,0,10,8,6,11,0,7,12,4,5] [] Required := by
  refine splitGap ?_ step349736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167386 : Forces 13 101 12 [1,2,0,10,8,6,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254558⟩, True.intro⟩, step254559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167387 : Forces 13 101 12 [1,2,0,10,8,6,0,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step167388 : Forces 13 101 12 [1,2,0,10,8,6,0,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101788 : Forces 13 101 11 [1,2,0,10,8,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167386⟩, step167387⟩, True.intro⟩, step167388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167389 : Forces 13 101 12 [1,2,0,0,8,6,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167390 : Forces 13 101 12 [1,2,11,0,8,6,10,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254560 : Forces 13 101 13 [1,2,0,11,8,6,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254561 : Forces 13 101 13 [1,2,12,11,8,6,10,0,7,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254562 : Forces 13 101 13 [1,2,0,11,8,6,10,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254563 : Forces 13 101 13 [1,2,0,11,8,6,10,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167391 : Forces 13 101 12 [1,2,0,11,8,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254562⟩, True.intro⟩, step254563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254564 : Forces 13 101 13 [1,2,0,0,8,6,10,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254565 : Forces 13 101 13 [1,2,12,0,8,6,10,11,7,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step349739 : Forces 13 101 14 [1,2,0,12,8,6,10,11,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349740 : Forces 13 101 14 [1,2,13,12,8,6,10,11,7,0,4,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step349741 : Forces 13 101 14 [1,2,0,12,8,6,10,11,7,13,4,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step254566 : Forces 13 101 13 [1,2,0,12,8,6,10,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step349739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254567 : Forces 13 101 13 [1,2,0,0,8,6,10,11,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step167392 : Forces 13 101 12 [1,2,0,0,8,6,10,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step254564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254565⟩, step254566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167393 : Forces 13 101 12 [1,2,0,0,8,6,10,0,7,11,4,5] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step101789 : Forces 13 101 11 [1,2,0,0,8,6,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167390⟩, step167391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167392⟩, True.intro⟩, step167393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167394 : Forces 13 101 12 [1,2,0,0,8,6,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167395 : Forces 13 101 12 [1,2,11,0,8,6,0,10,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254568 : Forces 13 101 13 [1,2,0,11,8,6,0,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254569 : Forces 13 101 13 [1,2,12,11,8,6,0,10,7,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step349742 : Forces 13 101 14 [1,2,0,11,8,6,12,10,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349743 : Forces 13 101 14 [1,2,13,11,8,6,12,10,7,0,4,5] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step349744 : Forces 13 101 14 [1,2,0,11,8,6,12,10,7,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step254570 : Forces 13 101 13 [1,2,0,11,8,6,12,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step349742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254571 : Forces 13 101 13 [1,2,0,11,8,6,0,10,7,12,4,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step167396 : Forces 13 101 12 [1,2,0,11,8,6,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step254568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254570⟩, True.intro⟩, True.intro⟩, step254571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167397 : Forces 13 101 12 [1,2,0,0,8,6,11,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step254572 : Forces 13 101 13 [1,2,0,0,8,6,0,10,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step254573 : Forces 13 101 13 [1,2,12,0,8,6,0,10,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254574 : Forces 13 101 13 [1,2,0,12,8,6,0,10,7,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254575 : Forces 13 101 13 [1,2,0,0,8,6,12,10,7,11,4,5] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step167398 : Forces 13 101 12 [1,2,0,0,8,6,0,10,7,11,4,5] [] Required := by
  refine splitGap ?_ step254572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254573⟩, step254574⟩, True.intro⟩, True.intro⟩, step254575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101790 : Forces 13 101 11 [1,2,0,0,8,6,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167395⟩, step167396⟩, True.intro⟩, True.intro⟩, step167397⟩, True.intro⟩, True.intro⟩, step167398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101791 : Forces 13 101 11 [1,2,0,0,8,6,0,0,7,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step51296 : Forces 13 101 10 [1,2,0,0,8,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101787⟩, step101788⟩, True.intro⟩, True.intro⟩, step101789⟩, step101790⟩, True.intro⟩, step101791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22875 : Forces 13 101 9 [1,2,0,0,8,6,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51296
  decide +kernel

theorem step101792 : Forces 13 101 11 [1,2,0,0,0,6,8,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step101793 : Forces 13 101 11 [1,2,10,0,0,6,8,0,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step167399 : Forces 13 101 12 [1,2,0,10,0,6,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167400 : Forces 13 101 12 [1,2,11,10,0,6,8,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254576 : Forces 13 101 13 [1,2,0,10,11,6,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254577 : Forces 13 101 13 [1,2,12,10,11,6,8,0,7,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254578 : Forces 13 101 13 [1,2,0,10,11,6,8,12,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254579 : Forces 13 101 13 [1,2,0,10,11,6,8,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167401 : Forces 13 101 12 [1,2,0,10,11,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254578⟩, True.intro⟩, step254579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254580 : Forces 13 101 13 [1,2,0,10,0,6,8,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254581 : Forces 13 101 13 [1,2,12,10,0,6,8,11,7,0,4,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step254582 : Forces 13 101 13 [1,2,0,10,12,6,8,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254583 : Forces 13 101 13 [1,2,0,10,0,6,8,11,7,12,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step167402 : Forces 13 101 12 [1,2,0,10,0,6,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step254580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254581⟩, True.intro⟩, step254582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167403 : Forces 13 101 12 [1,2,0,10,0,6,8,0,7,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step101794 : Forces 13 101 11 [1,2,0,10,0,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167400⟩, True.intro⟩, step167401⟩, True.intro⟩, True.intro⟩, step167402⟩, True.intro⟩, step167403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167404 : Forces 13 101 12 [1,2,0,0,10,6,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167405 : Forces 13 101 12 [1,2,11,0,10,6,8,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254584 : Forces 13 101 13 [1,2,0,11,10,6,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254585 : Forces 13 101 13 [1,2,12,11,10,6,8,0,7,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254586 : Forces 13 101 13 [1,2,0,11,10,6,8,12,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254587 : Forces 13 101 13 [1,2,0,11,10,6,8,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167406 : Forces 13 101 12 [1,2,0,11,10,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254586⟩, True.intro⟩, step254587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254588 : Forces 13 101 13 [1,2,0,0,10,6,8,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254589 : Forces 13 101 13 [1,2,12,0,10,6,8,11,7,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step349745 : Forces 13 101 14 [1,2,0,12,10,6,8,11,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349746 : Forces 13 101 14 [1,2,13,12,10,6,8,11,7,0,4,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step349747 : Forces 13 101 14 [1,2,0,12,10,6,8,11,7,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step254590 : Forces 13 101 13 [1,2,0,12,10,6,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step349745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254591 : Forces 13 101 13 [1,2,0,0,10,6,8,11,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167407 : Forces 13 101 12 [1,2,0,0,10,6,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step254588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254589⟩, step254590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254592 : Forces 13 101 13 [1,2,0,0,10,6,8,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step254593 : Forces 13 101 13 [1,2,12,0,10,6,8,0,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254594 : Forces 13 101 13 [1,2,0,12,10,6,8,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step254595 : Forces 13 101 13 [1,2,0,0,10,6,8,12,7,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step167408 : Forces 13 101 12 [1,2,0,0,10,6,8,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step254592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254593⟩, step254594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101795 : Forces 13 101 11 [1,2,0,0,10,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167405⟩, step167406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167407⟩, True.intro⟩, step167408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167409 : Forces 13 101 12 [1,2,0,0,0,6,8,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167410 : Forces 13 101 12 [1,2,11,0,0,6,8,10,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254596 : Forces 13 101 13 [1,2,0,11,0,6,8,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254597 : Forces 13 101 13 [1,2,12,11,0,6,8,10,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254598 : Forces 13 101 13 [1,2,0,11,12,6,8,10,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254599 : Forces 13 101 13 [1,2,0,11,0,6,8,10,7,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step167411 : Forces 13 101 12 [1,2,0,11,0,6,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step254596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254597⟩, True.intro⟩, step254598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167412 : Forces 13 101 12 [1,2,0,0,11,6,8,10,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step167413 : Forces 13 101 12 [1,2,0,0,0,6,8,10,7,11,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step101796 : Forces 13 101 11 [1,2,0,0,0,6,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167410⟩, step167411⟩, step167412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101797 : Forces 13 101 11 [1,2,0,0,0,6,8,0,7,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51297 : Forces 13 101 10 [1,2,0,0,0,6,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101793⟩, step101794⟩, step101795⟩, True.intro⟩, True.intro⟩, step101796⟩, True.intro⟩, step101797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22876 : Forces 13 101 9 [1,2,0,0,0,6,8,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51297
  decide +kernel

theorem step101798 : Forces 13 101 11 [1,2,0,0,0,6,0,8,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step101799 : Forces 13 101 11 [1,2,10,0,0,6,0,8,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step167414 : Forces 13 101 12 [1,2,0,10,0,6,0,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step254600 : Forces 13 101 13 [1,2,11,10,0,6,0,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step254601 : Forces 13 101 13 [1,2,11,10,12,6,0,8,7,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step254602 : Forces 13 101 13 [1,2,11,10,0,6,12,8,7,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step254603 : Forces 13 101 13 [1,2,11,10,0,6,0,8,7,12,4,5] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step167415 : Forces 13 101 12 [1,2,11,10,0,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254601⟩, True.intro⟩, step254602⟩, True.intro⟩, True.intro⟩, step254603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254604 : Forces 13 101 13 [1,2,0,10,11,6,0,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254605 : Forces 13 101 13 [1,2,12,10,11,6,0,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254606 : Forces 13 101 13 [1,2,0,10,11,6,12,8,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254607 : Forces 13 101 13 [1,2,0,10,11,6,0,8,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167416 : Forces 13 101 12 [1,2,0,10,11,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254606⟩, True.intro⟩, True.intro⟩, step254607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254608 : Forces 13 101 13 [1,2,0,10,0,6,11,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254609 : Forces 13 101 13 [1,2,12,10,0,6,11,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step349748 : Forces 13 101 14 [1,2,0,10,12,6,11,8,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349749 : Forces 13 101 14 [1,2,13,10,12,6,11,8,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step349750 : Forces 13 101 14 [1,2,0,10,12,6,11,8,7,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step254610 : Forces 13 101 13 [1,2,0,10,12,6,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step349748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254611 : Forces 13 101 13 [1,2,0,10,0,6,11,8,7,12,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step167417 : Forces 13 101 12 [1,2,0,10,0,6,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254609⟩, True.intro⟩, step254610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167418 : Forces 13 101 12 [1,2,0,10,0,6,0,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101800 : Forces 13 101 11 [1,2,0,10,0,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167415⟩, True.intro⟩, step167416⟩, True.intro⟩, step167417⟩, True.intro⟩, True.intro⟩, step167418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167419 : Forces 13 101 12 [1,2,0,0,10,6,0,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167420 : Forces 13 101 12 [1,2,11,0,10,6,0,8,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step254612 : Forces 13 101 13 [1,2,0,11,10,6,0,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254613 : Forces 13 101 13 [1,2,12,11,10,6,0,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254614 : Forces 13 101 13 [1,2,0,11,10,6,12,8,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254615 : Forces 13 101 13 [1,2,0,11,10,6,0,8,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167421 : Forces 13 101 12 [1,2,0,11,10,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254614⟩, True.intro⟩, True.intro⟩, step254615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254616 : Forces 13 101 13 [1,2,0,0,10,6,11,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254617 : Forces 13 101 13 [1,2,12,0,10,6,11,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step349751 : Forces 13 101 14 [1,2,0,12,10,6,11,8,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349752 : Forces 13 101 14 [1,2,13,12,10,6,11,8,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step349753 : Forces 13 101 14 [1,2,0,12,10,6,11,8,7,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step254618 : Forces 13 101 13 [1,2,0,12,10,6,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step349751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254619 : Forces 13 101 13 [1,2,0,0,10,6,11,8,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167422 : Forces 13 101 12 [1,2,0,0,10,6,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254617⟩, step254618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167423 : Forces 13 101 12 [1,2,0,0,10,6,0,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101801 : Forces 13 101 11 [1,2,0,0,10,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167420⟩, step167421⟩, True.intro⟩, True.intro⟩, step167422⟩, True.intro⟩, True.intro⟩, step167423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167424 : Forces 13 101 12 [1,2,0,0,0,6,10,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167425 : Forces 13 101 12 [1,2,11,0,0,6,10,8,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step254620 : Forces 13 101 13 [1,2,0,11,0,6,10,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254621 : Forces 13 101 13 [1,2,12,11,0,6,10,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254622 : Forces 13 101 13 [1,2,0,11,12,6,10,8,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254623 : Forces 13 101 13 [1,2,0,11,0,6,10,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167426 : Forces 13 101 12 [1,2,0,11,0,6,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254621⟩, True.intro⟩, step254622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254624 : Forces 13 101 13 [1,2,0,0,11,6,10,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254625 : Forces 13 101 13 [1,2,12,0,11,6,10,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step349754 : Forces 13 101 14 [1,2,0,12,11,6,10,8,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349755 : Forces 13 101 14 [1,2,13,12,11,6,10,8,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step349756 : Forces 13 101 14 [1,2,0,12,11,6,10,8,7,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step254626 : Forces 13 101 13 [1,2,0,12,11,6,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step349754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254627 : Forces 13 101 13 [1,2,0,0,11,6,10,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167427 : Forces 13 101 12 [1,2,0,0,11,6,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254625⟩, step254626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167428 : Forces 13 101 12 [1,2,0,0,0,6,10,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101802 : Forces 13 101 11 [1,2,0,0,0,6,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167425⟩, step167426⟩, step167427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101803 : Forces 13 101 11 [1,2,0,0,0,6,0,8,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51298 : Forces 13 101 10 [1,2,0,0,0,6,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step101798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101799⟩, step101800⟩, step101801⟩, True.intro⟩, step101802⟩, True.intro⟩, True.intro⟩, step101803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22877 : Forces 13 101 9 [1,2,0,0,0,6,0,8,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51298
  decide +kernel

theorem step22878 : Forces 13 101 9 [1,2,0,0,0,6,0,0,7,8,4,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10643 : Forces 13 101 8 [1,2,0,0,0,6,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step22872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22873⟩, step22874⟩, step22875⟩, True.intro⟩, step22876⟩, step22877⟩, True.intro⟩, step22878⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
