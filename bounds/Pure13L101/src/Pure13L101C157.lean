import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24223 : Forces 13 101 9 [1,2,0,0,0,7,0,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24224 : Forces 13 101 9 [1,2,8,0,0,7,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54288 : Forces 13 101 10 [1,2,0,8,0,7,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54289 : Forces 13 101 10 [1,2,9,8,0,7,0,0,5,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce61a2948)] ?_
  decide +kernel

theorem step170775 : Forces 13 101 12 [1,2,0,8,9,7,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step170776 : Forces 13 101 12 [1,2,11,8,9,7,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258429 : Forces 13 101 13 [1,2,0,8,9,7,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258430 : Forces 13 101 13 [1,2,12,8,9,7,11,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step258431 : Forces 13 101 13 [1,2,0,8,9,7,11,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258432 : Forces 13 101 13 [1,2,0,8,9,7,11,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170777 : Forces 13 101 12 [1,2,0,8,9,7,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258431⟩, True.intro⟩, step258432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170778 : Forces 13 101 12 [1,2,0,8,9,7,0,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170779 : Forces 13 101 12 [1,2,0,8,9,7,0,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step105246 : Forces 13 101 11 [1,2,0,8,9,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170777⟩, step170778⟩, True.intro⟩, step170779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54290 : Forces 13 101 10 [1,2,0,8,9,7,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105246
  decide +kernel

theorem step170780 : Forces 13 101 12 [1,2,0,8,0,7,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step258433 : Forces 13 101 13 [1,2,11,8,0,7,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step258434 : Forces 13 101 13 [1,2,11,8,12,7,9,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step258435 : Forces 13 101 13 [1,2,11,8,0,7,9,12,5,0,6,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step258436 : Forces 13 101 13 [1,2,11,8,0,7,9,0,5,12,6,4] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step170781 : Forces 13 101 12 [1,2,11,8,0,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258434⟩, True.intro⟩, True.intro⟩, step258435⟩, True.intro⟩, step258436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258437 : Forces 13 101 13 [1,2,0,8,11,7,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258438 : Forces 13 101 13 [1,2,12,8,11,7,9,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step258439 : Forces 13 101 13 [1,2,0,8,11,7,9,12,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258440 : Forces 13 101 13 [1,2,0,8,11,7,9,0,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170782 : Forces 13 101 12 [1,2,0,8,11,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258439⟩, True.intro⟩, step258440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170783 : Forces 13 101 12 [1,2,0,8,0,7,9,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170784 : Forces 13 101 12 [1,2,0,8,0,7,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105247 : Forces 13 101 11 [1,2,0,8,0,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170781⟩, True.intro⟩, step170782⟩, True.intro⟩, True.intro⟩, step170783⟩, True.intro⟩, step170784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54291 : Forces 13 101 10 [1,2,0,8,0,7,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105247
  decide +kernel

theorem step170785 : Forces 13 101 12 [1,2,0,8,0,7,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170786 : Forces 13 101 12 [1,2,11,8,0,7,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258441 : Forces 13 101 13 [1,2,0,8,11,7,0,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258442 : Forces 13 101 13 [1,2,12,8,11,7,0,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258443 : Forces 13 101 13 [1,2,0,8,11,7,12,9,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258444 : Forces 13 101 13 [1,2,0,8,11,7,0,9,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170787 : Forces 13 101 12 [1,2,0,8,11,7,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258443⟩, True.intro⟩, True.intro⟩, step258444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258445 : Forces 13 101 13 [1,2,0,8,0,7,11,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258446 : Forces 13 101 13 [1,2,12,8,0,7,11,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258447 : Forces 13 101 13 [1,2,0,8,12,7,11,9,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step258448 : Forces 13 101 13 [1,2,0,8,0,7,11,9,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170788 : Forces 13 101 12 [1,2,0,8,0,7,11,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258446⟩, True.intro⟩, step258447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170789 : Forces 13 101 12 [1,2,0,8,0,7,0,9,5,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step105248 : Forces 13 101 11 [1,2,0,8,0,7,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170786⟩, True.intro⟩, step170787⟩, True.intro⟩, step170788⟩, True.intro⟩, True.intro⟩, step170789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54292 : Forces 13 101 10 [1,2,0,8,0,7,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105248
  decide +kernel

theorem step54293 : Forces 13 101 10 [1,2,0,8,0,7,0,0,5,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24225 : Forces 13 101 9 [1,2,0,8,0,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54289⟩, True.intro⟩, step54290⟩, True.intro⟩, step54291⟩, step54292⟩, True.intro⟩, step54293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54294 : Forces 13 101 10 [1,2,0,0,8,7,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54295 : Forces 13 101 10 [1,2,9,0,8,7,0,0,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step170790 : Forces 13 101 12 [1,2,0,9,8,7,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step170791 : Forces 13 101 12 [1,2,11,9,8,7,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258449 : Forces 13 101 13 [1,2,0,9,8,7,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258450 : Forces 13 101 13 [1,2,12,9,8,7,11,0,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258451 : Forces 13 101 13 [1,2,0,9,8,7,11,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258452 : Forces 13 101 13 [1,2,0,9,8,7,11,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170792 : Forces 13 101 12 [1,2,0,9,8,7,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258451⟩, True.intro⟩, step258452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258453 : Forces 13 101 13 [1,2,0,9,8,7,0,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258454 : Forces 13 101 13 [1,2,12,9,8,7,0,11,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258455 : Forces 13 101 13 [1,2,0,9,8,7,12,11,5,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258456 : Forces 13 101 13 [1,2,0,9,8,7,0,11,5,12,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step170793 : Forces 13 101 12 [1,2,0,9,8,7,0,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258455⟩, True.intro⟩, True.intro⟩, step258456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170794 : Forces 13 101 12 [1,2,0,9,8,7,0,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step105249 : Forces 13 101 11 [1,2,0,9,8,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170792⟩, step170793⟩, True.intro⟩, step170794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54296 : Forces 13 101 10 [1,2,0,9,8,7,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105249
  decide +kernel

theorem step170795 : Forces 13 101 12 [1,2,0,0,8,7,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step258457 : Forces 13 101 13 [1,2,11,0,8,7,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step258458 : Forces 13 101 13 [1,2,11,12,8,7,9,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258459 : Forces 13 101 13 [1,2,11,0,8,7,9,12,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step258460 : Forces 13 101 13 [1,2,11,0,8,7,9,0,5,12,6,4] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step170796 : Forces 13 101 12 [1,2,11,0,8,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step258458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258459⟩, True.intro⟩, step258460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258461 : Forces 13 101 13 [1,2,0,11,8,7,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258462 : Forces 13 101 13 [1,2,12,11,8,7,9,0,5,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258463 : Forces 13 101 13 [1,2,0,11,8,7,9,12,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step350960 : Forces 13 101 14 [1,2,0,11,8,7,9,0,5,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350961 : Forces 13 101 14 [1,2,13,11,8,7,9,0,5,12,6,4] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step350962 : Forces 13 101 14 [1,2,0,11,8,7,9,13,5,12,6,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step258464 : Forces 13 101 13 [1,2,0,11,8,7,9,0,5,12,6,4] [] Required := by
  refine splitGap ?_ step350960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170797 : Forces 13 101 12 [1,2,0,11,8,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258463⟩, True.intro⟩, step258464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170798 : Forces 13 101 12 [1,2,0,0,8,7,9,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170799 : Forces 13 101 12 [1,2,0,0,8,7,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105250 : Forces 13 101 11 [1,2,0,0,8,7,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170796⟩, step170797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170798⟩, True.intro⟩, step170799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54297 : Forces 13 101 10 [1,2,0,0,8,7,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105250
  decide +kernel

theorem step170800 : Forces 13 101 12 [1,2,0,0,8,7,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170801 : Forces 13 101 12 [1,2,11,0,8,7,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258465 : Forces 13 101 13 [1,2,0,11,8,7,0,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258466 : Forces 13 101 13 [1,2,12,11,8,7,0,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258467 : Forces 13 101 13 [1,2,0,11,8,7,12,9,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258468 : Forces 13 101 13 [1,2,0,11,8,7,0,9,5,12,6,4] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step170802 : Forces 13 101 12 [1,2,0,11,8,7,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258467⟩, True.intro⟩, True.intro⟩, step258468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258469 : Forces 13 101 13 [1,2,0,0,8,7,11,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258470 : Forces 13 101 13 [1,2,12,0,8,7,11,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258471 : Forces 13 101 13 [1,2,0,12,8,7,11,9,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step258472 : Forces 13 101 13 [1,2,0,0,8,7,11,9,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170803 : Forces 13 101 12 [1,2,0,0,8,7,11,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258470⟩, step258471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170804 : Forces 13 101 12 [1,2,0,0,8,7,0,9,5,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step105251 : Forces 13 101 11 [1,2,0,0,8,7,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170801⟩, step170802⟩, True.intro⟩, True.intro⟩, step170803⟩, True.intro⟩, True.intro⟩, step170804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54298 : Forces 13 101 10 [1,2,0,0,8,7,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105251
  decide +kernel

theorem step54299 : Forces 13 101 10 [1,2,0,0,8,7,0,0,5,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step24226 : Forces 13 101 9 [1,2,0,0,8,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54295⟩, step54296⟩, True.intro⟩, True.intro⟩, step54297⟩, step54298⟩, True.intro⟩, step54299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54300 : Forces 13 101 10 [1,2,0,0,0,7,8,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step54301 : Forces 13 101 10 [1,2,9,0,0,7,8,0,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step170805 : Forces 13 101 12 [1,2,0,9,0,7,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step258473 : Forces 13 101 13 [1,2,11,9,0,7,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step258474 : Forces 13 101 13 [1,2,11,9,12,7,8,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258475 : Forces 13 101 13 [1,2,11,9,0,7,8,12,5,0,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step258476 : Forces 13 101 13 [1,2,11,9,0,7,8,0,5,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step170806 : Forces 13 101 12 [1,2,11,9,0,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258474⟩, True.intro⟩, True.intro⟩, step258475⟩, True.intro⟩, step258476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258477 : Forces 13 101 13 [1,2,0,9,11,7,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258478 : Forces 13 101 13 [1,2,12,9,11,7,8,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258479 : Forces 13 101 13 [1,2,0,9,11,7,8,12,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step258480 : Forces 13 101 13 [1,2,0,9,11,7,8,0,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170807 : Forces 13 101 12 [1,2,0,9,11,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258479⟩, True.intro⟩, step258480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258481 : Forces 13 101 13 [1,2,0,9,0,7,8,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258482 : Forces 13 101 13 [1,2,12,9,0,7,8,11,5,0,6,4] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step258483 : Forces 13 101 13 [1,2,0,9,12,7,8,11,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step258484 : Forces 13 101 13 [1,2,0,9,0,7,8,11,5,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170808 : Forces 13 101 12 [1,2,0,9,0,7,8,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258482⟩, True.intro⟩, step258483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170809 : Forces 13 101 12 [1,2,0,9,0,7,8,0,5,11,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step105252 : Forces 13 101 11 [1,2,0,9,0,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170806⟩, True.intro⟩, step170807⟩, True.intro⟩, True.intro⟩, step170808⟩, True.intro⟩, step170809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54302 : Forces 13 101 10 [1,2,0,9,0,7,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105252
  decide +kernel

theorem step170810 : Forces 13 101 12 [1,2,0,0,9,7,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step258485 : Forces 13 101 13 [1,2,11,0,9,7,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step258486 : Forces 13 101 13 [1,2,11,12,9,7,8,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258487 : Forces 13 101 13 [1,2,11,0,9,7,8,12,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step258488 : Forces 13 101 13 [1,2,11,0,9,7,8,0,5,12,6,4] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step170811 : Forces 13 101 12 [1,2,11,0,9,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step258486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258487⟩, True.intro⟩, step258488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258489 : Forces 13 101 13 [1,2,0,11,9,7,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258490 : Forces 13 101 13 [1,2,12,11,9,7,8,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258491 : Forces 13 101 13 [1,2,0,11,9,7,8,12,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step258492 : Forces 13 101 13 [1,2,0,11,9,7,8,0,5,12,6,4] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step170812 : Forces 13 101 12 [1,2,0,11,9,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258491⟩, True.intro⟩, step258492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170813 : Forces 13 101 12 [1,2,0,0,9,7,8,11,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170814 : Forces 13 101 12 [1,2,0,0,9,7,8,0,5,11,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105253 : Forces 13 101 11 [1,2,0,0,9,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170811⟩, step170812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170813⟩, True.intro⟩, step170814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54303 : Forces 13 101 10 [1,2,0,0,9,7,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105253
  decide +kernel

theorem step170815 : Forces 13 101 12 [1,2,0,0,0,7,8,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170816 : Forces 13 101 12 [1,2,11,0,0,7,8,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258493 : Forces 13 101 13 [1,2,0,11,0,7,8,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258494 : Forces 13 101 13 [1,2,12,11,0,7,8,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350963 : Forces 13 101 14 [1,2,0,11,12,7,8,9,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350964 : Forces 13 101 14 [1,2,13,11,12,7,8,9,5,0,6,4] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step350965 : Forces 13 101 14 [1,2,0,11,12,7,8,9,5,13,6,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step258495 : Forces 13 101 13 [1,2,0,11,12,7,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step350963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258496 : Forces 13 101 13 [1,2,0,11,0,7,8,9,5,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170817 : Forces 13 101 12 [1,2,0,11,0,7,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258494⟩, True.intro⟩, step258495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258497 : Forces 13 101 13 [1,2,0,0,11,7,8,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258498 : Forces 13 101 13 [1,2,12,0,11,7,8,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350966 : Forces 13 101 14 [1,2,0,12,11,7,8,9,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350967 : Forces 13 101 14 [1,2,13,12,11,7,8,9,5,0,6,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step350968 : Forces 13 101 14 [1,2,0,12,11,7,8,9,5,13,6,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step258499 : Forces 13 101 13 [1,2,0,12,11,7,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step350966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258500 : Forces 13 101 13 [1,2,0,0,11,7,8,9,5,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170818 : Forces 13 101 12 [1,2,0,0,11,7,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258498⟩, step258499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170819 : Forces 13 101 12 [1,2,0,0,0,7,8,9,5,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step105254 : Forces 13 101 11 [1,2,0,0,0,7,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170816⟩, step170817⟩, step170818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54304 : Forces 13 101 10 [1,2,0,0,0,7,8,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105254
  decide +kernel

theorem step54305 : Forces 13 101 10 [1,2,0,0,0,7,8,0,5,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step24227 : Forces 13 101 9 [1,2,0,0,0,7,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54301⟩, step54302⟩, step54303⟩, True.intro⟩, True.intro⟩, step54304⟩, True.intro⟩, step54305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54306 : Forces 13 101 10 [1,2,0,0,0,7,0,8,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54307 : Forces 13 101 10 [1,2,9,0,0,7,0,8,5,0,6,4] [] Required := by
  refine priced 10000 [(909,p 0x19314914a41324e61e58841842082102),(455,p 0x2e52921ce71a2108),(2272,p 0x52941ce7162108),(909,p 0x1ce7162108),(1819,p 0x162108),(454,p 0x294a)] ?_
  decide +kernel

theorem step170820 : Forces 13 101 12 [1,2,0,9,0,7,0,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170821 : Forces 13 101 12 [1,2,11,9,0,7,0,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258501 : Forces 13 101 13 [1,2,0,9,11,7,0,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258502 : Forces 13 101 13 [1,2,12,9,11,7,0,8,5,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step258503 : Forces 13 101 13 [1,2,0,9,11,7,12,8,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step258504 : Forces 13 101 13 [1,2,0,9,11,7,0,8,5,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170822 : Forces 13 101 12 [1,2,0,9,11,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258503⟩, True.intro⟩, True.intro⟩, step258504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258505 : Forces 13 101 13 [1,2,0,9,0,7,11,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258506 : Forces 13 101 13 [1,2,12,9,0,7,11,8,5,0,6,4] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step258507 : Forces 13 101 13 [1,2,0,9,12,7,11,8,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step258508 : Forces 13 101 13 [1,2,0,9,0,7,11,8,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170823 : Forces 13 101 12 [1,2,0,9,0,7,11,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258506⟩, True.intro⟩, step258507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170824 : Forces 13 101 12 [1,2,0,9,0,7,0,8,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105255 : Forces 13 101 11 [1,2,0,9,0,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170821⟩, True.intro⟩, step170822⟩, True.intro⟩, step170823⟩, True.intro⟩, True.intro⟩, step170824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54308 : Forces 13 101 10 [1,2,0,9,0,7,0,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105255
  decide +kernel

theorem step170825 : Forces 13 101 12 [1,2,0,0,9,7,0,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170826 : Forces 13 101 12 [1,2,11,0,9,7,0,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258509 : Forces 13 101 13 [1,2,0,11,9,7,0,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258510 : Forces 13 101 13 [1,2,12,11,9,7,0,8,5,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step258511 : Forces 13 101 13 [1,2,0,11,9,7,12,8,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step258512 : Forces 13 101 13 [1,2,0,11,9,7,0,8,5,12,6,4] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step170827 : Forces 13 101 12 [1,2,0,11,9,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258511⟩, True.intro⟩, True.intro⟩, step258512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258513 : Forces 13 101 13 [1,2,0,0,9,7,11,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258514 : Forces 13 101 13 [1,2,12,0,9,7,11,8,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step258515 : Forces 13 101 13 [1,2,0,12,9,7,11,8,5,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258516 : Forces 13 101 13 [1,2,0,0,9,7,11,8,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170828 : Forces 13 101 12 [1,2,0,0,9,7,11,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258514⟩, step258515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170829 : Forces 13 101 12 [1,2,0,0,9,7,0,8,5,11,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105256 : Forces 13 101 11 [1,2,0,0,9,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170826⟩, step170827⟩, True.intro⟩, True.intro⟩, step170828⟩, True.intro⟩, True.intro⟩, step170829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54309 : Forces 13 101 10 [1,2,0,0,9,7,0,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105256
  decide +kernel

theorem step170830 : Forces 13 101 12 [1,2,0,0,0,7,9,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170831 : Forces 13 101 12 [1,2,11,0,0,7,9,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258517 : Forces 13 101 13 [1,2,0,11,0,7,9,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258518 : Forces 13 101 13 [1,2,12,11,0,7,9,8,5,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step404843 : Forces 13 101 15 [1,2,0,11,12,7,9,8,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404844 : Forces 13 101 15 [1,2,14,11,12,7,9,8,5,0,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404845 : Forces 13 101 15 [1,2,0,11,12,7,9,8,5,14,6,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step350969 : Forces 13 101 14 [1,2,0,11,12,7,9,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step404843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258519 : Forces 13 101 13 [1,2,0,11,12,7,9,8,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step350969
  decide +kernel

theorem step258520 : Forces 13 101 13 [1,2,0,11,0,7,9,8,5,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170832 : Forces 13 101 12 [1,2,0,11,0,7,9,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258518⟩, True.intro⟩, step258519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258521 : Forces 13 101 13 [1,2,0,0,11,7,9,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258522 : Forces 13 101 13 [1,2,12,0,11,7,9,8,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step258523 : Forces 13 101 13 [1,2,0,12,11,7,9,8,5,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258524 : Forces 13 101 13 [1,2,0,0,11,7,9,8,5,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170833 : Forces 13 101 12 [1,2,0,0,11,7,9,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258522⟩, step258523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170834 : Forces 13 101 12 [1,2,0,0,0,7,9,8,5,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step105257 : Forces 13 101 11 [1,2,0,0,0,7,9,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170831⟩, step170832⟩, step170833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54310 : Forces 13 101 10 [1,2,0,0,0,7,9,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105257
  decide +kernel

theorem step54311 : Forces 13 101 10 [1,2,0,0,0,7,0,8,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24228 : Forces 13 101 9 [1,2,0,0,0,7,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step54306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54307⟩, step54308⟩, step54309⟩, True.intro⟩, step54310⟩, True.intro⟩, True.intro⟩, step54311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24229 : Forces 13 101 9 [1,2,0,0,0,7,0,0,5,8,6,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step10985 : Forces 13 101 8 [1,2,0,0,0,7,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step24223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24224⟩, step24225⟩, step24226⟩, True.intro⟩, step24227⟩, step24228⟩, True.intro⟩, step24229⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
