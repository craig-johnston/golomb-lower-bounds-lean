import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75336 : Forces 13 101 10 [1,7,0,3,0,0,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step75337 : Forces 13 101 10 [1,7,9,3,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 9998 [(370,p 0x3262925d34cf1ca40c51852882942),(1111,p 0xc98a4934d13462902946),(371,p 0xa5289a27962948),(370,p 0x89e318c)] ?_
  decide +kernel

theorem step135230 : Forces 13 101 11 [1,7,0,3,9,0,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step135231 : Forces 13 101 11 [1,7,10,3,9,0,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step211782 : Forces 13 101 12 [1,7,0,3,9,10,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211783 : Forces 13 101 12 [1,7,11,3,9,10,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step377540 : Forces 13 101 14 [1,7,0,3,9,10,11,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377541 : Forces 13 101 14 [1,7,13,3,9,10,11,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step418507 : Forces 13 101 15 [1,7,0,3,9,10,11,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418508 : Forces 13 101 15 [1,7,14,3,9,10,11,13,5,0,4,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step418509 : Forces 13 101 15 [1,7,0,3,9,10,11,13,5,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step377542 : Forces 13 101 14 [1,7,0,3,9,10,11,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step418507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377543 : Forces 13 101 14 [1,7,0,3,9,10,11,0,5,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step304337 : Forces 13 101 13 [1,7,0,3,9,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step377540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377542⟩, True.intro⟩, step377543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211784 : Forces 13 101 12 [1,7,0,3,9,10,11,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304337
  decide +kernel

theorem step377544 : Forces 13 101 14 [1,7,0,3,9,10,0,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step377545 : Forces 13 101 14 [1,7,13,3,9,10,0,11,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step418510 : Forces 13 101 15 [1,7,0,3,9,10,13,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418511 : Forces 13 101 15 [1,7,14,3,9,10,13,11,5,0,4,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step418512 : Forces 13 101 15 [1,7,0,3,9,10,13,11,5,14,4,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step377546 : Forces 13 101 14 [1,7,0,3,9,10,13,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step418510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377547 : Forces 13 101 14 [1,7,0,3,9,10,0,11,5,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step304338 : Forces 13 101 13 [1,7,0,3,9,10,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step377544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377546⟩, True.intro⟩, True.intro⟩, step377547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211785 : Forces 13 101 12 [1,7,0,3,9,10,0,11,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304338
  decide +kernel

theorem step211786 : Forces 13 101 12 [1,7,0,3,9,10,0,0,5,11,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step135232 : Forces 13 101 11 [1,7,0,3,9,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211784⟩, step211785⟩, True.intro⟩, step211786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211787 : Forces 13 101 12 [1,7,0,3,9,0,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211788 : Forces 13 101 12 [1,7,11,3,9,0,10,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step377548 : Forces 13 101 14 [1,7,0,3,9,11,10,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377549 : Forces 13 101 14 [1,7,13,3,9,11,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step377550 : Forces 13 101 14 [1,7,0,3,9,11,10,13,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step418513 : Forces 13 101 15 [1,7,0,3,9,11,10,0,5,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418514 : Forces 13 101 15 [1,7,14,3,9,11,10,0,5,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418515 : Forces 13 101 15 [1,7,0,3,9,11,10,14,5,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step377551 : Forces 13 101 14 [1,7,0,3,9,11,10,0,5,13,4,2] [] Required := by
  refine splitGap ?_ step418513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304339 : Forces 13 101 13 [1,7,0,3,9,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step377548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377550⟩, True.intro⟩, step377551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211789 : Forces 13 101 12 [1,7,0,3,9,11,10,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304339
  decide +kernel

theorem step377552 : Forces 13 101 14 [1,7,0,3,9,0,10,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377553 : Forces 13 101 14 [1,7,13,3,9,0,10,11,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step418516 : Forces 13 101 15 [1,7,0,3,9,13,10,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418517 : Forces 13 101 15 [1,7,14,3,9,13,10,11,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step418518 : Forces 13 101 15 [1,7,0,3,9,13,10,11,5,14,4,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step377554 : Forces 13 101 14 [1,7,0,3,9,13,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step418516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377555 : Forces 13 101 14 [1,7,0,3,9,0,10,11,5,13,4,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step304340 : Forces 13 101 13 [1,7,0,3,9,0,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step377552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377553⟩, True.intro⟩, True.intro⟩, step377554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211790 : Forces 13 101 12 [1,7,0,3,9,0,10,11,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304340
  decide +kernel

theorem step211791 : Forces 13 101 12 [1,7,0,3,9,0,10,0,5,11,4,2] [] Required := by
  refine priced 25 [(1,p 0x32520e44731439882c518828c2),(1,p 0x324a0e44731439882c518828c2),(1,p 0x324a0e44731439882c418820c2),(4,p 0x318c)] ?_
  decide +kernel

theorem step135233 : Forces 13 101 11 [1,7,0,3,9,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211788⟩, True.intro⟩, True.intro⟩, step211789⟩, True.intro⟩, step211790⟩, True.intro⟩, step211791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211792 : Forces 13 101 12 [1,7,0,3,9,0,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step211793 : Forces 13 101 12 [1,7,11,3,9,0,0,10,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step377556 : Forces 13 101 14 [1,7,0,3,9,11,0,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step377557 : Forces 13 101 14 [1,7,13,3,9,11,0,10,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step377558 : Forces 13 101 14 [1,7,0,3,9,11,13,10,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step377559 : Forces 13 101 14 [1,7,0,3,9,11,0,10,5,13,4,2] [] Required := by
  refine priced 7 [(1,p 0x990730739439c82c418820c2)] ?_
  decide +kernel

theorem step304341 : Forces 13 101 13 [1,7,0,3,9,11,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step377556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377558⟩, True.intro⟩, True.intro⟩, step377559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211794 : Forces 13 101 12 [1,7,0,3,9,11,0,10,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304341
  decide +kernel

theorem step377560 : Forces 13 101 14 [1,7,0,3,9,0,11,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377561 : Forces 13 101 14 [1,7,13,3,9,0,11,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step418519 : Forces 13 101 15 [1,7,0,3,9,13,11,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418520 : Forces 13 101 15 [1,7,14,3,9,13,11,10,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step418521 : Forces 13 101 15 [1,7,0,3,9,13,11,10,5,14,4,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step377562 : Forces 13 101 14 [1,7,0,3,9,13,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step418519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377563 : Forces 13 101 14 [1,7,0,3,9,0,11,10,5,13,4,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step304342 : Forces 13 101 13 [1,7,0,3,9,0,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step377560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377561⟩, True.intro⟩, True.intro⟩, step377562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211795 : Forces 13 101 12 [1,7,0,3,9,0,11,10,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304342
  decide +kernel

theorem step211796 : Forces 13 101 12 [1,7,0,3,9,0,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135234 : Forces 13 101 11 [1,7,0,3,9,0,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step211792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211793⟩, True.intro⟩, True.intro⟩, step211794⟩, step211795⟩, True.intro⟩, True.intro⟩, step211796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135235 : Forces 13 101 11 [1,7,0,3,9,0,0,0,5,10,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x5513c6314318824418820c2),(3333,p 0x89e318c)] ?_
  decide +kernel

theorem step75338 : Forces 13 101 10 [1,7,0,3,9,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step135230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135231⟩, True.intro⟩, True.intro⟩, step135232⟩, step135233⟩, step135234⟩, True.intro⟩, step135235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135236 : Forces 13 101 11 [1,7,0,3,0,9,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135237 : Forces 13 101 11 [1,7,10,3,0,9,0,0,5,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x1931492e992730f1ca40c51852882942),(2,p 0x64c5249a641cc3462902946),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step211797 : Forces 13 101 12 [1,7,0,3,10,9,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211798 : Forces 13 101 12 [1,7,11,3,10,9,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step304343 : Forces 13 101 13 [1,7,0,3,10,9,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304344 : Forces 13 101 13 [1,7,12,3,10,9,11,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step418522 : Forces 13 101 15 [1,7,0,3,10,9,11,12,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418523 : Forces 13 101 15 [1,7,14,3,10,9,11,12,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step418524 : Forces 13 101 15 [1,7,0,3,10,9,11,12,5,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step377564 : Forces 13 101 14 [1,7,0,3,10,9,11,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step418522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304345 : Forces 13 101 13 [1,7,0,3,10,9,11,12,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step377564
  decide +kernel

theorem step418525 : Forces 13 101 15 [1,7,0,3,10,9,11,0,5,12,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418526 : Forces 13 101 15 [1,7,14,3,10,9,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step418527 : Forces 13 101 15 [1,7,0,3,10,9,11,14,5,12,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step377565 : Forces 13 101 14 [1,7,0,3,10,9,11,0,5,12,4,2] [] Required := by
  refine splitGap ?_ step418525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304346 : Forces 13 101 13 [1,7,0,3,10,9,11,0,5,12,4,2] [] Required := by
  refine advance 3 5 ?_ step377565
  decide +kernel

theorem step211799 : Forces 13 101 12 [1,7,0,3,10,9,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304345⟩, True.intro⟩, step304346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304347 : Forces 13 101 13 [1,7,0,3,10,9,0,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step304348 : Forces 13 101 13 [1,7,12,3,10,9,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step418528 : Forces 13 101 15 [1,7,0,3,10,9,12,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418529 : Forces 13 101 15 [1,7,14,3,10,9,12,11,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step418530 : Forces 13 101 15 [1,7,0,3,10,9,12,11,5,14,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step377566 : Forces 13 101 14 [1,7,0,3,10,9,12,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step418528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304349 : Forces 13 101 13 [1,7,0,3,10,9,12,11,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step377566
  decide +kernel

theorem step304350 : Forces 13 101 13 [1,7,0,3,10,9,0,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211800 : Forces 13 101 12 [1,7,0,3,10,9,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step304347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304349⟩, True.intro⟩, True.intro⟩, step304350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211801 : Forces 13 101 12 [1,7,0,3,10,9,0,0,5,11,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step135238 : Forces 13 101 11 [1,7,0,3,10,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211799⟩, step211800⟩, True.intro⟩, step211801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211802 : Forces 13 101 12 [1,7,0,3,0,9,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211803 : Forces 13 101 12 [1,7,11,3,0,9,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step304351 : Forces 13 101 13 [1,7,0,3,11,9,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304352 : Forces 13 101 13 [1,7,12,3,11,9,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step377567 : Forces 13 101 14 [1,7,0,3,11,9,10,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377568 : Forces 13 101 14 [1,7,13,3,11,9,10,12,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step377569 : Forces 13 101 14 [1,7,0,3,11,9,10,12,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304353 : Forces 13 101 13 [1,7,0,3,11,9,10,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step377567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304354 : Forces 13 101 13 [1,7,0,3,11,9,10,0,5,12,4,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step211804 : Forces 13 101 12 [1,7,0,3,11,9,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304353⟩, True.intro⟩, step304354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304355 : Forces 13 101 13 [1,7,0,3,0,9,10,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304356 : Forces 13 101 13 [1,7,12,3,0,9,10,11,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step304357 : Forces 13 101 13 [1,7,0,3,12,9,10,11,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step304358 : Forces 13 101 13 [1,7,0,3,0,9,10,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211805 : Forces 13 101 12 [1,7,0,3,0,9,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step304355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304356⟩, True.intro⟩, step304357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304359 : Forces 13 101 13 [1,7,0,3,0,9,10,0,5,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step304360 : Forces 13 101 13 [1,7,12,3,0,9,10,0,5,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304361 : Forces 13 101 13 [1,7,0,3,12,9,10,0,5,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304362 : Forces 13 101 13 [1,7,0,3,0,9,10,12,5,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step211806 : Forces 13 101 12 [1,7,0,3,0,9,10,0,5,11,4,2] [] Required := by
  refine splitGap ?_ step304359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304360⟩, True.intro⟩, step304361⟩, True.intro⟩, True.intro⟩, step304362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135239 : Forces 13 101 11 [1,7,0,3,0,9,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211803⟩, True.intro⟩, step211804⟩, True.intro⟩, True.intro⟩, step211805⟩, True.intro⟩, step211806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211807 : Forces 13 101 12 [1,7,0,3,0,9,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step304363 : Forces 13 101 13 [1,7,11,3,0,9,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304364 : Forces 13 101 13 [1,7,11,3,12,9,0,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304365 : Forces 13 101 13 [1,7,11,3,0,9,12,10,5,0,4,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step304366 : Forces 13 101 13 [1,7,11,3,0,9,0,10,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step211808 : Forces 13 101 12 [1,7,11,3,0,9,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304364⟩, True.intro⟩, step304365⟩, True.intro⟩, True.intro⟩, step304366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304367 : Forces 13 101 13 [1,7,0,3,11,9,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step304368 : Forces 13 101 13 [1,7,12,3,11,9,0,10,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step377570 : Forces 13 101 14 [1,7,0,3,11,9,12,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377571 : Forces 13 101 14 [1,7,13,3,11,9,12,10,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step377572 : Forces 13 101 14 [1,7,0,3,11,9,12,10,5,13,4,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step304369 : Forces 13 101 13 [1,7,0,3,11,9,12,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step377570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304370 : Forces 13 101 13 [1,7,0,3,11,9,0,10,5,12,4,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step211809 : Forces 13 101 12 [1,7,0,3,11,9,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304369⟩, True.intro⟩, True.intro⟩, step304370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304371 : Forces 13 101 13 [1,7,0,3,0,9,11,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304372 : Forces 13 101 13 [1,7,12,3,0,9,11,10,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304373 : Forces 13 101 13 [1,7,0,3,12,9,11,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304374 : Forces 13 101 13 [1,7,0,3,0,9,11,10,5,12,4,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step211810 : Forces 13 101 12 [1,7,0,3,0,9,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304372⟩, True.intro⟩, step304373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211811 : Forces 13 101 12 [1,7,0,3,0,9,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135240 : Forces 13 101 11 [1,7,0,3,0,9,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step211807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211808⟩, True.intro⟩, step211809⟩, True.intro⟩, step211810⟩, True.intro⟩, True.intro⟩, step211811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135241 : Forces 13 101 11 [1,7,0,3,0,9,0,0,5,10,4,2] [] Required := by
  refine priced 10001 [(909,p 0x65320e61e39482c418820c2),(455,p 0x4d11ce61a314824418820c2),(454,p 0x9a239cc34629020c6),(909,p 0x39ce)] ?_
  decide +kernel

theorem step75339 : Forces 13 101 10 [1,7,0,3,0,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step135236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135237⟩, True.intro⟩, step135238⟩, True.intro⟩, step135239⟩, step135240⟩, True.intro⟩, step135241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135242 : Forces 13 101 11 [1,7,0,3,0,0,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step135243 : Forces 13 101 11 [1,7,10,3,0,0,9,0,5,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x1931492e4a0e4cf1ca40c51852882942),(2,p 0x64c52499283913462902946),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step211812 : Forces 13 101 12 [1,7,0,3,10,0,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211813 : Forces 13 101 12 [1,7,11,3,10,0,9,0,5,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step304375 : Forces 13 101 13 [1,7,0,3,10,11,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304376 : Forces 13 101 13 [1,7,12,3,10,11,9,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step304377 : Forces 13 101 13 [1,7,0,3,10,11,9,12,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step304378 : Forces 13 101 13 [1,7,0,3,10,11,9,0,5,12,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step211814 : Forces 13 101 12 [1,7,0,3,10,11,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304377⟩, True.intro⟩, step304378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304379 : Forces 13 101 13 [1,7,0,3,10,0,9,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304380 : Forces 13 101 13 [1,7,12,3,10,0,9,11,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304381 : Forces 13 101 13 [1,7,0,3,10,12,9,11,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304382 : Forces 13 101 13 [1,7,0,3,10,0,9,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211815 : Forces 13 101 12 [1,7,0,3,10,0,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step304379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304380⟩, True.intro⟩, True.intro⟩, step304381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304383 : Forces 13 101 13 [1,7,0,3,10,0,9,0,5,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304384 : Forces 13 101 13 [1,7,12,3,10,0,9,0,5,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304385 : Forces 13 101 13 [1,7,0,3,10,12,9,0,5,11,4,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step304386 : Forces 13 101 13 [1,7,0,3,10,0,9,12,5,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step211816 : Forces 13 101 12 [1,7,0,3,10,0,9,0,5,11,4,2] [] Required := by
  refine splitGap ?_ step304383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304384⟩, True.intro⟩, True.intro⟩, step304385⟩, True.intro⟩, step304386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135244 : Forces 13 101 11 [1,7,0,3,10,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211813⟩, True.intro⟩, True.intro⟩, step211814⟩, True.intro⟩, step211815⟩, True.intro⟩, step211816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211817 : Forces 13 101 12 [1,7,0,3,0,10,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211818 : Forces 13 101 12 [1,7,11,3,0,10,9,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step304387 : Forces 13 101 13 [1,7,0,3,11,10,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304388 : Forces 13 101 13 [1,7,12,3,11,10,9,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step304389 : Forces 13 101 13 [1,7,0,3,11,10,9,12,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step304390 : Forces 13 101 13 [1,7,0,3,11,10,9,0,5,12,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step211819 : Forces 13 101 12 [1,7,0,3,11,10,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304389⟩, True.intro⟩, step304390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304391 : Forces 13 101 13 [1,7,0,3,0,10,9,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304392 : Forces 13 101 13 [1,7,12,3,0,10,9,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step304393 : Forces 13 101 13 [1,7,0,3,12,10,9,11,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304394 : Forces 13 101 13 [1,7,0,3,0,10,9,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211820 : Forces 13 101 12 [1,7,0,3,0,10,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step304391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304392⟩, True.intro⟩, step304393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304395 : Forces 13 101 13 [1,7,0,3,0,10,9,0,5,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step304396 : Forces 13 101 13 [1,7,12,3,0,10,9,0,5,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304397 : Forces 13 101 13 [1,7,0,3,12,10,9,0,5,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304398 : Forces 13 101 13 [1,7,0,3,0,10,9,12,5,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step211821 : Forces 13 101 12 [1,7,0,3,0,10,9,0,5,11,4,2] [] Required := by
  refine splitGap ?_ step304395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304396⟩, True.intro⟩, step304397⟩, True.intro⟩, True.intro⟩, step304398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135245 : Forces 13 101 11 [1,7,0,3,0,10,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211818⟩, True.intro⟩, step211819⟩, True.intro⟩, True.intro⟩, step211820⟩, True.intro⟩, step211821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211822 : Forces 13 101 12 [1,7,0,3,0,0,9,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211823 : Forces 13 101 12 [1,7,11,3,0,0,9,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step304399 : Forces 13 101 13 [1,7,0,3,11,0,9,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304400 : Forces 13 101 13 [1,7,12,3,11,0,9,10,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step377573 : Forces 13 101 14 [1,7,0,3,11,12,9,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377574 : Forces 13 101 14 [1,7,13,3,11,12,9,10,5,0,4,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step377575 : Forces 13 101 14 [1,7,0,3,11,12,9,10,5,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step304401 : Forces 13 101 13 [1,7,0,3,11,12,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step377573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304402 : Forces 13 101 13 [1,7,0,3,11,0,9,10,5,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step211824 : Forces 13 101 12 [1,7,0,3,11,0,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304400⟩, True.intro⟩, True.intro⟩, step304401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304403 : Forces 13 101 13 [1,7,0,3,0,11,9,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304404 : Forces 13 101 13 [1,7,12,3,0,11,9,10,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304405 : Forces 13 101 13 [1,7,0,3,12,11,9,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304406 : Forces 13 101 13 [1,7,0,3,0,11,9,10,5,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step211825 : Forces 13 101 12 [1,7,0,3,0,11,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304404⟩, True.intro⟩, step304405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211826 : Forces 13 101 12 [1,7,0,3,0,0,9,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135246 : Forces 13 101 11 [1,7,0,3,0,0,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step211822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211823⟩, True.intro⟩, step211824⟩, step211825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135247 : Forces 13 101 11 [1,7,0,3,0,0,9,0,5,10,4,2] [] Required := by
  refine priced 9998 [(769,p 0x64941c89e39482c418820c2),(769,p 0x54941c79e314824418820c2),(770,p 0x1a294a)] ?_
  decide +kernel

theorem step75340 : Forces 13 101 10 [1,7,0,3,0,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step135242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135243⟩, True.intro⟩, step135244⟩, step135245⟩, True.intro⟩, step135246⟩, True.intro⟩, step135247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135248 : Forces 13 101 11 [1,7,0,3,0,0,0,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step135249 : Forces 13 101 11 [1,7,10,3,0,0,0,9,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924d13462902946),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step211827 : Forces 13 101 12 [1,7,0,3,10,0,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step211828 : Forces 13 101 12 [1,7,11,3,10,0,0,9,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step304407 : Forces 13 101 13 [1,7,0,3,10,11,0,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step304408 : Forces 13 101 13 [1,7,12,3,10,11,0,9,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step304409 : Forces 13 101 13 [1,7,0,3,10,11,12,9,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step304410 : Forces 13 101 13 [1,7,0,3,10,11,0,9,5,12,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step211829 : Forces 13 101 12 [1,7,0,3,10,11,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step304407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304409⟩, True.intro⟩, True.intro⟩, step304410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304411 : Forces 13 101 13 [1,7,0,3,10,0,11,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304412 : Forces 13 101 13 [1,7,12,3,10,0,11,9,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304413 : Forces 13 101 13 [1,7,0,3,10,12,11,9,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304414 : Forces 13 101 13 [1,7,0,3,10,0,11,9,5,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step211830 : Forces 13 101 12 [1,7,0,3,10,0,11,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step304411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304412⟩, True.intro⟩, True.intro⟩, step304413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211831 : Forces 13 101 12 [1,7,0,3,10,0,0,9,5,11,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x113c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step135250 : Forces 13 101 11 [1,7,0,3,10,0,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step211827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211828⟩, True.intro⟩, True.intro⟩, step211829⟩, step211830⟩, True.intro⟩, True.intro⟩, step211831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211832 : Forces 13 101 12 [1,7,0,3,0,10,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211833 : Forces 13 101 12 [1,7,11,3,0,10,0,9,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211834 : Forces 13 101 12 [1,7,0,3,11,10,0,9,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step304415 : Forces 13 101 13 [1,7,0,3,0,10,11,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304416 : Forces 13 101 13 [1,7,12,3,0,10,11,9,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step304417 : Forces 13 101 13 [1,7,0,3,12,10,11,9,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304418 : Forces 13 101 13 [1,7,0,3,0,10,11,9,5,12,4,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step211835 : Forces 13 101 12 [1,7,0,3,0,10,11,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step304415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304416⟩, True.intro⟩, step304417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211836 : Forces 13 101 12 [1,7,0,3,0,10,0,9,5,11,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step135251 : Forces 13 101 11 [1,7,0,3,0,10,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step211832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211833⟩, True.intro⟩, step211834⟩, True.intro⟩, step211835⟩, True.intro⟩, True.intro⟩, step211836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211837 : Forces 13 101 12 [1,7,0,3,0,0,10,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211838 : Forces 13 101 12 [1,7,11,3,0,0,10,9,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211839 : Forces 13 101 12 [1,7,0,3,11,0,10,9,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step304419 : Forces 13 101 13 [1,7,0,3,0,11,10,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304420 : Forces 13 101 13 [1,7,12,3,0,11,10,9,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step377576 : Forces 13 101 14 [1,7,0,3,12,11,10,9,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377577 : Forces 13 101 14 [1,7,13,3,12,11,10,9,5,0,4,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step377578 : Forces 13 101 14 [1,7,0,3,12,11,10,9,5,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step304421 : Forces 13 101 13 [1,7,0,3,12,11,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step377576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304422 : Forces 13 101 13 [1,7,0,3,0,11,10,9,5,12,4,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step211840 : Forces 13 101 12 [1,7,0,3,0,11,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step304419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304420⟩, True.intro⟩, step304421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211841 : Forces 13 101 12 [1,7,0,3,0,0,10,9,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step135252 : Forces 13 101 11 [1,7,0,3,0,0,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step211837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211838⟩, True.intro⟩, step211839⟩, step211840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135253 : Forces 13 101 11 [1,7,0,3,0,0,0,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step75341 : Forces 13 101 10 [1,7,0,3,0,0,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step135248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135249⟩, True.intro⟩, step135250⟩, step135251⟩, step135252⟩, True.intro⟩, True.intro⟩, step135253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75342 : Forces 13 101 10 [1,7,0,3,0,0,0,0,5,9,4,2] [] Required := by
  refine priced 10003 [(714,p 0xca689e39482c418820c2),(715,p 0xba679e39482c418820c2)] ?_
  decide +kernel

theorem step35397 : Forces 13 101 9 [1,7,0,3,0,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step75336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75337⟩, True.intro⟩, step75338⟩, step75339⟩, step75340⟩, step75341⟩, True.intro⟩, step75342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15817 : Forces 13 101 8 [1,7,0,3,0,0,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step35397
  decide +kernel

theorem step15818 : Forces 13 101 8 [1,0,7,3,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(231,p 0x64c524ca699e394818a3162882),(77,p 0x64c524ca699e314818a3162882),(230,p 0x64c524ba699e314818a3162882),(308,p 0x64c524aa699e314814a3122082),(231,p 0x64c5249a699e314814a3122082),(308,p 0x64c5249a689a314814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

theorem step15819 : Forces 13 101 8 [1,0,0,3,7,0,0,0,5,0,4,2] [] Required := by
  refine priced 9998 [(595,p 0x64c524caa99062873106962882),(357,p 0x64c524ca688e62873105962882),(119,p 0x64c524aa678e62873105922082),(834,p 0xf18c60a1082)] ?_
  decide +kernel

end Pure13L101
