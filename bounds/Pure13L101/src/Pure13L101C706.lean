import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step120724 : Forces 13 101 11 [1,7,9,0,0,4,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step192328 : Forces 13 101 12 [1,7,9,10,0,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step192329 : Forces 13 101 12 [1,7,9,10,11,4,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step280511 : Forces 13 101 13 [1,7,9,10,0,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280512 : Forces 13 101 13 [1,7,9,10,12,4,11,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step280513 : Forces 13 101 13 [1,7,9,10,0,4,11,12,6,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step280514 : Forces 13 101 13 [1,7,9,10,0,4,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192330 : Forces 13 101 12 [1,7,9,10,0,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280512⟩, True.intro⟩, True.intro⟩, step280513⟩, True.intro⟩, step280514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192331 : Forces 13 101 12 [1,7,9,10,0,4,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192332 : Forces 13 101 12 [1,7,9,10,0,4,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120725 : Forces 13 101 11 [1,7,9,10,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192329⟩, True.intro⟩, step192330⟩, step192331⟩, True.intro⟩, step192332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192333 : Forces 13 101 12 [1,7,9,0,10,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step280515 : Forces 13 101 13 [1,7,9,11,10,4,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step280516 : Forces 13 101 13 [1,7,9,11,10,4,12,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step280517 : Forces 13 101 13 [1,7,9,11,10,4,0,12,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280518 : Forces 13 101 13 [1,7,9,11,10,4,0,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192334 : Forces 13 101 12 [1,7,9,11,10,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280516⟩, step280517⟩, True.intro⟩, step280518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280519 : Forces 13 101 13 [1,7,9,0,10,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364081 : Forces 13 101 14 [1,7,9,12,10,4,11,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364082 : Forces 13 101 14 [1,7,9,12,10,4,11,13,6,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step364083 : Forces 13 101 14 [1,7,9,12,10,4,11,0,6,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280520 : Forces 13 101 13 [1,7,9,12,10,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364082⟩, True.intro⟩, step364083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364084 : Forces 13 101 14 [1,7,9,0,10,4,11,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step364085 : Forces 13 101 14 [1,7,9,13,10,4,11,12,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step364086 : Forces 13 101 14 [1,7,9,0,10,4,11,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280521 : Forces 13 101 13 [1,7,9,0,10,4,11,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step364084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280522 : Forces 13 101 13 [1,7,9,0,10,4,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192335 : Forces 13 101 12 [1,7,9,0,10,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280521⟩, True.intro⟩, step280522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192336 : Forces 13 101 12 [1,7,9,0,10,4,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192337 : Forces 13 101 12 [1,7,9,0,10,4,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120726 : Forces 13 101 11 [1,7,9,0,10,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192334⟩, True.intro⟩, True.intro⟩, step192335⟩, step192336⟩, True.intro⟩, step192337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192338 : Forces 13 101 12 [1,7,9,0,0,4,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step280523 : Forces 13 101 13 [1,7,9,11,0,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280524 : Forces 13 101 13 [1,7,9,11,12,4,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step280525 : Forces 13 101 13 [1,7,9,11,0,4,10,12,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step280526 : Forces 13 101 13 [1,7,9,11,0,4,10,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192339 : Forces 13 101 12 [1,7,9,11,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280524⟩, True.intro⟩, True.intro⟩, step280525⟩, True.intro⟩, step280526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280527 : Forces 13 101 13 [1,7,9,0,11,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364087 : Forces 13 101 14 [1,7,9,12,11,4,10,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364088 : Forces 13 101 14 [1,7,9,12,11,4,10,13,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step364089 : Forces 13 101 14 [1,7,9,12,11,4,10,0,6,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step280528 : Forces 13 101 13 [1,7,9,12,11,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364088⟩, True.intro⟩, step364089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364090 : Forces 13 101 14 [1,7,9,0,11,4,10,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step364091 : Forces 13 101 14 [1,7,9,13,11,4,10,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step364092 : Forces 13 101 14 [1,7,9,0,11,4,10,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280529 : Forces 13 101 13 [1,7,9,0,11,4,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step364090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280530 : Forces 13 101 13 [1,7,9,0,11,4,10,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192340 : Forces 13 101 12 [1,7,9,0,11,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280529⟩, True.intro⟩, step280530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192341 : Forces 13 101 12 [1,7,9,0,0,4,10,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192342 : Forces 13 101 12 [1,7,9,0,0,4,10,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120727 : Forces 13 101 11 [1,7,9,0,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192339⟩, step192340⟩, True.intro⟩, True.intro⟩, step192341⟩, True.intro⟩, step192342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120728 : Forces 13 101 11 [1,7,9,0,0,4,0,10,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step120729 : Forces 13 101 11 [1,7,9,0,0,4,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step65754 : Forces 13 101 10 [1,7,9,0,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120725⟩, step120726⟩, True.intro⟩, step120727⟩, step120728⟩, True.intro⟩, step120729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120730 : Forces 13 101 11 [1,7,0,9,0,4,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step192343 : Forces 13 101 12 [1,7,10,9,0,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step192344 : Forces 13 101 12 [1,7,10,9,11,4,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step280531 : Forces 13 101 13 [1,7,10,9,0,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280532 : Forces 13 101 13 [1,7,10,9,12,4,11,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step280533 : Forces 13 101 13 [1,7,10,9,0,4,11,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280534 : Forces 13 101 13 [1,7,10,9,0,4,11,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192345 : Forces 13 101 12 [1,7,10,9,0,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280532⟩, True.intro⟩, True.intro⟩, step280533⟩, True.intro⟩, step280534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192346 : Forces 13 101 12 [1,7,10,9,0,4,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step192347 : Forces 13 101 12 [1,7,10,9,0,4,0,0,6,11,2,3] [] Required := by
  refine collision 2 4 8 11 19 ?_
  decide +kernel

theorem step120731 : Forces 13 101 11 [1,7,10,9,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192344⟩, True.intro⟩, step192345⟩, step192346⟩, True.intro⟩, step192347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192348 : Forces 13 101 12 [1,7,0,9,10,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step192349 : Forces 13 101 12 [1,7,11,9,10,4,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step280535 : Forces 13 101 13 [1,7,0,9,10,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280536 : Forces 13 101 13 [1,7,12,9,10,4,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step280537 : Forces 13 101 13 [1,7,0,9,10,4,11,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step280538 : Forces 13 101 13 [1,7,0,9,10,4,11,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192350 : Forces 13 101 12 [1,7,0,9,10,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280537⟩, True.intro⟩, step280538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280539 : Forces 13 101 13 [1,7,0,9,10,4,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280540 : Forces 13 101 13 [1,7,12,9,10,4,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step280541 : Forces 13 101 13 [1,7,0,9,10,4,12,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step280542 : Forces 13 101 13 [1,7,0,9,10,4,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192351 : Forces 13 101 12 [1,7,0,9,10,4,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280541⟩, True.intro⟩, True.intro⟩, step280542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192352 : Forces 13 101 12 [1,7,0,9,10,4,0,0,6,11,2,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step120732 : Forces 13 101 11 [1,7,0,9,10,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192350⟩, step192351⟩, True.intro⟩, step192352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192353 : Forces 13 101 12 [1,7,0,9,0,4,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step280543 : Forces 13 101 13 [1,7,11,9,0,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364093 : Forces 13 101 14 [1,7,11,9,12,4,10,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364094 : Forces 13 101 14 [1,7,11,9,12,4,10,13,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364095 : Forces 13 101 14 [1,7,11,9,12,4,10,0,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280544 : Forces 13 101 13 [1,7,11,9,12,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364094⟩, True.intro⟩, step364095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280545 : Forces 13 101 13 [1,7,11,9,0,4,10,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280546 : Forces 13 101 13 [1,7,11,9,0,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192354 : Forces 13 101 12 [1,7,11,9,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280544⟩, True.intro⟩, True.intro⟩, step280545⟩, True.intro⟩, step280546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280547 : Forces 13 101 13 [1,7,0,9,11,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280548 : Forces 13 101 13 [1,7,12,9,11,4,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step364096 : Forces 13 101 14 [1,7,0,9,11,4,10,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364097 : Forces 13 101 14 [1,7,13,9,11,4,10,12,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step364098 : Forces 13 101 14 [1,7,0,9,11,4,10,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280549 : Forces 13 101 13 [1,7,0,9,11,4,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step364096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280550 : Forces 13 101 13 [1,7,0,9,11,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192355 : Forces 13 101 12 [1,7,0,9,11,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280549⟩, True.intro⟩, step280550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280551 : Forces 13 101 13 [1,7,0,9,0,4,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280552 : Forces 13 101 13 [1,7,12,9,0,4,10,11,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step280553 : Forces 13 101 13 [1,7,0,9,12,4,10,11,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step280554 : Forces 13 101 13 [1,7,0,9,0,4,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192356 : Forces 13 101 12 [1,7,0,9,0,4,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280552⟩, True.intro⟩, step280553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192357 : Forces 13 101 12 [1,7,0,9,0,4,10,0,6,11,2,3] [] Required := by
  refine priced 9999 [(278,p 0x324a0e25061e394824418820c2),(833,p 0x2a4a0e21061e314824418820c2),(833,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step120733 : Forces 13 101 11 [1,7,0,9,0,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192354⟩, True.intro⟩, step192355⟩, True.intro⟩, True.intro⟩, step192356⟩, True.intro⟩, step192357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192358 : Forces 13 101 12 [1,7,0,9,0,4,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280555 : Forces 13 101 13 [1,7,11,9,0,4,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280556 : Forces 13 101 13 [1,7,11,9,12,4,0,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280557 : Forces 13 101 13 [1,7,11,9,0,4,12,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280558 : Forces 13 101 13 [1,7,11,9,0,4,0,10,6,12,2,3] [] Required := by
  refine collision 2 4 8 11 20 ?_
  decide +kernel

theorem step192359 : Forces 13 101 12 [1,7,11,9,0,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280556⟩, True.intro⟩, step280557⟩, True.intro⟩, True.intro⟩, step280558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280559 : Forces 13 101 13 [1,7,0,9,11,4,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280560 : Forces 13 101 13 [1,7,12,9,11,4,0,10,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step280561 : Forces 13 101 13 [1,7,0,9,11,4,12,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280562 : Forces 13 101 13 [1,7,0,9,11,4,0,10,6,12,2,3] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step192360 : Forces 13 101 12 [1,7,0,9,11,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280561⟩, True.intro⟩, True.intro⟩, step280562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280563 : Forces 13 101 13 [1,7,0,9,0,4,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280564 : Forces 13 101 13 [1,7,12,9,0,4,11,10,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step280565 : Forces 13 101 13 [1,7,0,9,12,4,11,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280566 : Forces 13 101 13 [1,7,0,9,0,4,11,10,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step192361 : Forces 13 101 12 [1,7,0,9,0,4,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280564⟩, True.intro⟩, step280565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192362 : Forces 13 101 12 [1,7,0,9,0,4,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120734 : Forces 13 101 11 [1,7,0,9,0,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step192358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192359⟩, True.intro⟩, step192360⟩, True.intro⟩, step192361⟩, True.intro⟩, True.intro⟩, step192362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120735 : Forces 13 101 11 [1,7,0,9,0,4,0,0,6,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step65755 : Forces 13 101 10 [1,7,0,9,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120731⟩, True.intro⟩, step120732⟩, True.intro⟩, step120733⟩, step120734⟩, True.intro⟩, step120735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120736 : Forces 13 101 11 [1,7,0,0,9,4,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step192363 : Forces 13 101 12 [1,7,10,0,9,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step192364 : Forces 13 101 12 [1,7,10,11,9,4,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step280567 : Forces 13 101 13 [1,7,10,0,9,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411665 : Forces 13 101 15 [1,7,10,12,9,4,11,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411666 : Forces 13 101 15 [1,7,10,12,9,4,11,14,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step411667 : Forces 13 101 15 [1,7,10,12,9,4,11,0,6,14,2,3] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step364099 : Forces 13 101 14 [1,7,10,12,9,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411666⟩, True.intro⟩, step411667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280568 : Forces 13 101 13 [1,7,10,12,9,4,11,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364099
  decide +kernel

theorem step280569 : Forces 13 101 13 [1,7,10,0,9,4,11,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280570 : Forces 13 101 13 [1,7,10,0,9,4,11,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192365 : Forces 13 101 12 [1,7,10,0,9,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280569⟩, True.intro⟩, step280570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192366 : Forces 13 101 12 [1,7,10,0,9,4,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step192367 : Forces 13 101 12 [1,7,10,0,9,4,0,0,6,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120737 : Forces 13 101 11 [1,7,10,0,9,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192364⟩, True.intro⟩, True.intro⟩, step192365⟩, step192366⟩, True.intro⟩, step192367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192368 : Forces 13 101 12 [1,7,0,10,9,4,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step192369 : Forces 13 101 12 [1,7,11,10,9,4,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step280571 : Forces 13 101 13 [1,7,0,10,9,4,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280572 : Forces 13 101 13 [1,7,12,10,9,4,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step280573 : Forces 13 101 13 [1,7,0,10,9,4,11,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step280574 : Forces 13 101 13 [1,7,0,10,9,4,11,0,6,12,2,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step192370 : Forces 13 101 12 [1,7,0,10,9,4,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280573⟩, True.intro⟩, step280574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280575 : Forces 13 101 13 [1,7,0,10,9,4,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280576 : Forces 13 101 13 [1,7,12,10,9,4,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step280577 : Forces 13 101 13 [1,7,0,10,9,4,12,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step280578 : Forces 13 101 13 [1,7,0,10,9,4,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192371 : Forces 13 101 12 [1,7,0,10,9,4,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280577⟩, True.intro⟩, True.intro⟩, step280578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192372 : Forces 13 101 12 [1,7,0,10,9,4,0,0,6,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120738 : Forces 13 101 11 [1,7,0,10,9,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192370⟩, step192371⟩, True.intro⟩, step192372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192373 : Forces 13 101 12 [1,7,0,0,9,4,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280579 : Forces 13 101 13 [1,7,11,0,9,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step280580 : Forces 13 101 13 [1,7,11,12,9,4,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step280581 : Forces 13 101 13 [1,7,11,0,9,4,10,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280582 : Forces 13 101 13 [1,7,11,0,9,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192374 : Forces 13 101 12 [1,7,11,0,9,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280581⟩, True.intro⟩, step280582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280583 : Forces 13 101 13 [1,7,0,11,9,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280584 : Forces 13 101 13 [1,7,12,11,9,4,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step435611 : Forces 13 101 16 [1,7,0,11,9,4,10,12,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435612 : Forces 13 101 16 [1,7,15,11,9,4,10,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step435613 : Forces 13 101 16 [1,7,0,11,9,4,10,12,6,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step411668 : Forces 13 101 15 [1,7,0,11,9,4,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step435611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364100 : Forces 13 101 14 [1,7,0,11,9,4,10,12,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411668
  decide +kernel

theorem step280585 : Forces 13 101 13 [1,7,0,11,9,4,10,12,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364100
  decide +kernel

theorem step280586 : Forces 13 101 13 [1,7,0,11,9,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192375 : Forces 13 101 12 [1,7,0,11,9,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280585⟩, True.intro⟩, step280586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280587 : Forces 13 101 13 [1,7,0,0,9,4,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step435614 : Forces 13 101 16 [1,7,12,0,9,4,10,11,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435615 : Forces 13 101 16 [1,7,12,15,9,4,10,11,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step435616 : Forces 13 101 16 [1,7,12,0,9,4,10,11,6,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step411669 : Forces 13 101 15 [1,7,12,0,9,4,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step435614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364101 : Forces 13 101 14 [1,7,12,0,9,4,10,11,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411669
  decide +kernel

theorem step280588 : Forces 13 101 13 [1,7,12,0,9,4,10,11,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364101
  decide +kernel

theorem step280589 : Forces 13 101 13 [1,7,0,12,9,4,10,11,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step280590 : Forces 13 101 13 [1,7,0,0,9,4,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192376 : Forces 13 101 12 [1,7,0,0,9,4,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280588⟩, step280589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192377 : Forces 13 101 12 [1,7,0,0,9,4,10,0,6,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120739 : Forces 13 101 11 [1,7,0,0,9,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192374⟩, step192375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192376⟩, True.intro⟩, step192377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192378 : Forces 13 101 12 [1,7,0,0,9,4,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280591 : Forces 13 101 13 [1,7,11,0,9,4,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411670 : Forces 13 101 15 [1,7,11,12,9,4,0,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411671 : Forces 13 101 15 [1,7,11,12,9,4,14,10,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step411672 : Forces 13 101 15 [1,7,11,12,9,4,0,10,6,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364102 : Forces 13 101 14 [1,7,11,12,9,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step411670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411671⟩, True.intro⟩, True.intro⟩, step411672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280592 : Forces 13 101 13 [1,7,11,12,9,4,0,10,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364102
  decide +kernel

theorem step280593 : Forces 13 101 13 [1,7,11,0,9,4,12,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280594 : Forces 13 101 13 [1,7,11,0,9,4,0,10,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step192379 : Forces 13 101 12 [1,7,11,0,9,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280592⟩, True.intro⟩, True.intro⟩, step280593⟩, True.intro⟩, True.intro⟩, step280594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280595 : Forces 13 101 13 [1,7,0,11,9,4,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280596 : Forces 13 101 13 [1,7,12,11,9,4,0,10,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step280597 : Forces 13 101 13 [1,7,0,11,9,4,12,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280598 : Forces 13 101 13 [1,7,0,11,9,4,0,10,6,12,2,3] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step192380 : Forces 13 101 12 [1,7,0,11,9,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280597⟩, True.intro⟩, True.intro⟩, step280598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280599 : Forces 13 101 13 [1,7,0,0,9,4,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411673 : Forces 13 101 15 [1,7,12,0,9,4,11,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411674 : Forces 13 101 15 [1,7,12,14,9,4,11,10,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step411675 : Forces 13 101 15 [1,7,12,0,9,4,11,10,6,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364103 : Forces 13 101 14 [1,7,12,0,9,4,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step411673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280600 : Forces 13 101 13 [1,7,12,0,9,4,11,10,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step364103
  decide +kernel

theorem step280601 : Forces 13 101 13 [1,7,0,12,9,4,11,10,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step280602 : Forces 13 101 13 [1,7,0,0,9,4,11,10,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step192381 : Forces 13 101 12 [1,7,0,0,9,4,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280600⟩, step280601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192382 : Forces 13 101 12 [1,7,0,0,9,4,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120740 : Forces 13 101 11 [1,7,0,0,9,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step192378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192379⟩, step192380⟩, True.intro⟩, True.intro⟩, step192381⟩, True.intro⟩, True.intro⟩, step192382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120741 : Forces 13 101 11 [1,7,0,0,9,4,0,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step65756 : Forces 13 101 10 [1,7,0,0,9,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120737⟩, step120738⟩, True.intro⟩, True.intro⟩, step120739⟩, step120740⟩, True.intro⟩, step120741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120742 : Forces 13 101 11 [1,7,0,0,0,4,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step192383 : Forces 13 101 12 [1,7,10,0,0,4,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step280603 : Forces 13 101 13 [1,7,10,11,0,4,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411676 : Forces 13 101 15 [1,7,10,11,12,4,9,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411677 : Forces 13 101 15 [1,7,10,11,12,4,9,14,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step411678 : Forces 13 101 15 [1,7,10,11,12,4,9,0,6,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step364104 : Forces 13 101 14 [1,7,10,11,12,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411677⟩, True.intro⟩, step411678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280604 : Forces 13 101 13 [1,7,10,11,12,4,9,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364104
  decide +kernel

theorem step280605 : Forces 13 101 13 [1,7,10,11,0,4,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280606 : Forces 13 101 13 [1,7,10,11,0,4,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192384 : Forces 13 101 12 [1,7,10,11,0,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280604⟩, True.intro⟩, True.intro⟩, step280605⟩, True.intro⟩, step280606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280607 : Forces 13 101 13 [1,7,10,0,11,4,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411679 : Forces 13 101 15 [1,7,10,12,11,4,9,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411680 : Forces 13 101 15 [1,7,10,12,11,4,9,14,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step411681 : Forces 13 101 15 [1,7,10,12,11,4,9,0,6,14,2,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step364105 : Forces 13 101 14 [1,7,10,12,11,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411680⟩, True.intro⟩, step411681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280608 : Forces 13 101 13 [1,7,10,12,11,4,9,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364105
  decide +kernel

theorem step280609 : Forces 13 101 13 [1,7,10,0,11,4,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280610 : Forces 13 101 13 [1,7,10,0,11,4,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192385 : Forces 13 101 12 [1,7,10,0,11,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280609⟩, True.intro⟩, step280610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192386 : Forces 13 101 12 [1,7,10,0,0,4,9,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step192387 : Forces 13 101 12 [1,7,10,0,0,4,9,0,6,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120743 : Forces 13 101 11 [1,7,10,0,0,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192384⟩, step192385⟩, True.intro⟩, True.intro⟩, step192386⟩, True.intro⟩, step192387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192388 : Forces 13 101 12 [1,7,0,10,0,4,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step280611 : Forces 13 101 13 [1,7,11,10,0,4,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411682 : Forces 13 101 15 [1,7,11,10,12,4,9,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411683 : Forces 13 101 15 [1,7,11,10,12,4,9,14,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step411684 : Forces 13 101 15 [1,7,11,10,12,4,9,0,6,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364106 : Forces 13 101 14 [1,7,11,10,12,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411683⟩, True.intro⟩, step411684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280612 : Forces 13 101 13 [1,7,11,10,12,4,9,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364106
  decide +kernel

theorem step280613 : Forces 13 101 13 [1,7,11,10,0,4,9,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280614 : Forces 13 101 13 [1,7,11,10,0,4,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step192389 : Forces 13 101 12 [1,7,11,10,0,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280612⟩, True.intro⟩, True.intro⟩, step280613⟩, True.intro⟩, step280614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280615 : Forces 13 101 13 [1,7,0,10,11,4,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411685 : Forces 13 101 15 [1,7,12,10,11,4,9,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411686 : Forces 13 101 15 [1,7,12,10,11,4,9,14,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step411687 : Forces 13 101 15 [1,7,12,10,11,4,9,0,6,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364107 : Forces 13 101 14 [1,7,12,10,11,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411686⟩, True.intro⟩, step411687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280616 : Forces 13 101 13 [1,7,12,10,11,4,9,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364107
  decide +kernel

theorem step280617 : Forces 13 101 13 [1,7,0,10,11,4,9,12,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step280618 : Forces 13 101 13 [1,7,0,10,11,4,9,0,6,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x26420e24318818c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step192390 : Forces 13 101 12 [1,7,0,10,11,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280617⟩, True.intro⟩, step280618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280619 : Forces 13 101 13 [1,7,0,10,0,4,9,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280620 : Forces 13 101 13 [1,7,12,10,0,4,9,11,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step280621 : Forces 13 101 13 [1,7,0,10,12,4,9,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step280622 : Forces 13 101 13 [1,7,0,10,0,4,9,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192391 : Forces 13 101 12 [1,7,0,10,0,4,9,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280620⟩, True.intro⟩, step280621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192392 : Forces 13 101 12 [1,7,0,10,0,4,9,0,6,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120744 : Forces 13 101 11 [1,7,0,10,0,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192389⟩, True.intro⟩, step192390⟩, True.intro⟩, True.intro⟩, step192391⟩, True.intro⟩, step192392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192393 : Forces 13 101 12 [1,7,0,0,10,4,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280623 : Forces 13 101 13 [1,7,11,0,10,4,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step280624 : Forces 13 101 13 [1,7,11,12,10,4,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step280625 : Forces 13 101 13 [1,7,11,0,10,4,9,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280626 : Forces 13 101 13 [1,7,11,0,10,4,9,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192394 : Forces 13 101 12 [1,7,11,0,10,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280625⟩, True.intro⟩, step280626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280627 : Forces 13 101 13 [1,7,0,11,10,4,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280628 : Forces 13 101 13 [1,7,12,11,10,4,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step280629 : Forces 13 101 13 [1,7,0,11,10,4,9,12,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step280630 : Forces 13 101 13 [1,7,0,11,10,4,9,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192395 : Forces 13 101 12 [1,7,0,11,10,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280629⟩, True.intro⟩, step280630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280631 : Forces 13 101 13 [1,7,0,0,10,4,9,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step280632 : Forces 13 101 13 [1,7,12,0,10,4,9,11,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step280633 : Forces 13 101 13 [1,7,0,12,10,4,9,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step280634 : Forces 13 101 13 [1,7,0,0,10,4,9,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192396 : Forces 13 101 12 [1,7,0,0,10,4,9,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step280631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280632⟩, step280633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192397 : Forces 13 101 12 [1,7,0,0,10,4,9,0,6,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120745 : Forces 13 101 11 [1,7,0,0,10,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step192393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192394⟩, step192395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192396⟩, True.intro⟩, step192397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192398 : Forces 13 101 12 [1,7,0,0,0,4,9,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step192399 : Forces 13 101 12 [1,7,11,0,0,4,9,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step280635 : Forces 13 101 13 [1,7,0,11,0,4,9,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280636 : Forces 13 101 13 [1,7,12,11,0,4,9,10,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step280637 : Forces 13 101 13 [1,7,0,11,12,4,9,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280638 : Forces 13 101 13 [1,7,0,11,0,4,9,10,6,12,2,3] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step192400 : Forces 13 101 12 [1,7,0,11,0,4,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280636⟩, True.intro⟩, step280637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280639 : Forces 13 101 13 [1,7,0,0,11,4,9,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step280640 : Forces 13 101 13 [1,7,12,0,11,4,9,10,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step280641 : Forces 13 101 13 [1,7,0,12,11,4,9,10,6,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step280642 : Forces 13 101 13 [1,7,0,0,11,4,9,10,6,12,2,3] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step192401 : Forces 13 101 12 [1,7,0,0,11,4,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280640⟩, step280641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192402 : Forces 13 101 12 [1,7,0,0,0,4,9,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120746 : Forces 13 101 11 [1,7,0,0,0,4,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step192398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192399⟩, step192400⟩, step192401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120747 : Forces 13 101 11 [1,7,0,0,0,4,9,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step65757 : Forces 13 101 10 [1,7,0,0,0,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120743⟩, step120744⟩, step120745⟩, True.intro⟩, True.intro⟩, step120746⟩, True.intro⟩, step120747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120748 : Forces 13 101 11 [1,7,0,0,0,4,0,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step192403 : Forces 13 101 12 [1,7,10,0,0,4,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280643 : Forces 13 101 13 [1,7,10,11,0,4,0,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step364108 : Forces 13 101 14 [1,7,10,11,12,4,0,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364109 : Forces 13 101 14 [1,7,10,11,12,4,13,9,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step364110 : Forces 13 101 14 [1,7,10,11,12,4,0,9,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step280644 : Forces 13 101 13 [1,7,10,11,12,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step364108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364109⟩, True.intro⟩, True.intro⟩, step364110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280645 : Forces 13 101 13 [1,7,10,11,0,4,12,9,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step280646 : Forces 13 101 13 [1,7,10,11,0,4,0,9,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192404 : Forces 13 101 12 [1,7,10,11,0,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step280643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280644⟩, True.intro⟩, step280645⟩, True.intro⟩, True.intro⟩, step280646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192405 : Forces 13 101 12 [1,7,10,0,11,4,0,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step192406 : Forces 13 101 12 [1,7,10,0,0,4,11,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step192407 : Forces 13 101 12 [1,7,10,0,0,4,0,9,6,11,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120749 : Forces 13 101 11 [1,7,10,0,0,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step192403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192404⟩, step192405⟩, True.intro⟩, step192406⟩, True.intro⟩, True.intro⟩, step192407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192408 : Forces 13 101 12 [1,7,0,10,0,4,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280647 : Forces 13 101 13 [1,7,11,10,0,4,0,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step364111 : Forces 13 101 14 [1,7,11,10,12,4,0,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364112 : Forces 13 101 14 [1,7,11,10,12,4,13,9,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step364113 : Forces 13 101 14 [1,7,11,10,12,4,0,9,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280648 : Forces 13 101 13 [1,7,11,10,12,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step364111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364112⟩, True.intro⟩, True.intro⟩, step364113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280649 : Forces 13 101 13 [1,7,11,10,0,4,12,9,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step280650 : Forces 13 101 13 [1,7,11,10,0,4,0,9,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step192409 : Forces 13 101 12 [1,7,11,10,0,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step280647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280648⟩, True.intro⟩, step280649⟩, True.intro⟩, True.intro⟩, step280650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192410 : Forces 13 101 12 [1,7,0,10,11,4,0,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step192411 : Forces 13 101 12 [1,7,0,10,0,4,11,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step192412 : Forces 13 101 12 [1,7,0,10,0,4,0,9,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step120750 : Forces 13 101 11 [1,7,0,10,0,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step192408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192409⟩, True.intro⟩, step192410⟩, True.intro⟩, step192411⟩, True.intro⟩, True.intro⟩, step192412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192413 : Forces 13 101 12 [1,7,0,0,10,4,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280651 : Forces 13 101 13 [1,7,11,0,10,4,0,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step364114 : Forces 13 101 14 [1,7,11,12,10,4,0,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364115 : Forces 13 101 14 [1,7,11,12,10,4,13,9,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step364116 : Forces 13 101 14 [1,7,11,12,10,4,0,9,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280652 : Forces 13 101 13 [1,7,11,12,10,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step364114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364115⟩, True.intro⟩, True.intro⟩, step364116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364117 : Forces 13 101 14 [1,7,11,0,10,4,12,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step364118 : Forces 13 101 14 [1,7,11,13,10,4,12,9,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step364119 : Forces 13 101 14 [1,7,11,0,10,4,12,9,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280653 : Forces 13 101 13 [1,7,11,0,10,4,12,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step364117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280654 : Forces 13 101 13 [1,7,11,0,10,4,0,9,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192414 : Forces 13 101 12 [1,7,11,0,10,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step280651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280652⟩, True.intro⟩, True.intro⟩, step280653⟩, True.intro⟩, True.intro⟩, step280654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280655 : Forces 13 101 13 [1,7,0,11,10,4,0,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step364120 : Forces 13 101 14 [1,7,12,11,10,4,0,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364121 : Forces 13 101 14 [1,7,12,11,10,4,13,9,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c5246290)] ?_
  decide +kernel

theorem step364122 : Forces 13 101 14 [1,7,12,11,10,4,0,9,6,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step280656 : Forces 13 101 13 [1,7,12,11,10,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step364120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364121⟩, True.intro⟩, True.intro⟩, step364122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280657 : Forces 13 101 13 [1,7,0,11,10,4,12,9,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step280658 : Forces 13 101 13 [1,7,0,11,10,4,0,9,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192415 : Forces 13 101 12 [1,7,0,11,10,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step280655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280657⟩, True.intro⟩, True.intro⟩, step280658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192416 : Forces 13 101 12 [1,7,0,0,10,4,11,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step192417 : Forces 13 101 12 [1,7,0,0,10,4,0,9,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step120751 : Forces 13 101 11 [1,7,0,0,10,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step192413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192414⟩, step192415⟩, True.intro⟩, True.intro⟩, step192416⟩, True.intro⟩, True.intro⟩, step192417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192418 : Forces 13 101 12 [1,7,0,0,0,4,10,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step192419 : Forces 13 101 12 [1,7,11,0,0,4,10,9,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step280659 : Forces 13 101 13 [1,7,0,11,0,4,10,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280660 : Forces 13 101 13 [1,7,12,11,0,4,10,9,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step280661 : Forces 13 101 13 [1,7,0,11,12,4,10,9,6,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step280662 : Forces 13 101 13 [1,7,0,11,0,4,10,9,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192420 : Forces 13 101 12 [1,7,0,11,0,4,10,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step280659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280660⟩, True.intro⟩, step280661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192421 : Forces 13 101 12 [1,7,0,0,11,4,10,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step192422 : Forces 13 101 12 [1,7,0,0,0,4,10,9,6,11,2,3] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step120752 : Forces 13 101 11 [1,7,0,0,0,4,10,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step192418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192419⟩, step192420⟩, step192421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120753 : Forces 13 101 11 [1,7,0,0,0,4,0,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65758 : Forces 13 101 10 [1,7,0,0,0,4,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step120748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120749⟩, step120750⟩, step120751⟩, True.intro⟩, step120752⟩, True.intro⟩, True.intro⟩, step120753⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
