import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step145282 : Forces 13 101 11 [1,7,9,0,0,5,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step224034 : Forces 13 101 12 [1,7,9,10,0,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step224035 : Forces 13 101 12 [1,7,9,10,11,5,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step224036 : Forces 13 101 12 [1,7,9,10,0,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step317422 : Forces 13 101 13 [1,7,9,10,0,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317423 : Forces 13 101 13 [1,7,9,10,12,5,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317424 : Forces 13 101 13 [1,7,9,10,0,5,12,11,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step317425 : Forces 13 101 13 [1,7,9,10,0,5,0,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224037 : Forces 13 101 12 [1,7,9,10,0,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317423⟩, True.intro⟩, step317424⟩, True.intro⟩, True.intro⟩, step317425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224038 : Forces 13 101 12 [1,7,9,10,0,5,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145283 : Forces 13 101 11 [1,7,9,10,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224035⟩, True.intro⟩, step224036⟩, step224037⟩, True.intro⟩, step224038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224039 : Forces 13 101 12 [1,7,9,0,10,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step317426 : Forces 13 101 13 [1,7,9,11,10,5,0,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step317427 : Forces 13 101 13 [1,7,9,11,10,5,12,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317428 : Forces 13 101 13 [1,7,9,11,10,5,0,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317429 : Forces 13 101 13 [1,7,9,11,10,5,0,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224040 : Forces 13 101 12 [1,7,9,11,10,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317427⟩, step317428⟩, True.intro⟩, step317429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224041 : Forces 13 101 12 [1,7,9,0,10,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step317430 : Forces 13 101 13 [1,7,9,0,10,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386616 : Forces 13 101 14 [1,7,9,12,10,5,0,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step386617 : Forces 13 101 14 [1,7,9,12,10,5,13,11,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step386618 : Forces 13 101 14 [1,7,9,12,10,5,0,11,3,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step317431 : Forces 13 101 13 [1,7,9,12,10,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386617⟩, True.intro⟩, True.intro⟩, step386618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317432 : Forces 13 101 13 [1,7,9,0,10,5,12,11,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317433 : Forces 13 101 13 [1,7,9,0,10,5,0,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224042 : Forces 13 101 12 [1,7,9,0,10,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317431⟩, True.intro⟩, True.intro⟩, step317432⟩, True.intro⟩, True.intro⟩, step317433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224043 : Forces 13 101 12 [1,7,9,0,10,5,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145284 : Forces 13 101 11 [1,7,9,0,10,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224040⟩, True.intro⟩, True.intro⟩, step224041⟩, step224042⟩, True.intro⟩, step224043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224044 : Forces 13 101 12 [1,7,9,0,0,5,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step317434 : Forces 13 101 13 [1,7,9,11,0,5,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317435 : Forces 13 101 13 [1,7,9,11,12,5,10,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step317436 : Forces 13 101 13 [1,7,9,11,0,5,10,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317437 : Forces 13 101 13 [1,7,9,11,0,5,10,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224045 : Forces 13 101 12 [1,7,9,11,0,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317435⟩, True.intro⟩, True.intro⟩, step317436⟩, True.intro⟩, step317437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224046 : Forces 13 101 12 [1,7,9,0,11,5,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step317438 : Forces 13 101 13 [1,7,9,0,0,5,10,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step317439 : Forces 13 101 13 [1,7,9,12,0,5,10,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317440 : Forces 13 101 13 [1,7,9,0,12,5,10,11,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317441 : Forces 13 101 13 [1,7,9,0,0,5,10,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224047 : Forces 13 101 12 [1,7,9,0,0,5,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317439⟩, step317440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224048 : Forces 13 101 12 [1,7,9,0,0,5,10,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145285 : Forces 13 101 11 [1,7,9,0,0,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224045⟩, step224046⟩, True.intro⟩, True.intro⟩, step224047⟩, True.intro⟩, step224048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224049 : Forces 13 101 12 [1,7,9,0,0,5,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step317442 : Forces 13 101 13 [1,7,9,11,0,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317443 : Forces 13 101 13 [1,7,9,11,12,5,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317444 : Forces 13 101 13 [1,7,9,11,0,5,12,10,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step317445 : Forces 13 101 13 [1,7,9,11,0,5,0,10,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224050 : Forces 13 101 12 [1,7,9,11,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317443⟩, True.intro⟩, step317444⟩, True.intro⟩, True.intro⟩, step317445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224051 : Forces 13 101 12 [1,7,9,0,11,5,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step224052 : Forces 13 101 12 [1,7,9,0,0,5,11,10,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step224053 : Forces 13 101 12 [1,7,9,0,0,5,0,10,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145286 : Forces 13 101 11 [1,7,9,0,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224050⟩, step224051⟩, True.intro⟩, step224052⟩, True.intro⟩, True.intro⟩, step224053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145287 : Forces 13 101 11 [1,7,9,0,0,5,0,0,3,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step84281 : Forces 13 101 10 [1,7,9,0,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145283⟩, step145284⟩, True.intro⟩, step145285⟩, step145286⟩, True.intro⟩, step145287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145288 : Forces 13 101 11 [1,7,0,9,0,5,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step224054 : Forces 13 101 12 [1,7,10,9,0,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step317446 : Forces 13 101 13 [1,7,10,9,11,5,0,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step317447 : Forces 13 101 13 [1,7,10,9,11,5,12,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step317448 : Forces 13 101 13 [1,7,10,9,11,5,0,12,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step317449 : Forces 13 101 13 [1,7,10,9,11,5,0,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224055 : Forces 13 101 12 [1,7,10,9,11,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317447⟩, step317448⟩, True.intro⟩, step317449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317450 : Forces 13 101 13 [1,7,10,9,0,5,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317451 : Forces 13 101 13 [1,7,10,9,12,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step317452 : Forces 13 101 13 [1,7,10,9,0,5,11,12,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step317453 : Forces 13 101 13 [1,7,10,9,0,5,11,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224056 : Forces 13 101 12 [1,7,10,9,0,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317451⟩, True.intro⟩, True.intro⟩, step317452⟩, True.intro⟩, step317453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317454 : Forces 13 101 13 [1,7,10,9,0,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317455 : Forces 13 101 13 [1,7,10,9,12,5,0,11,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step317456 : Forces 13 101 13 [1,7,10,9,0,5,12,11,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step317457 : Forces 13 101 13 [1,7,10,9,0,5,0,11,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224057 : Forces 13 101 12 [1,7,10,9,0,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317455⟩, True.intro⟩, step317456⟩, True.intro⟩, True.intro⟩, step317457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224058 : Forces 13 101 12 [1,7,10,9,0,5,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145289 : Forces 13 101 11 [1,7,10,9,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224055⟩, True.intro⟩, step224056⟩, step224057⟩, True.intro⟩, step224058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224059 : Forces 13 101 12 [1,7,0,9,10,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step224060 : Forces 13 101 12 [1,7,11,9,10,5,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step317458 : Forces 13 101 13 [1,7,0,9,10,5,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317459 : Forces 13 101 13 [1,7,12,9,10,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step317460 : Forces 13 101 13 [1,7,0,9,10,5,11,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317461 : Forces 13 101 13 [1,7,0,9,10,5,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224061 : Forces 13 101 12 [1,7,0,9,10,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317460⟩, True.intro⟩, step317461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317462 : Forces 13 101 13 [1,7,0,9,10,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317463 : Forces 13 101 13 [1,7,12,9,10,5,0,11,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step386619 : Forces 13 101 14 [1,7,0,9,10,5,12,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386620 : Forces 13 101 14 [1,7,13,9,10,5,12,11,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c5246290)] ?_
  decide +kernel

theorem step386621 : Forces 13 101 14 [1,7,0,9,10,5,12,11,3,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step317464 : Forces 13 101 13 [1,7,0,9,10,5,12,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317465 : Forces 13 101 13 [1,7,0,9,10,5,0,11,3,12,4,2] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step224062 : Forces 13 101 12 [1,7,0,9,10,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317464⟩, True.intro⟩, True.intro⟩, step317465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224063 : Forces 13 101 12 [1,7,0,9,10,5,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145290 : Forces 13 101 11 [1,7,0,9,10,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224061⟩, step224062⟩, True.intro⟩, step224063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224064 : Forces 13 101 12 [1,7,0,9,0,5,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317466 : Forces 13 101 13 [1,7,11,9,0,5,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317467 : Forces 13 101 13 [1,7,11,9,12,5,10,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step317468 : Forces 13 101 13 [1,7,11,9,0,5,10,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317469 : Forces 13 101 13 [1,7,11,9,0,5,10,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224065 : Forces 13 101 12 [1,7,11,9,0,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317467⟩, True.intro⟩, True.intro⟩, step317468⟩, True.intro⟩, step317469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317470 : Forces 13 101 13 [1,7,0,9,11,5,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317471 : Forces 13 101 13 [1,7,12,9,11,5,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step317472 : Forces 13 101 13 [1,7,0,9,11,5,10,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317473 : Forces 13 101 13 [1,7,0,9,11,5,10,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step224066 : Forces 13 101 12 [1,7,0,9,11,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317472⟩, True.intro⟩, step317473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317474 : Forces 13 101 13 [1,7,0,9,0,5,10,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317475 : Forces 13 101 13 [1,7,12,9,0,5,10,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317476 : Forces 13 101 13 [1,7,0,9,12,5,10,11,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step317477 : Forces 13 101 13 [1,7,0,9,0,5,10,11,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step224067 : Forces 13 101 12 [1,7,0,9,0,5,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317475⟩, True.intro⟩, step317476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224068 : Forces 13 101 12 [1,7,0,9,0,5,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145291 : Forces 13 101 11 [1,7,0,9,0,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224065⟩, True.intro⟩, step224066⟩, True.intro⟩, True.intro⟩, step224067⟩, True.intro⟩, step224068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224069 : Forces 13 101 12 [1,7,0,9,0,5,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step317478 : Forces 13 101 13 [1,7,11,9,0,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423547 : Forces 13 101 15 [1,7,11,9,12,5,0,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423548 : Forces 13 101 15 [1,7,11,9,12,5,14,10,3,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step423549 : Forces 13 101 15 [1,7,11,9,12,5,0,10,3,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step386622 : Forces 13 101 14 [1,7,11,9,12,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423548⟩, True.intro⟩, True.intro⟩, step423549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317479 : Forces 13 101 13 [1,7,11,9,12,5,0,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386622
  decide +kernel

theorem step317480 : Forces 13 101 13 [1,7,11,9,0,5,12,10,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step317481 : Forces 13 101 13 [1,7,11,9,0,5,0,10,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224070 : Forces 13 101 12 [1,7,11,9,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317479⟩, True.intro⟩, step317480⟩, True.intro⟩, True.intro⟩, step317481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317482 : Forces 13 101 13 [1,7,0,9,11,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317483 : Forces 13 101 13 [1,7,12,9,11,5,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step317484 : Forces 13 101 13 [1,7,0,9,11,5,12,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317485 : Forces 13 101 13 [1,7,0,9,11,5,0,10,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step224071 : Forces 13 101 12 [1,7,0,9,11,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317484⟩, True.intro⟩, True.intro⟩, step317485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317486 : Forces 13 101 13 [1,7,0,9,0,5,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317487 : Forces 13 101 13 [1,7,12,9,0,5,11,10,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317488 : Forces 13 101 13 [1,7,0,9,12,5,11,10,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step317489 : Forces 13 101 13 [1,7,0,9,0,5,11,10,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224072 : Forces 13 101 12 [1,7,0,9,0,5,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317487⟩, True.intro⟩, step317488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224073 : Forces 13 101 12 [1,7,0,9,0,5,0,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145292 : Forces 13 101 11 [1,7,0,9,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224070⟩, True.intro⟩, step224071⟩, True.intro⟩, step224072⟩, True.intro⟩, True.intro⟩, step224073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145293 : Forces 13 101 11 [1,7,0,9,0,5,0,0,3,10,4,2] [] Required := by
  refine priced 10001 [(455,p 0x65324e61e314824418820c2),(454,p 0x5531ce61e314824318818c2),(1818,p 0x4cf1ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84282 : Forces 13 101 10 [1,7,0,9,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145289⟩, True.intro⟩, step145290⟩, True.intro⟩, step145291⟩, step145292⟩, True.intro⟩, step145293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145294 : Forces 13 101 11 [1,7,0,0,9,5,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step224074 : Forces 13 101 12 [1,7,10,0,9,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step317490 : Forces 13 101 13 [1,7,10,11,9,5,0,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step317491 : Forces 13 101 13 [1,7,10,11,9,5,12,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step317492 : Forces 13 101 13 [1,7,10,11,9,5,0,12,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step317493 : Forces 13 101 13 [1,7,10,11,9,5,0,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224075 : Forces 13 101 12 [1,7,10,11,9,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317491⟩, step317492⟩, True.intro⟩, step317493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317494 : Forces 13 101 13 [1,7,10,0,9,5,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386623 : Forces 13 101 14 [1,7,10,12,9,5,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386624 : Forces 13 101 14 [1,7,10,12,9,5,11,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386625 : Forces 13 101 14 [1,7,10,12,9,5,11,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317495 : Forces 13 101 13 [1,7,10,12,9,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386624⟩, True.intro⟩, step386625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386626 : Forces 13 101 14 [1,7,10,0,9,5,11,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step386627 : Forces 13 101 14 [1,7,10,13,9,5,11,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step386628 : Forces 13 101 14 [1,7,10,0,9,5,11,12,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317496 : Forces 13 101 13 [1,7,10,0,9,5,11,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317497 : Forces 13 101 13 [1,7,10,0,9,5,11,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224076 : Forces 13 101 12 [1,7,10,0,9,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317496⟩, True.intro⟩, step317497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224077 : Forces 13 101 12 [1,7,10,0,9,5,0,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step224078 : Forces 13 101 12 [1,7,10,0,9,5,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145295 : Forces 13 101 11 [1,7,10,0,9,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224075⟩, True.intro⟩, True.intro⟩, step224076⟩, step224077⟩, True.intro⟩, step224078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224079 : Forces 13 101 12 [1,7,0,10,9,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step224080 : Forces 13 101 12 [1,7,11,10,9,5,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step317498 : Forces 13 101 13 [1,7,0,10,9,5,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317499 : Forces 13 101 13 [1,7,12,10,9,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step386629 : Forces 13 101 14 [1,7,0,10,9,5,11,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step386630 : Forces 13 101 14 [1,7,13,10,9,5,11,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step386631 : Forces 13 101 14 [1,7,0,10,9,5,11,12,3,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step317500 : Forces 13 101 13 [1,7,0,10,9,5,11,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317501 : Forces 13 101 13 [1,7,0,10,9,5,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224081 : Forces 13 101 12 [1,7,0,10,9,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317500⟩, True.intro⟩, step317501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224082 : Forces 13 101 12 [1,7,0,10,9,5,0,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step224083 : Forces 13 101 12 [1,7,0,10,9,5,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step145296 : Forces 13 101 11 [1,7,0,10,9,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224081⟩, step224082⟩, True.intro⟩, step224083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224084 : Forces 13 101 12 [1,7,0,0,9,5,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step317502 : Forces 13 101 13 [1,7,11,0,9,5,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386632 : Forces 13 101 14 [1,7,11,12,9,5,10,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386633 : Forces 13 101 14 [1,7,11,12,9,5,10,13,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step386634 : Forces 13 101 14 [1,7,11,12,9,5,10,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317503 : Forces 13 101 13 [1,7,11,12,9,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386633⟩, True.intro⟩, step386634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317504 : Forces 13 101 13 [1,7,11,0,9,5,10,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317505 : Forces 13 101 13 [1,7,11,0,9,5,10,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224085 : Forces 13 101 12 [1,7,11,0,9,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317504⟩, True.intro⟩, step317505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317506 : Forces 13 101 13 [1,7,0,11,9,5,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317507 : Forces 13 101 13 [1,7,12,11,9,5,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step317508 : Forces 13 101 13 [1,7,0,11,9,5,10,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317509 : Forces 13 101 13 [1,7,0,11,9,5,10,0,3,12,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step224086 : Forces 13 101 12 [1,7,0,11,9,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317508⟩, True.intro⟩, step317509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224087 : Forces 13 101 12 [1,7,0,0,9,5,10,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step224088 : Forces 13 101 12 [1,7,0,0,9,5,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145297 : Forces 13 101 11 [1,7,0,0,9,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224085⟩, step224086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224087⟩, True.intro⟩, step224088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224089 : Forces 13 101 12 [1,7,0,0,9,5,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step317510 : Forces 13 101 13 [1,7,11,0,9,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440821 : Forces 13 101 16 [1,7,11,12,9,5,0,10,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440822 : Forces 13 101 16 [1,7,11,12,9,5,15,10,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step440823 : Forces 13 101 16 [1,7,11,12,9,5,0,10,3,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step423550 : Forces 13 101 15 [1,7,11,12,9,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step440821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440822⟩, True.intro⟩, True.intro⟩, step440823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386635 : Forces 13 101 14 [1,7,11,12,9,5,0,10,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step423550
  decide +kernel

theorem step317511 : Forces 13 101 13 [1,7,11,12,9,5,0,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386635
  decide +kernel

theorem step440824 : Forces 13 101 16 [1,7,11,0,9,5,12,10,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440825 : Forces 13 101 16 [1,7,11,15,9,5,12,10,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step440826 : Forces 13 101 16 [1,7,11,0,9,5,12,10,3,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step423551 : Forces 13 101 15 [1,7,11,0,9,5,12,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step440824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386636 : Forces 13 101 14 [1,7,11,0,9,5,12,10,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step423551
  decide +kernel

theorem step317512 : Forces 13 101 13 [1,7,11,0,9,5,12,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386636
  decide +kernel

theorem step317513 : Forces 13 101 13 [1,7,11,0,9,5,0,10,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224090 : Forces 13 101 12 [1,7,11,0,9,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317511⟩, True.intro⟩, True.intro⟩, step317512⟩, True.intro⟩, True.intro⟩, step317513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317514 : Forces 13 101 13 [1,7,0,11,9,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317515 : Forces 13 101 13 [1,7,12,11,9,5,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step317516 : Forces 13 101 13 [1,7,0,11,9,5,12,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step317517 : Forces 13 101 13 [1,7,0,11,9,5,0,10,3,12,4,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step224091 : Forces 13 101 12 [1,7,0,11,9,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317516⟩, True.intro⟩, True.intro⟩, step317517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317518 : Forces 13 101 13 [1,7,0,0,9,5,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step440827 : Forces 13 101 16 [1,7,12,0,9,5,11,10,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440828 : Forces 13 101 16 [1,7,12,15,9,5,11,10,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step440829 : Forces 13 101 16 [1,7,12,0,9,5,11,10,3,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step423552 : Forces 13 101 15 [1,7,12,0,9,5,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step440827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386637 : Forces 13 101 14 [1,7,12,0,9,5,11,10,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step423552
  decide +kernel

theorem step317519 : Forces 13 101 13 [1,7,12,0,9,5,11,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386637
  decide +kernel

theorem step317520 : Forces 13 101 13 [1,7,0,12,9,5,11,10,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step317521 : Forces 13 101 13 [1,7,0,0,9,5,11,10,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224092 : Forces 13 101 12 [1,7,0,0,9,5,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317519⟩, step317520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224093 : Forces 13 101 12 [1,7,0,0,9,5,0,10,3,11,4,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step145298 : Forces 13 101 11 [1,7,0,0,9,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224090⟩, step224091⟩, True.intro⟩, True.intro⟩, step224092⟩, True.intro⟩, True.intro⟩, step224093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145299 : Forces 13 101 11 [1,7,0,0,9,5,0,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step84283 : Forces 13 101 10 [1,7,0,0,9,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145295⟩, step145296⟩, True.intro⟩, True.intro⟩, step145297⟩, step145298⟩, True.intro⟩, step145299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145300 : Forces 13 101 11 [1,7,0,0,0,5,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step224094 : Forces 13 101 12 [1,7,10,0,0,5,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step317522 : Forces 13 101 13 [1,7,10,11,0,5,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317523 : Forces 13 101 13 [1,7,10,11,12,5,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step317524 : Forces 13 101 13 [1,7,10,11,0,5,9,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317525 : Forces 13 101 13 [1,7,10,11,0,5,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224095 : Forces 13 101 12 [1,7,10,11,0,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317523⟩, True.intro⟩, True.intro⟩, step317524⟩, True.intro⟩, step317525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317526 : Forces 13 101 13 [1,7,10,0,11,5,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386638 : Forces 13 101 14 [1,7,10,12,11,5,9,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386639 : Forces 13 101 14 [1,7,10,12,11,5,9,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386640 : Forces 13 101 14 [1,7,10,12,11,5,9,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317527 : Forces 13 101 13 [1,7,10,12,11,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386639⟩, True.intro⟩, step386640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386641 : Forces 13 101 14 [1,7,10,0,11,5,9,12,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step386642 : Forces 13 101 14 [1,7,10,13,11,5,9,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step386643 : Forces 13 101 14 [1,7,10,0,11,5,9,12,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317528 : Forces 13 101 13 [1,7,10,0,11,5,9,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step386641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317529 : Forces 13 101 13 [1,7,10,0,11,5,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224096 : Forces 13 101 12 [1,7,10,0,11,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317528⟩, True.intro⟩, step317529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224097 : Forces 13 101 12 [1,7,10,0,0,5,9,11,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step224098 : Forces 13 101 12 [1,7,10,0,0,5,9,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145301 : Forces 13 101 11 [1,7,10,0,0,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224095⟩, step224096⟩, True.intro⟩, True.intro⟩, step224097⟩, True.intro⟩, step224098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224099 : Forces 13 101 12 [1,7,0,10,0,5,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317530 : Forces 13 101 13 [1,7,11,10,0,5,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386644 : Forces 13 101 14 [1,7,11,10,12,5,9,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386645 : Forces 13 101 14 [1,7,11,10,12,5,9,13,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step386646 : Forces 13 101 14 [1,7,11,10,12,5,9,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317531 : Forces 13 101 13 [1,7,11,10,12,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386645⟩, True.intro⟩, step386646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317532 : Forces 13 101 13 [1,7,11,10,0,5,9,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step317533 : Forces 13 101 13 [1,7,11,10,0,5,9,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224100 : Forces 13 101 12 [1,7,11,10,0,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317531⟩, True.intro⟩, True.intro⟩, step317532⟩, True.intro⟩, step317533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317534 : Forces 13 101 13 [1,7,0,10,11,5,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386647 : Forces 13 101 14 [1,7,12,10,11,5,9,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386648 : Forces 13 101 14 [1,7,12,10,11,5,9,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386649 : Forces 13 101 14 [1,7,12,10,11,5,9,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317535 : Forces 13 101 13 [1,7,12,10,11,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386648⟩, True.intro⟩, step386649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317536 : Forces 13 101 13 [1,7,0,10,11,5,9,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step317537 : Forces 13 101 13 [1,7,0,10,11,5,9,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step224101 : Forces 13 101 12 [1,7,0,10,11,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317536⟩, True.intro⟩, step317537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224102 : Forces 13 101 12 [1,7,0,10,0,5,9,11,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step224103 : Forces 13 101 12 [1,7,0,10,0,5,9,0,3,11,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step145302 : Forces 13 101 11 [1,7,0,10,0,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224100⟩, True.intro⟩, step224101⟩, True.intro⟩, True.intro⟩, step224102⟩, True.intro⟩, step224103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224104 : Forces 13 101 12 [1,7,0,0,10,5,9,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step317538 : Forces 13 101 13 [1,7,11,0,10,5,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386650 : Forces 13 101 14 [1,7,11,12,10,5,9,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386651 : Forces 13 101 14 [1,7,11,12,10,5,9,13,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step386652 : Forces 13 101 14 [1,7,11,12,10,5,9,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317539 : Forces 13 101 13 [1,7,11,12,10,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386651⟩, True.intro⟩, step386652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317540 : Forces 13 101 13 [1,7,11,0,10,5,9,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317541 : Forces 13 101 13 [1,7,11,0,10,5,9,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224105 : Forces 13 101 12 [1,7,11,0,10,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317540⟩, True.intro⟩, step317541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317542 : Forces 13 101 13 [1,7,0,11,10,5,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386653 : Forces 13 101 14 [1,7,12,11,10,5,9,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386654 : Forces 13 101 14 [1,7,12,11,10,5,9,13,3,0,4,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step386655 : Forces 13 101 14 [1,7,12,11,10,5,9,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317543 : Forces 13 101 13 [1,7,12,11,10,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386654⟩, True.intro⟩, step386655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317544 : Forces 13 101 13 [1,7,0,11,10,5,9,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317545 : Forces 13 101 13 [1,7,0,11,10,5,9,0,3,12,4,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step224106 : Forces 13 101 12 [1,7,0,11,10,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317544⟩, True.intro⟩, step317545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224107 : Forces 13 101 12 [1,7,0,0,10,5,9,11,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step224108 : Forces 13 101 12 [1,7,0,0,10,5,9,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145303 : Forces 13 101 11 [1,7,0,0,10,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224105⟩, step224106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224107⟩, True.intro⟩, step224108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224109 : Forces 13 101 12 [1,7,0,0,0,5,9,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step224110 : Forces 13 101 12 [1,7,11,0,0,5,9,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step317546 : Forces 13 101 13 [1,7,0,11,0,5,9,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317547 : Forces 13 101 13 [1,7,12,11,0,5,9,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step317548 : Forces 13 101 13 [1,7,0,11,12,5,9,10,3,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c628c3c618830c2),(1333,p 0x18c6)] ?_
  decide +kernel

theorem step317549 : Forces 13 101 13 [1,7,0,11,0,5,9,10,3,12,4,2] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step224111 : Forces 13 101 12 [1,7,0,11,0,5,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317547⟩, True.intro⟩, step317548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317550 : Forces 13 101 13 [1,7,0,0,11,5,9,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step317551 : Forces 13 101 13 [1,7,12,0,11,5,9,10,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step317552 : Forces 13 101 13 [1,7,0,12,11,5,9,10,3,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c628c3c618830c2),(1333,p 0x18c6)] ?_
  decide +kernel

theorem step317553 : Forces 13 101 13 [1,7,0,0,11,5,9,10,3,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step224112 : Forces 13 101 12 [1,7,0,0,11,5,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317551⟩, step317552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224113 : Forces 13 101 12 [1,7,0,0,0,5,9,10,3,11,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step145304 : Forces 13 101 11 [1,7,0,0,0,5,9,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224110⟩, step224111⟩, step224112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145305 : Forces 13 101 11 [1,7,0,0,0,5,9,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step84284 : Forces 13 101 10 [1,7,0,0,0,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145301⟩, step145302⟩, step145303⟩, True.intro⟩, True.intro⟩, step145304⟩, True.intro⟩, step145305⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
