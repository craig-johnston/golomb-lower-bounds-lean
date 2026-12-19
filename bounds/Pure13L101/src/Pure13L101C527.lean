import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62636 : Forces 13 101 10 [1,3,0,0,0,5,0,0,7,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115492 : Forces 13 101 11 [1,3,9,0,0,5,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step115493 : Forces 13 101 11 [1,3,9,10,0,5,0,0,7,0,2,6] [] Required := by
  refine priced 10002 [(278,p 0x1931493299273111ca40c51862883142),(833,p 0x64c524aa649cc3c62902946),(278,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step115494 : Forces 13 101 11 [1,3,9,0,10,5,0,0,7,0,2,6] [] Required := by
  refine priced 5000 [(263,p 0x1931492e992730839478c41862083102),(66,p 0xc98a4933c739858841842082102),(1250,p 0x16a5133c73982108)] ?_
  decide +kernel

theorem step115495 : Forces 13 101 11 [1,3,9,0,0,5,10,0,7,0,2,6] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x529425081a2108)] ?_
  decide +kernel

theorem step183401 : Forces 13 101 12 [1,3,9,0,0,5,0,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step183402 : Forces 13 101 12 [1,3,9,11,0,5,0,10,7,0,2,6] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step183403 : Forces 13 101 12 [1,3,9,0,11,5,0,10,7,0,2,6] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c520992730939478c41862083102),(1765,p 0x5a943c73982108),(588,p 0x16a50739c2108)] ?_
  decide +kernel

theorem step183404 : Forces 13 101 12 [1,3,9,0,0,5,11,10,7,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x3262922d481e68841842082102),(1,p 0x2d4a1a2108),(3,p 0x162108)] ?_
  decide +kernel

theorem step183405 : Forces 13 101 12 [1,3,9,0,0,5,0,10,7,11,2,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step115496 : Forces 13 101 11 [1,3,9,0,0,5,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183402⟩, step183403⟩, True.intro⟩, step183404⟩, True.intro⟩, True.intro⟩, step183405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115497 : Forces 13 101 11 [1,3,9,0,0,5,0,0,7,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62637 : Forces 13 101 10 [1,3,9,0,0,5,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115493⟩, step115494⟩, True.intro⟩, step115495⟩, step115496⟩, True.intro⟩, step115497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115498 : Forces 13 101 11 [1,3,0,9,0,5,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115499 : Forces 13 101 11 [1,3,10,9,0,5,0,0,7,0,2,6] [] Required := by
  refine priced 10002 [(278,p 0x1931492e992730f1ca40c51862883142),(1111,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step183406 : Forces 13 101 12 [1,3,0,9,10,5,0,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step183407 : Forces 13 101 12 [1,3,11,9,10,5,0,0,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step271139 : Forces 13 101 13 [1,3,0,9,10,5,11,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271140 : Forces 13 101 13 [1,3,12,9,10,5,11,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271141 : Forces 13 101 13 [1,3,0,9,10,5,11,12,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271142 : Forces 13 101 13 [1,3,0,9,10,5,11,0,7,12,2,6] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step183408 : Forces 13 101 12 [1,3,0,9,10,5,11,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271141⟩, True.intro⟩, step271142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271143 : Forces 13 101 13 [1,3,0,9,10,5,0,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271144 : Forces 13 101 13 [1,3,12,9,10,5,0,11,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step271145 : Forces 13 101 13 [1,3,0,9,10,5,12,11,7,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271146 : Forces 13 101 13 [1,3,0,9,10,5,0,11,7,12,2,6] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step183409 : Forces 13 101 12 [1,3,0,9,10,5,0,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271145⟩, True.intro⟩, True.intro⟩, step271146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183410 : Forces 13 101 12 [1,3,0,9,10,5,0,0,7,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115500 : Forces 13 101 11 [1,3,0,9,10,5,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183408⟩, step183409⟩, True.intro⟩, step183410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183411 : Forces 13 101 12 [1,3,0,9,0,5,10,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step183412 : Forces 13 101 12 [1,3,11,9,0,5,10,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271147 : Forces 13 101 13 [1,3,0,9,11,5,10,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271148 : Forces 13 101 13 [1,3,12,9,11,5,10,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step359356 : Forces 13 101 14 [1,3,0,9,11,5,10,12,7,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359357 : Forces 13 101 14 [1,3,13,9,11,5,10,12,7,0,2,6] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step359358 : Forces 13 101 14 [1,3,0,9,11,5,10,12,7,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271149 : Forces 13 101 13 [1,3,0,9,11,5,10,12,7,0,2,6] [] Required := by
  refine splitGap ?_ step359356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271150 : Forces 13 101 13 [1,3,0,9,11,5,10,0,7,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183413 : Forces 13 101 12 [1,3,0,9,11,5,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271149⟩, True.intro⟩, step271150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271151 : Forces 13 101 13 [1,3,0,9,0,5,10,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271152 : Forces 13 101 13 [1,3,12,9,0,5,10,11,7,0,2,6] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step271153 : Forces 13 101 13 [1,3,0,9,12,5,10,11,7,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271154 : Forces 13 101 13 [1,3,0,9,0,5,10,11,7,12,2,6] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step183414 : Forces 13 101 12 [1,3,0,9,0,5,10,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271152⟩, True.intro⟩, step271153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183415 : Forces 13 101 12 [1,3,0,9,0,5,10,0,7,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115501 : Forces 13 101 11 [1,3,0,9,0,5,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183412⟩, True.intro⟩, step183413⟩, True.intro⟩, True.intro⟩, step183414⟩, True.intro⟩, step183415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183416 : Forces 13 101 12 [1,3,0,9,0,5,0,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step183417 : Forces 13 101 12 [1,3,11,9,0,5,0,10,7,0,2,6] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step271155 : Forces 13 101 13 [1,3,0,9,11,5,0,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271156 : Forces 13 101 13 [1,3,12,9,11,5,0,10,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step271157 : Forces 13 101 13 [1,3,0,9,11,5,12,10,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271158 : Forces 13 101 13 [1,3,0,9,11,5,0,10,7,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183418 : Forces 13 101 12 [1,3,0,9,11,5,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271157⟩, True.intro⟩, True.intro⟩, step271158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271159 : Forces 13 101 13 [1,3,0,9,0,5,11,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271160 : Forces 13 101 13 [1,3,12,9,0,5,11,10,7,0,2,6] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step271161 : Forces 13 101 13 [1,3,0,9,12,5,11,10,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271162 : Forces 13 101 13 [1,3,0,9,0,5,11,10,7,12,2,6] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step183419 : Forces 13 101 12 [1,3,0,9,0,5,11,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271160⟩, True.intro⟩, step271161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183420 : Forces 13 101 12 [1,3,0,9,0,5,0,10,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115502 : Forces 13 101 11 [1,3,0,9,0,5,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183417⟩, True.intro⟩, step183418⟩, True.intro⟩, step183419⟩, True.intro⟩, True.intro⟩, step183420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115503 : Forces 13 101 11 [1,3,0,9,0,5,0,0,7,10,2,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x4d11ce61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62638 : Forces 13 101 10 [1,3,0,9,0,5,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115499⟩, True.intro⟩, step115500⟩, True.intro⟩, step115501⟩, step115502⟩, True.intro⟩, step115503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115504 : Forces 13 101 11 [1,3,0,0,9,5,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step115505 : Forces 13 101 11 [1,3,10,0,9,5,0,0,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step183421 : Forces 13 101 12 [1,3,0,10,9,5,0,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step183422 : Forces 13 101 12 [1,3,11,10,9,5,0,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step271163 : Forces 13 101 13 [1,3,0,10,9,5,11,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271164 : Forces 13 101 13 [1,3,12,10,9,5,11,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271165 : Forces 13 101 13 [1,3,0,10,9,5,11,12,7,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271166 : Forces 13 101 13 [1,3,0,10,9,5,11,0,7,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183423 : Forces 13 101 12 [1,3,0,10,9,5,11,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271165⟩, True.intro⟩, step271166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271167 : Forces 13 101 13 [1,3,0,10,9,5,0,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271168 : Forces 13 101 13 [1,3,12,10,9,5,0,11,7,0,2,6] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step271169 : Forces 13 101 13 [1,3,0,10,9,5,12,11,7,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271170 : Forces 13 101 13 [1,3,0,10,9,5,0,11,7,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183424 : Forces 13 101 12 [1,3,0,10,9,5,0,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271169⟩, True.intro⟩, True.intro⟩, step271170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183425 : Forces 13 101 12 [1,3,0,10,9,5,0,0,7,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115506 : Forces 13 101 11 [1,3,0,10,9,5,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183423⟩, step183424⟩, True.intro⟩, step183425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183426 : Forces 13 101 12 [1,3,0,0,9,5,10,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183427 : Forces 13 101 12 [1,3,11,0,9,5,10,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271171 : Forces 13 101 13 [1,3,0,11,9,5,10,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271172 : Forces 13 101 13 [1,3,12,11,9,5,10,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271173 : Forces 13 101 13 [1,3,0,11,9,5,10,12,7,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271174 : Forces 13 101 13 [1,3,0,11,9,5,10,0,7,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183428 : Forces 13 101 12 [1,3,0,11,9,5,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271173⟩, True.intro⟩, step271174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271175 : Forces 13 101 13 [1,3,0,0,9,5,10,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271176 : Forces 13 101 13 [1,3,12,0,9,5,10,11,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271177 : Forces 13 101 13 [1,3,0,12,9,5,10,11,7,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271178 : Forces 13 101 13 [1,3,0,0,9,5,10,11,7,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183429 : Forces 13 101 12 [1,3,0,0,9,5,10,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271176⟩, step271177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183430 : Forces 13 101 12 [1,3,0,0,9,5,10,0,7,11,2,6] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step115507 : Forces 13 101 11 [1,3,0,0,9,5,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183427⟩, step183428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183429⟩, True.intro⟩, step183430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183431 : Forces 13 101 12 [1,3,0,0,9,5,0,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183432 : Forces 13 101 12 [1,3,11,0,9,5,0,10,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step271179 : Forces 13 101 13 [1,3,0,11,9,5,0,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271180 : Forces 13 101 13 [1,3,12,11,9,5,0,10,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step271181 : Forces 13 101 13 [1,3,0,11,9,5,12,10,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271182 : Forces 13 101 13 [1,3,0,11,9,5,0,10,7,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183433 : Forces 13 101 12 [1,3,0,11,9,5,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271181⟩, True.intro⟩, True.intro⟩, step271182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271183 : Forces 13 101 13 [1,3,0,0,9,5,11,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271184 : Forces 13 101 13 [1,3,12,0,9,5,11,10,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271185 : Forces 13 101 13 [1,3,0,12,9,5,11,10,7,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271186 : Forces 13 101 13 [1,3,0,0,9,5,11,10,7,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183434 : Forces 13 101 12 [1,3,0,0,9,5,11,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271184⟩, step271185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183435 : Forces 13 101 12 [1,3,0,0,9,5,0,10,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115508 : Forces 13 101 11 [1,3,0,0,9,5,0,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183432⟩, step183433⟩, True.intro⟩, True.intro⟩, step183434⟩, True.intro⟩, True.intro⟩, step183435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115509 : Forces 13 101 11 [1,3,0,0,9,5,0,0,7,10,2,6] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step62639 : Forces 13 101 10 [1,3,0,0,9,5,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115505⟩, step115506⟩, True.intro⟩, True.intro⟩, step115507⟩, step115508⟩, True.intro⟩, step115509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115510 : Forces 13 101 11 [1,3,0,0,0,5,9,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step115511 : Forces 13 101 11 [1,3,10,0,0,5,9,0,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step183436 : Forces 13 101 12 [1,3,0,10,0,5,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step183437 : Forces 13 101 12 [1,3,11,10,0,5,9,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271187 : Forces 13 101 13 [1,3,0,10,11,5,9,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271188 : Forces 13 101 13 [1,3,12,10,11,5,9,0,7,0,2,6] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step271189 : Forces 13 101 13 [1,3,0,10,11,5,9,12,7,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271190 : Forces 13 101 13 [1,3,0,10,11,5,9,0,7,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183438 : Forces 13 101 12 [1,3,0,10,11,5,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271189⟩, True.intro⟩, step271190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271191 : Forces 13 101 13 [1,3,0,10,0,5,9,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271192 : Forces 13 101 13 [1,3,12,10,0,5,9,11,7,0,2,6] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step271193 : Forces 13 101 13 [1,3,0,10,12,5,9,11,7,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step271194 : Forces 13 101 13 [1,3,0,10,0,5,9,11,7,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step183439 : Forces 13 101 12 [1,3,0,10,0,5,9,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271192⟩, True.intro⟩, step271193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183440 : Forces 13 101 12 [1,3,0,10,0,5,9,0,7,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115512 : Forces 13 101 11 [1,3,0,10,0,5,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183437⟩, True.intro⟩, step183438⟩, True.intro⟩, True.intro⟩, step183439⟩, True.intro⟩, step183440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183441 : Forces 13 101 12 [1,3,0,0,10,5,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183442 : Forces 13 101 12 [1,3,11,0,10,5,9,0,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271195 : Forces 13 101 13 [1,3,0,11,10,5,9,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271196 : Forces 13 101 13 [1,3,12,11,10,5,9,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step271197 : Forces 13 101 13 [1,3,0,11,10,5,9,12,7,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271198 : Forces 13 101 13 [1,3,0,11,10,5,9,0,7,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183443 : Forces 13 101 12 [1,3,0,11,10,5,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step271195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271197⟩, True.intro⟩, step271198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271199 : Forces 13 101 13 [1,3,0,0,10,5,9,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271200 : Forces 13 101 13 [1,3,12,0,10,5,9,11,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step271201 : Forces 13 101 13 [1,3,0,12,10,5,9,11,7,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step271202 : Forces 13 101 13 [1,3,0,0,10,5,9,11,7,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step183444 : Forces 13 101 12 [1,3,0,0,10,5,9,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step271199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271200⟩, step271201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183445 : Forces 13 101 12 [1,3,0,0,10,5,9,0,7,11,2,6] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step115513 : Forces 13 101 11 [1,3,0,0,10,5,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step183441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183442⟩, step183443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183444⟩, True.intro⟩, step183445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183446 : Forces 13 101 12 [1,3,0,0,0,5,9,10,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step183447 : Forces 13 101 12 [1,3,11,0,0,5,9,10,7,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271203 : Forces 13 101 13 [1,3,0,11,0,5,9,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271204 : Forces 13 101 13 [1,3,12,11,0,5,9,10,7,0,2,6] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step271205 : Forces 13 101 13 [1,3,0,11,12,5,9,10,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271206 : Forces 13 101 13 [1,3,0,11,0,5,9,10,7,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183448 : Forces 13 101 12 [1,3,0,11,0,5,9,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271204⟩, True.intro⟩, step271205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271207 : Forces 13 101 13 [1,3,0,0,11,5,9,10,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271208 : Forces 13 101 13 [1,3,12,0,11,5,9,10,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step271209 : Forces 13 101 13 [1,3,0,12,11,5,9,10,7,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271210 : Forces 13 101 13 [1,3,0,0,11,5,9,10,7,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183449 : Forces 13 101 12 [1,3,0,0,11,5,9,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step271207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271208⟩, step271209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183450 : Forces 13 101 12 [1,3,0,0,0,5,9,10,7,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115514 : Forces 13 101 11 [1,3,0,0,0,5,9,10,7,0,2,6] [] Required := by
  refine splitGap ?_ step183446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183447⟩, step183448⟩, step183449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115515 : Forces 13 101 11 [1,3,0,0,0,5,9,0,7,10,2,6] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step62640 : Forces 13 101 10 [1,3,0,0,0,5,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step115510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115511⟩, step115512⟩, step115513⟩, True.intro⟩, True.intro⟩, step115514⟩, True.intro⟩, step115515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115516 : Forces 13 101 11 [1,3,0,0,0,5,0,9,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step183451 : Forces 13 101 12 [1,3,10,0,0,5,0,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step271211 : Forces 13 101 13 [1,3,10,11,0,5,0,9,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step271212 : Forces 13 101 13 [1,3,10,11,12,5,0,9,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step271213 : Forces 13 101 13 [1,3,10,11,0,5,12,9,7,0,2,6] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step271214 : Forces 13 101 13 [1,3,10,11,0,5,0,9,7,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step183452 : Forces 13 101 12 [1,3,10,11,0,5,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step271211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271212⟩, True.intro⟩, step271213⟩, True.intro⟩, True.intro⟩, step271214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183453 : Forces 13 101 12 [1,3,10,0,11,5,0,9,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183454 : Forces 13 101 12 [1,3,10,0,0,5,11,9,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183455 : Forces 13 101 12 [1,3,10,0,0,5,0,9,7,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115517 : Forces 13 101 11 [1,3,10,0,0,5,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step183451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183452⟩, step183453⟩, True.intro⟩, step183454⟩, True.intro⟩, True.intro⟩, step183455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183456 : Forces 13 101 12 [1,3,0,10,0,5,0,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step271215 : Forces 13 101 13 [1,3,11,10,0,5,0,9,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step271216 : Forces 13 101 13 [1,3,11,10,12,5,0,9,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step271217 : Forces 13 101 13 [1,3,11,10,0,5,12,9,7,0,2,6] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step271218 : Forces 13 101 13 [1,3,11,10,0,5,0,9,7,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183457 : Forces 13 101 12 [1,3,11,10,0,5,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step271215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271216⟩, True.intro⟩, step271217⟩, True.intro⟩, True.intro⟩, step271218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183458 : Forces 13 101 12 [1,3,0,10,11,5,0,9,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183459 : Forces 13 101 12 [1,3,0,10,0,5,11,9,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183460 : Forces 13 101 12 [1,3,0,10,0,5,0,9,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115518 : Forces 13 101 11 [1,3,0,10,0,5,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step183456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183457⟩, True.intro⟩, step183458⟩, True.intro⟩, step183459⟩, True.intro⟩, True.intro⟩, step183460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183461 : Forces 13 101 12 [1,3,0,0,10,5,0,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183462 : Forces 13 101 12 [1,3,11,0,10,5,0,9,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step271219 : Forces 13 101 13 [1,3,0,11,10,5,0,9,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271220 : Forces 13 101 13 [1,3,12,11,10,5,0,9,7,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step271221 : Forces 13 101 13 [1,3,0,11,10,5,12,9,7,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271222 : Forces 13 101 13 [1,3,0,11,10,5,0,9,7,12,2,6] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step183463 : Forces 13 101 12 [1,3,0,11,10,5,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step271219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271221⟩, True.intro⟩, True.intro⟩, step271222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183464 : Forces 13 101 12 [1,3,0,0,10,5,11,9,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183465 : Forces 13 101 12 [1,3,0,0,10,5,0,9,7,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115519 : Forces 13 101 11 [1,3,0,0,10,5,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step183461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183462⟩, step183463⟩, True.intro⟩, True.intro⟩, step183464⟩, True.intro⟩, True.intro⟩, step183465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183466 : Forces 13 101 12 [1,3,0,0,0,5,10,9,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step183467 : Forces 13 101 12 [1,3,11,0,0,5,10,9,7,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271223 : Forces 13 101 13 [1,3,0,11,0,5,10,9,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271224 : Forces 13 101 13 [1,3,12,11,0,5,10,9,7,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step271225 : Forces 13 101 13 [1,3,0,11,12,5,10,9,7,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271226 : Forces 13 101 13 [1,3,0,11,0,5,10,9,7,12,2,6] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step183468 : Forces 13 101 12 [1,3,0,11,0,5,10,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step271223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271224⟩, True.intro⟩, step271225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183469 : Forces 13 101 12 [1,3,0,0,11,5,10,9,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183470 : Forces 13 101 12 [1,3,0,0,0,5,10,9,7,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115520 : Forces 13 101 11 [1,3,0,0,0,5,10,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step183466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183467⟩, step183468⟩, step183469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115521 : Forces 13 101 11 [1,3,0,0,0,5,0,9,7,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62641 : Forces 13 101 10 [1,3,0,0,0,5,0,9,7,0,2,6] [] Required := by
  refine splitGap ?_ step115516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115517⟩, step115518⟩, step115519⟩, True.intro⟩, step115520⟩, True.intro⟩, True.intro⟩, step115521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62642 : Forces 13 101 10 [1,3,0,0,0,5,0,0,7,9,2,6] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29437 : Forces 13 101 9 [1,3,0,0,0,5,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step62636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62637⟩, step62638⟩, step62639⟩, True.intro⟩, step62640⟩, step62641⟩, True.intro⟩, step62642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13530 : Forces 13 101 8 [1,3,0,0,0,5,0,0,7,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29437
  decide +kernel

theorem step13531 : Forces 13 101 8 [1,3,0,0,0,5,0,0,0,7,2,6] [] Required := by
  refine priced 10002 [(1071,p 0x32aa241cc3cd24418820c2),(358,p 0x32aa241cc3cd24318818c2),(357,p 0x2a8a239cc3491c318818c2),(357,p 0xaa239ce3491c318818c2),(1428,p 0x111ce7162108)] ?_
  decide +kernel

theorem step6390 : Forces 13 101 7 [1,3,0,0,0,0,5,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6391 : Forces 13 101 7 [1,3,6,0,0,0,5,0,0,0,2,0] [] Required := by
  refine priced 10001 [(526,p 0x3263166594c941c89e68a41842082102),(527,p 0x3263166594c941c89e68841842082102),(526,p 0x3263166574c841c89e58841842082102),(526,p 0x3263165d344841c6962108),(527,p 0xc98c59321081a294a),(526,p 0x3263164c8420294a),(526,p 0xc98c588420294a)] ?_
  decide +kernel

theorem step6392 : Forces 13 101 7 [1,3,0,6,0,0,5,0,0,0,2,0] [] Required := by
  refine priced 10002 [(392,p 0x3263166595cb41c9a239482c518828c2),(196,p 0x3263166595c941c8a239482c518828c2),(196,p 0x3263166594c941c89e314824418820c2),(589,p 0x3263166574c941c89e314824418820c2),(196,p 0x64c62c5a9421081a294a)] ?_
  decide +kernel

end Pure13L101
