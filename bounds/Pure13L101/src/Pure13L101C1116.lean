import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75277 : Forces 13 101 10 [1,7,0,3,0,0,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step75278 : Forces 13 101 10 [1,7,9,3,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step135144 : Forces 13 101 11 [1,7,0,3,9,0,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step135145 : Forces 13 101 11 [1,7,10,3,9,0,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step211615 : Forces 13 101 12 [1,7,0,3,9,10,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step211616 : Forces 13 101 12 [1,7,11,3,9,10,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step211617 : Forces 13 101 12 [1,7,0,3,9,10,11,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step211618 : Forces 13 101 12 [1,7,0,3,9,10,0,5,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step377462 : Forces 13 101 14 [1,7,0,3,9,10,0,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step377463 : Forces 13 101 14 [1,7,13,3,9,10,0,5,0,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step418470 : Forces 13 101 15 [1,7,0,3,9,10,13,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418471 : Forces 13 101 15 [1,7,14,3,9,10,13,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418472 : Forces 13 101 15 [1,7,0,3,9,10,13,5,14,11,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step377464 : Forces 13 101 14 [1,7,0,3,9,10,13,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step418470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418473 : Forces 13 101 15 [1,7,0,3,9,10,0,5,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418474 : Forces 13 101 15 [1,7,14,3,9,10,0,5,13,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418475 : Forces 13 101 15 [1,7,0,3,9,10,14,5,13,11,4,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step377465 : Forces 13 101 14 [1,7,0,3,9,10,0,5,13,11,4,2] [] Required := by
  refine splitGap ?_ step418473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304190 : Forces 13 101 13 [1,7,0,3,9,10,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step377462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377464⟩, True.intro⟩, step377465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211619 : Forces 13 101 12 [1,7,0,3,9,10,0,5,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step304190
  decide +kernel

theorem step135146 : Forces 13 101 11 [1,7,0,3,9,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211617⟩, True.intro⟩, step211618⟩, step211619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211620 : Forces 13 101 12 [1,7,0,3,9,0,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211621 : Forces 13 101 12 [1,7,11,3,9,0,10,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step377466 : Forces 13 101 14 [1,7,0,3,9,11,10,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step377467 : Forces 13 101 14 [1,7,13,3,9,11,10,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step377468 : Forces 13 101 14 [1,7,0,3,9,11,10,5,13,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step418476 : Forces 13 101 15 [1,7,0,3,9,11,10,5,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418477 : Forces 13 101 15 [1,7,14,3,9,11,10,5,0,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418478 : Forces 13 101 15 [1,7,0,3,9,11,10,5,14,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step377469 : Forces 13 101 14 [1,7,0,3,9,11,10,5,0,13,4,2] [] Required := by
  refine splitGap ?_ step418476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304191 : Forces 13 101 13 [1,7,0,3,9,11,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step377466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377468⟩, step377469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211622 : Forces 13 101 12 [1,7,0,3,9,11,10,5,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304191
  decide +kernel

theorem step377470 : Forces 13 101 14 [1,7,0,3,9,0,10,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377471 : Forces 13 101 14 [1,7,13,3,9,0,10,5,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step377472 : Forces 13 101 14 [1,7,0,3,9,13,10,5,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step377473 : Forces 13 101 14 [1,7,0,3,9,0,10,5,11,13,4,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step304192 : Forces 13 101 13 [1,7,0,3,9,0,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step377470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377471⟩, True.intro⟩, True.intro⟩, step377472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211623 : Forces 13 101 12 [1,7,0,3,9,0,10,5,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step304192
  decide +kernel

theorem step211624 : Forces 13 101 12 [1,7,0,3,9,0,10,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135147 : Forces 13 101 11 [1,7,0,3,9,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211621⟩, True.intro⟩, True.intro⟩, step211622⟩, True.intro⟩, True.intro⟩, step211623⟩, step211624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135148 : Forces 13 101 11 [1,7,0,3,9,0,0,5,10,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c8314418834518828c2),(172,p 0x19314918a41344731439882c518828c2)] ?_
  decide +kernel

theorem step211625 : Forces 13 101 12 [1,7,0,3,9,0,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step211626 : Forces 13 101 12 [1,7,11,3,9,0,0,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step377474 : Forces 13 101 14 [1,7,0,3,9,11,0,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step377475 : Forces 13 101 14 [1,7,13,3,9,11,0,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step438601 : Forces 13 101 16 [1,7,0,3,9,11,13,5,0,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438602 : Forces 13 101 16 [1,7,15,3,9,11,13,5,0,10,4,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438603 : Forces 13 101 16 [1,7,0,3,9,11,13,5,15,10,4,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step418479 : Forces 13 101 15 [1,7,0,3,9,11,13,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step438601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377476 : Forces 13 101 14 [1,7,0,3,9,11,13,5,0,10,4,2] [] Required := by
  refine advance 9 11 ?_ step418479
  decide +kernel

theorem step377477 : Forces 13 101 14 [1,7,0,3,9,11,0,5,13,10,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step304193 : Forces 13 101 13 [1,7,0,3,9,11,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step377474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377476⟩, True.intro⟩, step377477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211627 : Forces 13 101 12 [1,7,0,3,9,11,0,5,0,10,4,2] [] Required := by
  refine advance 3 5 ?_ step304193
  decide +kernel

theorem step211628 : Forces 13 101 12 [1,7,0,3,9,0,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step211629 : Forces 13 101 12 [1,7,0,3,9,0,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step135149 : Forces 13 101 11 [1,7,0,3,9,0,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step211625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211626⟩, True.intro⟩, True.intro⟩, step211627⟩, step211628⟩, True.intro⟩, step211629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75279 : Forces 13 101 10 [1,7,0,3,9,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step135144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135145⟩, True.intro⟩, True.intro⟩, step135146⟩, step135147⟩, True.intro⟩, step135148⟩, step135149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135150 : Forces 13 101 11 [1,7,0,3,0,9,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211630 : Forces 13 101 12 [1,7,10,3,0,9,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step211631 : Forces 13 101 12 [1,7,10,3,11,9,0,5,0,0,4,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step211632 : Forces 13 101 12 [1,7,10,3,0,9,11,5,0,0,4,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step304194 : Forces 13 101 13 [1,7,10,3,0,9,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304195 : Forces 13 101 13 [1,7,10,3,12,9,0,5,11,0,4,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step304196 : Forces 13 101 13 [1,7,10,3,0,9,12,5,11,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step304197 : Forces 13 101 13 [1,7,10,3,0,9,0,5,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step211633 : Forces 13 101 12 [1,7,10,3,0,9,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304195⟩, True.intro⟩, step304196⟩, True.intro⟩, True.intro⟩, step304197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211634 : Forces 13 101 12 [1,7,10,3,0,9,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step135151 : Forces 13 101 11 [1,7,10,3,0,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211631⟩, True.intro⟩, step211632⟩, True.intro⟩, step211633⟩, step211634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211635 : Forces 13 101 12 [1,7,0,3,10,9,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step211636 : Forces 13 101 12 [1,7,11,3,10,9,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step304198 : Forces 13 101 13 [1,7,0,3,10,9,11,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step304199 : Forces 13 101 13 [1,7,12,3,10,9,11,5,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step304200 : Forces 13 101 13 [1,7,0,3,10,9,11,5,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step304201 : Forces 13 101 13 [1,7,0,3,10,9,11,5,0,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211637 : Forces 13 101 12 [1,7,0,3,10,9,11,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step304198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304200⟩, step304201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304202 : Forces 13 101 13 [1,7,0,3,10,9,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step304203 : Forces 13 101 13 [1,7,12,3,10,9,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step304204 : Forces 13 101 13 [1,7,0,3,10,9,12,5,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step304205 : Forces 13 101 13 [1,7,0,3,10,9,0,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211638 : Forces 13 101 12 [1,7,0,3,10,9,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304204⟩, True.intro⟩, True.intro⟩, step304205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304206 : Forces 13 101 13 [1,7,0,3,10,9,0,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step304207 : Forces 13 101 13 [1,7,12,3,10,9,0,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304208 : Forces 13 101 13 [1,7,0,3,10,9,12,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step304209 : Forces 13 101 13 [1,7,0,3,10,9,0,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step211639 : Forces 13 101 12 [1,7,0,3,10,9,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step304206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304208⟩, True.intro⟩, step304209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135152 : Forces 13 101 11 [1,7,0,3,10,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211637⟩, True.intro⟩, step211638⟩, step211639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211640 : Forces 13 101 12 [1,7,0,3,0,9,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211641 : Forces 13 101 12 [1,7,11,3,0,9,10,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step304210 : Forces 13 101 13 [1,7,0,3,11,9,10,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step304211 : Forces 13 101 13 [1,7,12,3,11,9,10,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304212 : Forces 13 101 13 [1,7,0,3,11,9,10,5,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step377478 : Forces 13 101 14 [1,7,0,3,11,9,10,5,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step377479 : Forces 13 101 14 [1,7,13,3,11,9,10,5,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377480 : Forces 13 101 14 [1,7,0,3,11,9,10,5,13,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step304213 : Forces 13 101 13 [1,7,0,3,11,9,10,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step377478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211642 : Forces 13 101 12 [1,7,0,3,11,9,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step304210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304212⟩, step304213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304214 : Forces 13 101 13 [1,7,0,3,0,9,10,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304215 : Forces 13 101 13 [1,7,12,3,0,9,10,5,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304216 : Forces 13 101 13 [1,7,0,3,12,9,10,5,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step304217 : Forces 13 101 13 [1,7,0,3,0,9,10,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211643 : Forces 13 101 12 [1,7,0,3,0,9,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304215⟩, True.intro⟩, step304216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211644 : Forces 13 101 12 [1,7,0,3,0,9,10,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135153 : Forces 13 101 11 [1,7,0,3,0,9,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211641⟩, True.intro⟩, step211642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211643⟩, step211644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211645 : Forces 13 101 12 [1,7,0,3,0,9,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step304218 : Forces 13 101 13 [1,7,11,3,0,9,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304219 : Forces 13 101 13 [1,7,11,3,12,9,0,5,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304220 : Forces 13 101 13 [1,7,11,3,0,9,12,5,10,0,4,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step304221 : Forces 13 101 13 [1,7,11,3,0,9,0,5,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step211646 : Forces 13 101 12 [1,7,11,3,0,9,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step304218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304219⟩, True.intro⟩, step304220⟩, True.intro⟩, True.intro⟩, step304221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304222 : Forces 13 101 13 [1,7,0,3,11,9,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step304223 : Forces 13 101 13 [1,7,12,3,11,9,0,5,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304224 : Forces 13 101 13 [1,7,0,3,11,9,12,5,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step377481 : Forces 13 101 14 [1,7,0,3,11,9,0,5,10,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step377482 : Forces 13 101 14 [1,7,13,3,11,9,0,5,10,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377483 : Forces 13 101 14 [1,7,0,3,11,9,13,5,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step304225 : Forces 13 101 13 [1,7,0,3,11,9,0,5,10,12,4,2] [] Required := by
  refine splitGap ?_ step377481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211647 : Forces 13 101 12 [1,7,0,3,11,9,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step304222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304224⟩, True.intro⟩, True.intro⟩, step304225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304226 : Forces 13 101 13 [1,7,0,3,0,9,11,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304227 : Forces 13 101 13 [1,7,12,3,0,9,11,5,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304228 : Forces 13 101 13 [1,7,0,3,12,9,11,5,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304229 : Forces 13 101 13 [1,7,0,3,0,9,11,5,10,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211648 : Forces 13 101 12 [1,7,0,3,0,9,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step304226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304227⟩, True.intro⟩, step304228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211649 : Forces 13 101 12 [1,7,0,3,0,9,0,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135154 : Forces 13 101 11 [1,7,0,3,0,9,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step211645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211646⟩, True.intro⟩, step211647⟩, True.intro⟩, step211648⟩, True.intro⟩, True.intro⟩, step211649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211650 : Forces 13 101 12 [1,7,0,3,0,9,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211651 : Forces 13 101 12 [1,7,11,3,0,9,0,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211652 : Forces 13 101 12 [1,7,0,3,11,9,0,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211653 : Forces 13 101 12 [1,7,0,3,0,9,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step211654 : Forces 13 101 12 [1,7,0,3,0,9,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step135155 : Forces 13 101 11 [1,7,0,3,0,9,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step211650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211651⟩, True.intro⟩, step211652⟩, True.intro⟩, step211653⟩, True.intro⟩, step211654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75280 : Forces 13 101 10 [1,7,0,3,0,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step135150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135151⟩, True.intro⟩, step135152⟩, True.intro⟩, step135153⟩, True.intro⟩, step135154⟩, step135155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135156 : Forces 13 101 11 [1,7,0,3,0,0,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step135157 : Forces 13 101 11 [1,7,10,3,0,0,9,5,0,0,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x65525281293913452902946),(1428,p 0x653252812938f2c52902946)] ?_
  decide +kernel

theorem step211655 : Forces 13 101 12 [1,7,0,3,10,0,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211656 : Forces 13 101 12 [1,7,11,3,10,0,9,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step304230 : Forces 13 101 13 [1,7,0,3,10,11,9,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step304231 : Forces 13 101 13 [1,7,12,3,10,11,9,5,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step304232 : Forces 13 101 13 [1,7,0,3,10,11,9,5,12,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step438604 : Forces 13 101 16 [1,7,0,3,10,11,9,5,0,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438605 : Forces 13 101 16 [1,7,15,3,10,11,9,5,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step438606 : Forces 13 101 16 [1,7,0,3,10,11,9,5,15,12,4,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step418480 : Forces 13 101 15 [1,7,0,3,10,11,9,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step438604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377484 : Forces 13 101 14 [1,7,0,3,10,11,9,5,0,12,4,2] [] Required := by
  refine advance 6 8 ?_ step418480
  decide +kernel

theorem step304233 : Forces 13 101 13 [1,7,0,3,10,11,9,5,0,12,4,2] [] Required := by
  refine advance 3 5 ?_ step377484
  decide +kernel

theorem step211657 : Forces 13 101 12 [1,7,0,3,10,11,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step304230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304232⟩, step304233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304234 : Forces 13 101 13 [1,7,0,3,10,0,9,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304235 : Forces 13 101 13 [1,7,12,3,10,0,9,5,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304236 : Forces 13 101 13 [1,7,0,3,10,12,9,5,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304237 : Forces 13 101 13 [1,7,0,3,10,0,9,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211658 : Forces 13 101 12 [1,7,0,3,10,0,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304235⟩, True.intro⟩, True.intro⟩, step304236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304238 : Forces 13 101 13 [1,7,0,3,10,0,9,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304239 : Forces 13 101 13 [1,7,12,3,10,0,9,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step446695 : Forces 13 101 17 [1,7,0,3,10,12,9,5,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446696 : Forces 13 101 17 [1,7,16,3,10,12,9,5,0,11,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step446697 : Forces 13 101 17 [1,7,0,3,10,12,9,5,16,11,4,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step438607 : Forces 13 101 16 [1,7,0,3,10,12,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step446695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418481 : Forces 13 101 15 [1,7,0,3,10,12,9,5,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step438607
  decide +kernel

theorem step377485 : Forces 13 101 14 [1,7,0,3,10,12,9,5,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step418481
  decide +kernel

theorem step304240 : Forces 13 101 13 [1,7,0,3,10,12,9,5,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step377485
  decide +kernel

theorem step304241 : Forces 13 101 13 [1,7,0,3,10,0,9,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step211659 : Forces 13 101 12 [1,7,0,3,10,0,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step304238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304239⟩, True.intro⟩, True.intro⟩, step304240⟩, True.intro⟩, True.intro⟩, step304241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135158 : Forces 13 101 11 [1,7,0,3,10,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211656⟩, True.intro⟩, True.intro⟩, step211657⟩, True.intro⟩, True.intro⟩, step211658⟩, step211659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211660 : Forces 13 101 12 [1,7,0,3,0,10,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211661 : Forces 13 101 12 [1,7,11,3,0,10,9,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step211662 : Forces 13 101 12 [1,7,0,3,11,10,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step304242 : Forces 13 101 13 [1,7,0,3,0,10,9,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304243 : Forces 13 101 13 [1,7,12,3,0,10,9,5,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step304244 : Forces 13 101 13 [1,7,0,3,12,10,9,5,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304245 : Forces 13 101 13 [1,7,0,3,0,10,9,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211663 : Forces 13 101 12 [1,7,0,3,0,10,9,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304243⟩, True.intro⟩, step304244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304246 : Forces 13 101 13 [1,7,0,3,0,10,9,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step304247 : Forces 13 101 13 [1,7,12,3,0,10,9,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304248 : Forces 13 101 13 [1,7,0,3,12,10,9,5,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304249 : Forces 13 101 13 [1,7,0,3,0,10,9,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step211664 : Forces 13 101 12 [1,7,0,3,0,10,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step304246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304247⟩, True.intro⟩, step304248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135159 : Forces 13 101 11 [1,7,0,3,0,10,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211661⟩, True.intro⟩, step211662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211663⟩, step211664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211665 : Forces 13 101 12 [1,7,0,3,0,0,9,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211666 : Forces 13 101 12 [1,7,11,3,0,0,9,5,10,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step211667 : Forces 13 101 12 [1,7,0,3,11,0,9,5,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step304250 : Forces 13 101 13 [1,7,0,3,0,11,9,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304251 : Forces 13 101 13 [1,7,12,3,0,11,9,5,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304252 : Forces 13 101 13 [1,7,0,3,12,11,9,5,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304253 : Forces 13 101 13 [1,7,0,3,0,11,9,5,10,12,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step211668 : Forces 13 101 12 [1,7,0,3,0,11,9,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step304250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304251⟩, True.intro⟩, step304252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211669 : Forces 13 101 12 [1,7,0,3,0,0,9,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135160 : Forces 13 101 11 [1,7,0,3,0,0,9,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step211665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211666⟩, True.intro⟩, step211667⟩, step211668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135161 : Forces 13 101 11 [1,7,0,3,0,0,9,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step75281 : Forces 13 101 10 [1,7,0,3,0,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step135156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135157⟩, True.intro⟩, step135158⟩, step135159⟩, True.intro⟩, True.intro⟩, step135160⟩, step135161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135162 : Forces 13 101 11 [1,7,0,3,0,0,0,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step211670 : Forces 13 101 12 [1,7,10,3,0,0,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step211671 : Forces 13 101 12 [1,7,10,3,11,0,0,5,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step304254 : Forces 13 101 13 [1,7,10,3,0,11,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304255 : Forces 13 101 13 [1,7,10,3,12,11,0,5,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step304256 : Forces 13 101 13 [1,7,10,3,0,11,12,5,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step304257 : Forces 13 101 13 [1,7,10,3,0,11,0,5,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step211672 : Forces 13 101 12 [1,7,10,3,0,11,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step304254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304255⟩, True.intro⟩, step304256⟩, True.intro⟩, True.intro⟩, step304257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211673 : Forces 13 101 12 [1,7,10,3,0,0,11,5,9,0,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5247962948),(3333,p 0xa5287962948)] ?_
  decide +kernel

theorem step211674 : Forces 13 101 12 [1,7,10,3,0,0,0,5,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step135163 : Forces 13 101 11 [1,7,10,3,0,0,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step211670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211671⟩, step211672⟩, step211673⟩, True.intro⟩, True.intro⟩, step211674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211675 : Forces 13 101 12 [1,7,0,3,10,0,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step211676 : Forces 13 101 12 [1,7,11,3,10,0,0,5,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step304258 : Forces 13 101 13 [1,7,0,3,10,11,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step304259 : Forces 13 101 13 [1,7,12,3,10,11,0,5,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step304260 : Forces 13 101 13 [1,7,0,3,10,11,12,5,9,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step304261 : Forces 13 101 13 [1,7,0,3,10,11,0,5,9,12,4,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step211677 : Forces 13 101 12 [1,7,0,3,10,11,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step304258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304260⟩, True.intro⟩, True.intro⟩, step304261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304262 : Forces 13 101 13 [1,7,0,3,10,0,11,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304263 : Forces 13 101 13 [1,7,12,3,10,0,11,5,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304264 : Forces 13 101 13 [1,7,0,3,10,12,11,5,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304265 : Forces 13 101 13 [1,7,0,3,10,0,11,5,9,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211678 : Forces 13 101 12 [1,7,0,3,10,0,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step304262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304263⟩, True.intro⟩, True.intro⟩, step304264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211679 : Forces 13 101 12 [1,7,0,3,10,0,0,5,9,11,4,2] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step135164 : Forces 13 101 11 [1,7,0,3,10,0,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step211675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211676⟩, True.intro⟩, True.intro⟩, step211677⟩, step211678⟩, True.intro⟩, True.intro⟩, step211679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211680 : Forces 13 101 12 [1,7,0,3,0,10,0,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211681 : Forces 13 101 12 [1,7,11,3,0,10,0,5,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211682 : Forces 13 101 12 [1,7,0,3,11,10,0,5,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step304266 : Forces 13 101 13 [1,7,0,3,0,10,11,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377486 : Forces 13 101 14 [1,7,12,3,0,10,11,5,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step377487 : Forces 13 101 14 [1,7,12,3,13,10,11,5,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377488 : Forces 13 101 14 [1,7,12,3,0,10,11,5,9,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step304267 : Forces 13 101 13 [1,7,12,3,0,10,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step377486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304268 : Forces 13 101 13 [1,7,0,3,12,10,11,5,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304269 : Forces 13 101 13 [1,7,0,3,0,10,11,5,9,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211683 : Forces 13 101 12 [1,7,0,3,0,10,11,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step304266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304267⟩, True.intro⟩, step304268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211684 : Forces 13 101 12 [1,7,0,3,0,10,0,5,9,11,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step135165 : Forces 13 101 11 [1,7,0,3,0,10,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step211680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211681⟩, True.intro⟩, step211682⟩, True.intro⟩, step211683⟩, True.intro⟩, True.intro⟩, step211684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211685 : Forces 13 101 12 [1,7,0,3,0,0,10,5,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211686 : Forces 13 101 12 [1,7,11,3,0,0,10,5,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211687 : Forces 13 101 12 [1,7,0,3,11,0,10,5,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step304270 : Forces 13 101 13 [1,7,0,3,0,11,10,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304271 : Forces 13 101 13 [1,7,12,3,0,11,10,5,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304272 : Forces 13 101 13 [1,7,0,3,12,11,10,5,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step304273 : Forces 13 101 13 [1,7,0,3,0,11,10,5,9,12,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step211688 : Forces 13 101 12 [1,7,0,3,0,11,10,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step304270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304271⟩, True.intro⟩, step304272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211689 : Forces 13 101 12 [1,7,0,3,0,0,10,5,9,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135166 : Forces 13 101 11 [1,7,0,3,0,0,10,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step211685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211686⟩, True.intro⟩, step211687⟩, step211688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135167 : Forces 13 101 11 [1,7,0,3,0,0,0,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step75282 : Forces 13 101 10 [1,7,0,3,0,0,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step135162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135163⟩, True.intro⟩, step135164⟩, step135165⟩, step135166⟩, True.intro⟩, True.intro⟩, step135167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135168 : Forces 13 101 11 [1,7,0,3,0,0,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step135169 : Forces 13 101 11 [1,7,10,3,0,0,0,5,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step135170 : Forces 13 101 11 [1,7,0,3,10,0,0,5,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step211690 : Forces 13 101 12 [1,7,0,3,0,10,0,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211691 : Forces 13 101 12 [1,7,11,3,0,10,0,5,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step304274 : Forces 13 101 13 [1,7,0,3,11,10,0,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step304275 : Forces 13 101 13 [1,7,12,3,11,10,0,5,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446698 : Forces 13 101 17 [1,7,0,3,11,10,12,5,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446699 : Forces 13 101 17 [1,7,16,3,11,10,12,5,0,9,4,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step446700 : Forces 13 101 17 [1,7,0,3,11,10,12,5,16,9,4,2] [] Required := by
  refine collision 3 7 7 12 36 ?_
  decide +kernel

theorem step438608 : Forces 13 101 16 [1,7,0,3,11,10,12,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step446698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418482 : Forces 13 101 15 [1,7,0,3,11,10,12,5,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step438608
  decide +kernel

theorem step377489 : Forces 13 101 14 [1,7,0,3,11,10,12,5,0,9,4,2] [] Required := by
  refine advance 3 5 ?_ step418482
  decide +kernel

theorem step304276 : Forces 13 101 13 [1,7,0,3,11,10,12,5,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step377489
  decide +kernel

theorem step304277 : Forces 13 101 13 [1,7,0,3,11,10,0,5,12,9,4,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step211692 : Forces 13 101 12 [1,7,0,3,11,10,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step304274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304276⟩, True.intro⟩, step304277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304278 : Forces 13 101 13 [1,7,0,3,0,10,11,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step304279 : Forces 13 101 13 [1,7,12,3,0,10,11,5,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step304280 : Forces 13 101 13 [1,7,0,3,12,10,11,5,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step304281 : Forces 13 101 13 [1,7,0,3,0,10,11,5,12,9,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step211693 : Forces 13 101 12 [1,7,0,3,0,10,11,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step304278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304279⟩, True.intro⟩, step304280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211694 : Forces 13 101 12 [1,7,0,3,0,10,0,5,11,9,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step135171 : Forces 13 101 11 [1,7,0,3,0,10,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step211690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211691⟩, True.intro⟩, step211692⟩, True.intro⟩, step211693⟩, True.intro⟩, step211694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135172 : Forces 13 101 11 [1,7,0,3,0,0,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step135173 : Forces 13 101 11 [1,7,0,3,0,0,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step75283 : Forces 13 101 10 [1,7,0,3,0,0,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step135168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135169⟩, True.intro⟩, step135170⟩, step135171⟩, step135172⟩, True.intro⟩, step135173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35361 : Forces 13 101 9 [1,7,0,3,0,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step75277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75278⟩, True.intro⟩, step75279⟩, step75280⟩, step75281⟩, True.intro⟩, step75282⟩, step75283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15809 : Forces 13 101 8 [1,7,0,3,0,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step35361
  decide +kernel

theorem step35362 : Forces 13 101 9 [1,0,7,3,0,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step35363 : Forces 13 101 9 [1,8,7,3,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step35364 : Forces 13 101 9 [1,0,7,3,8,0,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x32c9894154c8314418820c3162882),(384,p 0x32c989413447314318818c3162882),(385,p 0xcaa4a504cf18c5122082),(384,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step75284 : Forces 13 101 10 [1,0,7,3,0,8,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step75285 : Forces 13 101 10 [1,9,7,3,0,8,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step75286 : Forces 13 101 10 [1,0,7,3,9,8,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step211695 : Forces 13 101 12 [1,0,7,3,0,8,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step211696 : Forces 13 101 12 [1,11,7,3,0,8,9,5,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step211697 : Forces 13 101 12 [1,0,7,3,11,8,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step211698 : Forces 13 101 12 [1,0,7,3,0,8,9,5,11,0,4,2] [] Required := by
  refine priced 9998 [(149,p 0xc98a48c520628e294626414820a31a3082),(597,p 0x3262922d481e314818a3122082),(821,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step211699 : Forces 13 101 12 [1,0,7,3,0,8,9,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step135174 : Forces 13 101 11 [1,0,7,3,0,8,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step211696⟩, True.intro⟩, True.intro⟩, step211697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211698⟩, step211699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75287 : Forces 13 101 10 [1,0,7,3,0,8,9,5,0,0,4,2] [] Required := by
  refine advance 2 4 ?_ step135174
  decide +kernel

theorem step75288 : Forces 13 101 10 [1,0,7,3,0,8,0,5,9,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a41524e622394818a3162882),(384,p 0x19314918a41324e61e394818a3162882),(385,p 0x19314914a41324e61a314814a3122082),(769,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step75289 : Forces 13 101 10 [1,0,7,3,0,8,0,5,0,9,4,2] [] Required := by
  refine priced 10002 [(833,p 0xc96941320e61e314818a3122082),(278,p 0xc94941120e61a314814a3122082),(556,p 0xa92941120e61a314814a3122082),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step35365 : Forces 13 101 9 [1,0,7,3,0,8,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step75284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75285⟩, True.intro⟩, True.intro⟩, step75286⟩, True.intro⟩, step75287⟩, True.intro⟩, step75288⟩, step75289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35366 : Forces 13 101 9 [1,0,7,3,0,0,8,5,0,0,4,2] [] Required := by
  refine priced 10002 [(588,p 0x32c98940c49c9a241481ca3162882),(294,p 0x32a92940949c89a294814a3122082),(589,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step35367 : Forces 13 101 9 [1,0,7,3,0,0,0,5,8,0,4,2] [] Required := by
  refine priced 9998 [(227,p 0x32629231482a9a2394818a3162882),(228,p 0x32629231482699e394818a3162882),(454,p 0x32629231482699e314818a3162882),(227,p 0x32629229482699a314814a3122082),(682,p 0x1118c60a1082)] ?_
  decide +kernel

theorem step35368 : Forces 13 101 9 [1,0,7,3,0,0,0,5,0,8,4,2] [] Required := by
  refine priced 9998 [(271,p 0x193128329a241481ca3162882),(659,p 0x1929282689a314814a3122082),(620,p 0x1525282289a314814a3122082),(78,p 0x44d14a50a1082),(271,p 0x1e318c)] ?_
  decide +kernel

theorem step15810 : Forces 13 101 8 [1,0,7,3,0,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step35362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35363⟩, True.intro⟩, True.intro⟩, step35364⟩, step35365⟩, step35366⟩, True.intro⟩, step35367⟩, step35368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15811 : Forces 13 101 8 [1,0,0,3,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 10003 [(57,p 0x65931283299262883106962882),(227,p 0x65931282e89062883106962882),(511,p 0x65931282689062883106962882),(228,p 0x65931282689062873105962882),(57,p 0x324a5244d18c50a1082),(170,p 0x1ce70a1082)] ?_
  decide +kernel

end Pure13L101
