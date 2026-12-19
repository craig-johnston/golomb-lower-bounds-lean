import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152665 : Forces 13 101 11 [1,7,0,0,0,6,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step233394 : Forces 13 101 12 [1,7,10,0,0,6,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step328378 : Forces 13 101 13 [1,7,10,11,0,6,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step328379 : Forces 13 101 13 [1,7,10,11,12,6,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step428178 : Forces 13 101 15 [1,7,10,11,0,6,9,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428179 : Forces 13 101 15 [1,7,10,11,14,6,9,4,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428180 : Forces 13 101 15 [1,7,10,11,0,6,9,4,12,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step394040 : Forces 13 101 14 [1,7,10,11,0,6,9,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328380 : Forces 13 101 13 [1,7,10,11,0,6,9,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step394040
  decide +kernel

theorem step328381 : Forces 13 101 13 [1,7,10,11,0,6,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233395 : Forces 13 101 12 [1,7,10,11,0,6,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328380⟩, step328381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233396 : Forces 13 101 12 [1,7,10,0,11,6,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step233397 : Forces 13 101 12 [1,7,10,0,0,6,9,4,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step233398 : Forces 13 101 12 [1,7,10,0,0,6,9,4,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step152666 : Forces 13 101 11 [1,7,10,0,0,6,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233395⟩, step233396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233397⟩, step233398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233399 : Forces 13 101 12 [1,7,0,10,0,6,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step233400 : Forces 13 101 12 [1,7,11,10,0,6,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step328382 : Forces 13 101 13 [1,7,0,10,11,6,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328383 : Forces 13 101 13 [1,7,12,10,11,6,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step428181 : Forces 13 101 15 [1,7,0,10,11,6,9,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428182 : Forces 13 101 15 [1,7,14,10,11,6,9,4,12,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step428183 : Forces 13 101 15 [1,7,0,10,11,6,9,4,12,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step394041 : Forces 13 101 14 [1,7,0,10,11,6,9,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328384 : Forces 13 101 13 [1,7,0,10,11,6,9,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step394041
  decide +kernel

theorem step328385 : Forces 13 101 13 [1,7,0,10,11,6,9,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233401 : Forces 13 101 12 [1,7,0,10,11,6,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328384⟩, step328385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233402 : Forces 13 101 12 [1,7,0,10,0,6,9,4,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step328386 : Forces 13 101 13 [1,7,0,10,0,6,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step328387 : Forces 13 101 13 [1,7,12,10,0,6,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step328388 : Forces 13 101 13 [1,7,0,10,12,6,9,4,0,11,3,2] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step328389 : Forces 13 101 13 [1,7,0,10,0,6,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233403 : Forces 13 101 12 [1,7,0,10,0,6,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328387⟩, True.intro⟩, step328388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152667 : Forces 13 101 11 [1,7,0,10,0,6,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233400⟩, True.intro⟩, step233401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233402⟩, step233403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233404 : Forces 13 101 12 [1,7,0,0,10,6,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step233405 : Forces 13 101 12 [1,7,11,0,10,6,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step328390 : Forces 13 101 13 [1,7,0,11,10,6,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328391 : Forces 13 101 13 [1,7,12,11,10,6,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step328392 : Forces 13 101 13 [1,7,0,11,10,6,9,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step328393 : Forces 13 101 13 [1,7,0,11,10,6,9,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step233406 : Forces 13 101 12 [1,7,0,11,10,6,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328392⟩, step328393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233407 : Forces 13 101 12 [1,7,0,0,10,6,9,4,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step233408 : Forces 13 101 12 [1,7,0,0,10,6,9,4,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152668 : Forces 13 101 11 [1,7,0,0,10,6,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233405⟩, step233406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233407⟩, step233408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233409 : Forces 13 101 12 [1,7,0,0,0,6,9,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step233410 : Forces 13 101 12 [1,7,11,0,0,6,9,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step328394 : Forces 13 101 13 [1,7,0,11,0,6,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step328395 : Forces 13 101 13 [1,7,12,11,0,6,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step328396 : Forces 13 101 13 [1,7,0,11,12,6,9,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step328397 : Forces 13 101 13 [1,7,0,11,0,6,9,4,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step233411 : Forces 13 101 12 [1,7,0,11,0,6,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328395⟩, True.intro⟩, step328396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328398 : Forces 13 101 13 [1,7,0,0,11,6,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step328399 : Forces 13 101 13 [1,7,12,0,11,6,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step328400 : Forces 13 101 13 [1,7,0,12,11,6,9,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step328401 : Forces 13 101 13 [1,7,0,0,11,6,9,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233412 : Forces 13 101 12 [1,7,0,0,11,6,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328399⟩, step328400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233413 : Forces 13 101 12 [1,7,0,0,0,6,9,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152669 : Forces 13 101 11 [1,7,0,0,0,6,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233410⟩, step233411⟩, step233412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152670 : Forces 13 101 11 [1,7,0,0,0,6,9,4,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step89756 : Forces 13 101 10 [1,7,0,0,0,6,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152666⟩, step152667⟩, step152668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152669⟩, step152670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152671 : Forces 13 101 11 [1,7,0,0,0,6,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step233414 : Forces 13 101 12 [1,7,10,0,0,6,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step328402 : Forces 13 101 13 [1,7,10,11,0,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328403 : Forces 13 101 13 [1,7,10,11,12,6,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328404 : Forces 13 101 13 [1,7,10,11,0,6,12,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step328405 : Forces 13 101 13 [1,7,10,11,0,6,0,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233415 : Forces 13 101 12 [1,7,10,11,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328403⟩, True.intro⟩, step328404⟩, True.intro⟩, True.intro⟩, step328405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233416 : Forces 13 101 12 [1,7,10,0,11,6,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step233417 : Forces 13 101 12 [1,7,10,0,0,6,11,4,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step233418 : Forces 13 101 12 [1,7,10,0,0,6,0,4,9,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step152672 : Forces 13 101 11 [1,7,10,0,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233415⟩, step233416⟩, True.intro⟩, step233417⟩, True.intro⟩, True.intro⟩, step233418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233419 : Forces 13 101 12 [1,7,0,10,0,6,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step328406 : Forces 13 101 13 [1,7,11,10,0,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328407 : Forces 13 101 13 [1,7,11,10,12,6,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328408 : Forces 13 101 13 [1,7,11,10,0,6,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328409 : Forces 13 101 13 [1,7,11,10,0,6,0,4,9,12,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step233420 : Forces 13 101 12 [1,7,11,10,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328407⟩, True.intro⟩, step328408⟩, True.intro⟩, True.intro⟩, step328409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328410 : Forces 13 101 13 [1,7,0,10,11,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428184 : Forces 13 101 15 [1,7,12,10,11,6,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428185 : Forces 13 101 15 [1,7,12,10,11,6,14,4,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428186 : Forces 13 101 15 [1,7,12,10,11,6,0,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step394042 : Forces 13 101 14 [1,7,12,10,11,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428185⟩, True.intro⟩, True.intro⟩, step428186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328411 : Forces 13 101 13 [1,7,12,10,11,6,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394042
  decide +kernel

theorem step428187 : Forces 13 101 15 [1,7,0,10,11,6,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428188 : Forces 13 101 15 [1,7,14,10,11,6,12,4,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step428189 : Forces 13 101 15 [1,7,0,10,11,6,12,4,9,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step394043 : Forces 13 101 14 [1,7,0,10,11,6,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328412 : Forces 13 101 13 [1,7,0,10,11,6,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394043
  decide +kernel

theorem step328413 : Forces 13 101 13 [1,7,0,10,11,6,0,4,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233421 : Forces 13 101 12 [1,7,0,10,11,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328412⟩, True.intro⟩, True.intro⟩, step328413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328414 : Forces 13 101 13 [1,7,0,10,0,6,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step328415 : Forces 13 101 13 [1,7,12,10,0,6,11,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step428190 : Forces 13 101 15 [1,7,0,10,12,6,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428191 : Forces 13 101 15 [1,7,14,10,12,6,11,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step428192 : Forces 13 101 15 [1,7,0,10,12,6,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step394044 : Forces 13 101 14 [1,7,0,10,12,6,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328416 : Forces 13 101 13 [1,7,0,10,12,6,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394044
  decide +kernel

theorem step328417 : Forces 13 101 13 [1,7,0,10,0,6,11,4,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233422 : Forces 13 101 12 [1,7,0,10,0,6,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328415⟩, True.intro⟩, step328416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233423 : Forces 13 101 12 [1,7,0,10,0,6,0,4,9,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step152673 : Forces 13 101 11 [1,7,0,10,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233420⟩, True.intro⟩, step233421⟩, True.intro⟩, step233422⟩, True.intro⟩, True.intro⟩, step233423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233424 : Forces 13 101 12 [1,7,0,0,10,6,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step328418 : Forces 13 101 13 [1,7,11,0,10,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428193 : Forces 13 101 15 [1,7,11,12,10,6,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428194 : Forces 13 101 15 [1,7,11,12,10,6,14,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step428195 : Forces 13 101 15 [1,7,11,12,10,6,0,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step394045 : Forces 13 101 14 [1,7,11,12,10,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428194⟩, True.intro⟩, True.intro⟩, step428195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328419 : Forces 13 101 13 [1,7,11,12,10,6,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394045
  decide +kernel

theorem step328420 : Forces 13 101 13 [1,7,11,0,10,6,12,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328421 : Forces 13 101 13 [1,7,11,0,10,6,0,4,9,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x990730739468841842082102)] ?_
  decide +kernel

theorem step233425 : Forces 13 101 12 [1,7,11,0,10,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328419⟩, True.intro⟩, True.intro⟩, step328420⟩, True.intro⟩, True.intro⟩, step328421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328422 : Forces 13 101 13 [1,7,0,11,10,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428196 : Forces 13 101 15 [1,7,12,11,10,6,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428197 : Forces 13 101 15 [1,7,12,11,10,6,14,4,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428198 : Forces 13 101 15 [1,7,12,11,10,6,0,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step394046 : Forces 13 101 14 [1,7,12,11,10,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428197⟩, True.intro⟩, True.intro⟩, step428198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328423 : Forces 13 101 13 [1,7,12,11,10,6,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394046
  decide +kernel

theorem step328424 : Forces 13 101 13 [1,7,0,11,10,6,12,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328425 : Forces 13 101 13 [1,7,0,11,10,6,0,4,9,12,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step233426 : Forces 13 101 12 [1,7,0,11,10,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328424⟩, True.intro⟩, True.intro⟩, step328425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328426 : Forces 13 101 13 [1,7,0,0,10,6,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step428199 : Forces 13 101 15 [1,7,12,0,10,6,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428200 : Forces 13 101 15 [1,7,12,14,10,6,11,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step428201 : Forces 13 101 15 [1,7,12,0,10,6,11,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step394047 : Forces 13 101 14 [1,7,12,0,10,6,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328427 : Forces 13 101 13 [1,7,12,0,10,6,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394047
  decide +kernel

theorem step428202 : Forces 13 101 15 [1,7,0,12,10,6,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428203 : Forces 13 101 15 [1,7,14,12,10,6,11,4,9,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step428204 : Forces 13 101 15 [1,7,0,12,10,6,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step394048 : Forces 13 101 14 [1,7,0,12,10,6,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328428 : Forces 13 101 13 [1,7,0,12,10,6,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394048
  decide +kernel

theorem step328429 : Forces 13 101 13 [1,7,0,0,10,6,11,4,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233427 : Forces 13 101 12 [1,7,0,0,10,6,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328427⟩, step328428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233428 : Forces 13 101 12 [1,7,0,0,10,6,0,4,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152674 : Forces 13 101 11 [1,7,0,0,10,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233425⟩, step233426⟩, True.intro⟩, True.intro⟩, step233427⟩, True.intro⟩, True.intro⟩, step233428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233429 : Forces 13 101 12 [1,7,0,0,0,6,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step328430 : Forces 13 101 13 [1,7,11,0,0,6,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step328431 : Forces 13 101 13 [1,7,11,12,0,6,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step328432 : Forces 13 101 13 [1,7,11,0,12,6,10,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328433 : Forces 13 101 13 [1,7,11,0,0,6,10,4,9,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2278a41852082902),(1,p 0x1e68841842082102),(1,p 0x1a2908)] ?_
  decide +kernel

theorem step233430 : Forces 13 101 12 [1,7,11,0,0,6,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328431⟩, step328432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328434 : Forces 13 101 13 [1,7,0,11,0,6,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step328435 : Forces 13 101 13 [1,7,12,11,0,6,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step328436 : Forces 13 101 13 [1,7,0,11,12,6,10,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step328437 : Forces 13 101 13 [1,7,0,11,0,6,10,4,9,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step233431 : Forces 13 101 12 [1,7,0,11,0,6,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328435⟩, True.intro⟩, step328436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328438 : Forces 13 101 13 [1,7,0,0,11,6,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step328439 : Forces 13 101 13 [1,7,12,0,11,6,10,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step328440 : Forces 13 101 13 [1,7,0,12,11,6,10,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step328441 : Forces 13 101 13 [1,7,0,0,11,6,10,4,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233432 : Forces 13 101 12 [1,7,0,0,11,6,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328439⟩, step328440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233433 : Forces 13 101 12 [1,7,0,0,0,6,10,4,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step152675 : Forces 13 101 11 [1,7,0,0,0,6,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233430⟩, step233431⟩, step233432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152676 : Forces 13 101 11 [1,7,0,0,0,6,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89757 : Forces 13 101 10 [1,7,0,0,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152672⟩, step152673⟩, step152674⟩, True.intro⟩, step152675⟩, True.intro⟩, True.intro⟩, step152676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152677 : Forces 13 101 11 [1,7,0,0,0,6,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step233434 : Forces 13 101 12 [1,7,10,0,0,6,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step394049 : Forces 13 101 14 [1,7,10,11,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step442946 : Forces 13 101 16 [1,7,10,11,13,6,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442947 : Forces 13 101 16 [1,7,10,11,13,6,15,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442948 : Forces 13 101 16 [1,7,10,11,13,6,0,4,15,9,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step428205 : Forces 13 101 15 [1,7,10,11,13,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442947⟩, True.intro⟩, step442948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394050 : Forces 13 101 14 [1,7,10,11,13,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428205
  decide +kernel

theorem step394051 : Forces 13 101 14 [1,7,10,11,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step394052 : Forces 13 101 14 [1,7,10,11,0,6,0,4,13,9,3,2] [] Required := by
  refine collision 0 4 7 11 29 ?_
  decide +kernel

theorem step328442 : Forces 13 101 13 [1,7,10,11,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394050⟩, True.intro⟩, step394051⟩, True.intro⟩, step394052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233435 : Forces 13 101 12 [1,7,10,11,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328442
  decide +kernel

theorem step233436 : Forces 13 101 12 [1,7,10,0,11,6,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step233437 : Forces 13 101 12 [1,7,10,0,0,6,11,4,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step233438 : Forces 13 101 12 [1,7,10,0,0,6,0,4,11,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step152678 : Forces 13 101 11 [1,7,10,0,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233435⟩, step233436⟩, True.intro⟩, step233437⟩, True.intro⟩, step233438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233439 : Forces 13 101 12 [1,7,0,10,0,6,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step394053 : Forces 13 101 14 [1,7,11,10,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step394054 : Forces 13 101 14 [1,7,11,10,13,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step394055 : Forces 13 101 14 [1,7,11,10,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394056 : Forces 13 101 14 [1,7,11,10,0,6,0,4,13,9,3,2] [] Required := by
  refine collision 0 4 7 11 29 ?_
  decide +kernel

theorem step328443 : Forces 13 101 13 [1,7,11,10,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394054⟩, True.intro⟩, step394055⟩, True.intro⟩, step394056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233440 : Forces 13 101 12 [1,7,11,10,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328443
  decide +kernel

theorem step394057 : Forces 13 101 14 [1,7,0,10,11,6,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step394058 : Forces 13 101 14 [1,7,13,10,11,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step394059 : Forces 13 101 14 [1,7,0,10,11,6,13,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step394060 : Forces 13 101 14 [1,7,0,10,11,6,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step328444 : Forces 13 101 13 [1,7,0,10,11,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394059⟩, True.intro⟩, step394060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233441 : Forces 13 101 12 [1,7,0,10,11,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328444
  decide +kernel

theorem step394061 : Forces 13 101 14 [1,7,0,10,0,6,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step394062 : Forces 13 101 14 [1,7,13,10,0,6,11,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step448849 : Forces 13 101 17 [1,7,0,10,13,6,11,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448850 : Forces 13 101 17 [1,7,16,10,13,6,11,4,0,9,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step448851 : Forces 13 101 17 [1,7,0,10,13,6,11,4,16,9,3,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step442949 : Forces 13 101 16 [1,7,0,10,13,6,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428206 : Forces 13 101 15 [1,7,0,10,13,6,11,4,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442949
  decide +kernel

theorem step394063 : Forces 13 101 14 [1,7,0,10,13,6,11,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428206
  decide +kernel

theorem step394064 : Forces 13 101 14 [1,7,0,10,0,6,11,4,13,9,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step328445 : Forces 13 101 13 [1,7,0,10,0,6,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394062⟩, True.intro⟩, step394063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233442 : Forces 13 101 12 [1,7,0,10,0,6,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328445
  decide +kernel

theorem step233443 : Forces 13 101 12 [1,7,0,10,0,6,0,4,11,9,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e314824418820c2),(3333,p 0xe738529418c6),(1112,p 0x294a)] ?_
  decide +kernel

theorem step152679 : Forces 13 101 11 [1,7,0,10,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233440⟩, True.intro⟩, step233441⟩, True.intro⟩, step233442⟩, True.intro⟩, step233443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233444 : Forces 13 101 12 [1,7,0,0,10,6,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step394065 : Forces 13 101 14 [1,7,11,0,10,6,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442950 : Forces 13 101 16 [1,7,11,13,10,6,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442951 : Forces 13 101 16 [1,7,11,13,10,6,15,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step442952 : Forces 13 101 16 [1,7,11,13,10,6,0,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step428207 : Forces 13 101 15 [1,7,11,13,10,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442951⟩, True.intro⟩, step442952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394066 : Forces 13 101 14 [1,7,11,13,10,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428207
  decide +kernel

theorem step394067 : Forces 13 101 14 [1,7,11,0,10,6,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394068 : Forces 13 101 14 [1,7,11,0,10,6,0,4,13,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step328446 : Forces 13 101 13 [1,7,11,0,10,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394066⟩, True.intro⟩, True.intro⟩, step394067⟩, True.intro⟩, step394068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233445 : Forces 13 101 12 [1,7,11,0,10,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328446
  decide +kernel

theorem step394069 : Forces 13 101 14 [1,7,0,11,10,6,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step394070 : Forces 13 101 14 [1,7,13,11,10,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step442953 : Forces 13 101 16 [1,7,0,11,10,6,13,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442954 : Forces 13 101 16 [1,7,15,11,10,6,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step442955 : Forces 13 101 16 [1,7,0,11,10,6,13,4,15,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step428208 : Forces 13 101 15 [1,7,0,11,10,6,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394071 : Forces 13 101 14 [1,7,0,11,10,6,13,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428208
  decide +kernel

theorem step394072 : Forces 13 101 14 [1,7,0,11,10,6,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step328447 : Forces 13 101 13 [1,7,0,11,10,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394071⟩, True.intro⟩, step394072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233446 : Forces 13 101 12 [1,7,0,11,10,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328447
  decide +kernel

theorem step233447 : Forces 13 101 12 [1,7,0,0,10,6,11,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step233448 : Forces 13 101 12 [1,7,0,0,10,6,0,4,11,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step152680 : Forces 13 101 11 [1,7,0,0,10,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233445⟩, step233446⟩, True.intro⟩, True.intro⟩, step233447⟩, True.intro⟩, step233448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152681 : Forces 13 101 11 [1,7,0,0,0,6,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152682 : Forces 13 101 11 [1,7,0,0,0,6,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89758 : Forces 13 101 10 [1,7,0,0,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152678⟩, step152679⟩, step152680⟩, True.intro⟩, step152681⟩, True.intro⟩, step152682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
