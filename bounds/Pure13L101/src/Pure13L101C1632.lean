import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42700 : Forces 13 101 9 [1,0,0,0,7,4,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step150865 : Forces 13 101 11 [1,8,0,0,7,4,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step324484 : Forces 13 101 13 [1,8,10,0,7,4,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step324485 : Forces 13 101 13 [1,8,10,12,7,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step324486 : Forces 13 101 13 [1,8,10,0,7,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step324487 : Forces 13 101 13 [1,8,10,0,7,4,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step391397 : Forces 13 101 14 [1,8,10,0,7,4,0,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step426650 : Forces 13 101 15 [1,8,10,13,7,4,0,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step426651 : Forces 13 101 15 [1,8,10,13,7,4,14,6,0,12,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step426652 : Forces 13 101 15 [1,8,10,13,7,4,0,6,14,12,3,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step391398 : Forces 13 101 14 [1,8,10,13,7,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step426650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426651⟩, True.intro⟩, step426652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391399 : Forces 13 101 14 [1,8,10,0,7,4,13,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step391400 : Forces 13 101 14 [1,8,10,0,7,4,0,6,13,12,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step324488 : Forces 13 101 13 [1,8,10,0,7,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step391397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391398⟩, True.intro⟩, True.intro⟩, step391399⟩, True.intro⟩, step391400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230441 : Forces 13 101 12 [1,8,10,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324485⟩, True.intro⟩, True.intro⟩, step324486⟩, True.intro⟩, step324487⟩, step324488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150866 : Forces 13 101 11 [1,8,10,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230441
  decide +kernel

theorem step324489 : Forces 13 101 13 [1,8,0,10,7,4,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step324490 : Forces 13 101 13 [1,8,12,10,7,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step391401 : Forces 13 101 14 [1,8,0,10,7,4,12,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391402 : Forces 13 101 14 [1,8,13,10,7,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step391403 : Forces 13 101 14 [1,8,0,10,7,4,12,6,13,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step391404 : Forces 13 101 14 [1,8,0,10,7,4,12,6,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324491 : Forces 13 101 13 [1,8,0,10,7,4,12,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step391401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391403⟩, step391404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391405 : Forces 13 101 14 [1,8,0,10,7,4,0,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step391406 : Forces 13 101 14 [1,8,13,10,7,4,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step391407 : Forces 13 101 14 [1,8,0,10,7,4,13,6,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step391408 : Forces 13 101 14 [1,8,0,10,7,4,0,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324492 : Forces 13 101 13 [1,8,0,10,7,4,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step391405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391407⟩, True.intro⟩, True.intro⟩, step391408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324493 : Forces 13 101 13 [1,8,0,10,7,4,0,6,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230442 : Forces 13 101 12 [1,8,0,10,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324491⟩, True.intro⟩, step324492⟩, step324493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150867 : Forces 13 101 11 [1,8,0,10,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230442
  decide +kernel

theorem step324494 : Forces 13 101 13 [1,8,0,0,7,4,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step324495 : Forces 13 101 13 [1,8,12,0,7,4,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step324496 : Forces 13 101 13 [1,8,0,12,7,4,10,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391409 : Forces 13 101 14 [1,8,0,0,7,4,10,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391410 : Forces 13 101 14 [1,8,13,0,7,4,10,6,12,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step391411 : Forces 13 101 14 [1,8,0,13,7,4,10,6,12,0,3,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step391412 : Forces 13 101 14 [1,8,0,0,7,4,10,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324497 : Forces 13 101 13 [1,8,0,0,7,4,10,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step391409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391410⟩, step391411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324498 : Forces 13 101 13 [1,8,0,0,7,4,10,6,0,12,3,2] [] Required := by
  refine priced 8 [(1,p 0xa92940b1c318818c2),(1,p 0x14948b1c318818c2),(1,p 0x29291618c6),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step230443 : Forces 13 101 12 [1,8,0,0,7,4,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324495⟩, step324496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324497⟩, step324498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150868 : Forces 13 101 11 [1,8,0,0,7,4,10,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230443
  decide +kernel

theorem step324499 : Forces 13 101 13 [1,8,0,0,7,4,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step391413 : Forces 13 101 14 [1,8,12,0,7,4,0,6,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391414 : Forces 13 101 14 [1,8,12,13,7,4,0,6,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step426653 : Forces 13 101 15 [1,8,12,0,7,4,13,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426654 : Forces 13 101 15 [1,8,12,14,7,4,13,6,10,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step426655 : Forces 13 101 15 [1,8,12,0,7,4,13,6,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391415 : Forces 13 101 14 [1,8,12,0,7,4,13,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step426653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391416 : Forces 13 101 14 [1,8,12,0,7,4,0,6,10,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step324500 : Forces 13 101 13 [1,8,12,0,7,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step391413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391414⟩, True.intro⟩, True.intro⟩, step391415⟩, True.intro⟩, True.intro⟩, step391416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391417 : Forces 13 101 14 [1,8,0,12,7,4,0,6,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step426656 : Forces 13 101 15 [1,8,13,12,7,4,0,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426657 : Forces 13 101 15 [1,8,13,12,7,4,14,6,10,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step426658 : Forces 13 101 15 [1,8,13,12,7,4,0,6,10,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391418 : Forces 13 101 14 [1,8,13,12,7,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step426656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426657⟩, True.intro⟩, True.intro⟩, step426658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391419 : Forces 13 101 14 [1,8,0,12,7,4,13,6,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step391420 : Forces 13 101 14 [1,8,0,12,7,4,0,6,10,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step324501 : Forces 13 101 13 [1,8,0,12,7,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step391417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391419⟩, True.intro⟩, True.intro⟩, step391420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324502 : Forces 13 101 13 [1,8,0,0,7,4,12,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step391421 : Forces 13 101 14 [1,8,0,0,7,4,0,6,10,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step391422 : Forces 13 101 14 [1,8,13,0,7,4,0,6,10,12,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step426659 : Forces 13 101 15 [1,8,0,13,7,4,0,6,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426660 : Forces 13 101 15 [1,8,14,13,7,4,0,6,10,12,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step426661 : Forces 13 101 15 [1,8,0,13,7,4,14,6,10,12,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step391423 : Forces 13 101 14 [1,8,0,13,7,4,0,6,10,12,3,2] [] Required := by
  refine splitGap ?_ step426659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391424 : Forces 13 101 14 [1,8,0,0,7,4,13,6,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step324503 : Forces 13 101 13 [1,8,0,0,7,4,0,6,10,12,3,2] [] Required := by
  refine splitGap ?_ step391421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391422⟩, step391423⟩, True.intro⟩, True.intro⟩, step391424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230444 : Forces 13 101 12 [1,8,0,0,7,4,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324500⟩, step324501⟩, True.intro⟩, True.intro⟩, step324502⟩, True.intro⟩, True.intro⟩, step324503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150869 : Forces 13 101 11 [1,8,0,0,7,4,0,6,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230444
  decide +kernel

theorem step324504 : Forces 13 101 13 [1,8,0,0,7,4,0,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step426662 : Forces 13 101 15 [1,8,12,0,7,4,0,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step426663 : Forces 13 101 15 [1,8,12,14,7,4,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step426664 : Forces 13 101 15 [1,8,12,0,7,4,14,6,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step426665 : Forces 13 101 15 [1,8,12,0,7,4,0,6,14,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step391425 : Forces 13 101 14 [1,8,12,0,7,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step426662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426663⟩, True.intro⟩, True.intro⟩, step426664⟩, True.intro⟩, step426665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324505 : Forces 13 101 13 [1,8,12,0,7,4,0,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step391425
  decide +kernel

theorem step426666 : Forces 13 101 15 [1,8,0,12,7,4,0,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step426667 : Forces 13 101 15 [1,8,14,12,7,4,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step448664 : Forces 13 101 17 [1,8,0,12,7,4,14,6,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448665 : Forces 13 101 17 [1,8,16,12,7,4,14,6,0,10,3,2] [] Required := by
  refine collision 1 3 5 8 24 ?_
  decide +kernel

theorem step448666 : Forces 13 101 17 [1,8,0,12,7,4,14,6,16,10,3,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step442364 : Forces 13 101 16 [1,8,0,12,7,4,14,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step448664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426668 : Forces 13 101 15 [1,8,0,12,7,4,14,6,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442364
  decide +kernel

theorem step448667 : Forces 13 101 17 [1,8,0,12,7,4,0,6,14,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step448668 : Forces 13 101 17 [1,8,16,12,7,4,0,6,14,10,3,2] [] Required := by
  refine collision 1 3 8 10 24 ?_
  decide +kernel

theorem step448669 : Forces 13 101 17 [1,8,0,12,7,4,16,6,14,10,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step442365 : Forces 13 101 16 [1,8,0,12,7,4,0,6,14,10,3,2] [] Required := by
  refine splitGap ?_ step448667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426669 : Forces 13 101 15 [1,8,0,12,7,4,0,6,14,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442365
  decide +kernel

theorem step391426 : Forces 13 101 14 [1,8,0,12,7,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step426666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426668⟩, True.intro⟩, step426669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324506 : Forces 13 101 13 [1,8,0,12,7,4,0,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step391426
  decide +kernel

theorem step324507 : Forces 13 101 13 [1,8,0,0,7,4,12,6,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step426670 : Forces 13 101 15 [1,8,0,0,7,4,0,6,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step426671 : Forces 13 101 15 [1,8,14,0,7,4,0,6,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step426672 : Forces 13 101 15 [1,8,0,14,7,4,0,6,12,10,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step426673 : Forces 13 101 15 [1,8,0,0,7,4,14,6,12,10,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step391427 : Forces 13 101 14 [1,8,0,0,7,4,0,6,12,10,3,2] [] Required := by
  refine splitGap ?_ step426670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426671⟩, step426672⟩, True.intro⟩, True.intro⟩, step426673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324508 : Forces 13 101 13 [1,8,0,0,7,4,0,6,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step391427
  decide +kernel

theorem step230445 : Forces 13 101 12 [1,8,0,0,7,4,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step324504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324505⟩, step324506⟩, True.intro⟩, True.intro⟩, step324507⟩, True.intro⟩, step324508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150870 : Forces 13 101 11 [1,8,0,0,7,4,0,6,0,10,3,2] [] Required := by
  refine advance 4 6 ?_ step230445
  decide +kernel

theorem step88540 : Forces 13 101 10 [1,8,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150866⟩, step150867⟩, True.intro⟩, True.intro⟩, step150868⟩, True.intro⟩, step150869⟩, step150870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42701 : Forces 13 101 9 [1,8,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88540
  decide +kernel

theorem step88541 : Forces 13 101 10 [1,0,8,0,7,4,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step324509 : Forces 13 101 13 [1,9,8,0,7,4,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step324510 : Forces 13 101 13 [1,9,8,12,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1964b4a0990730839439c8)] ?_
  decide +kernel

theorem step324511 : Forces 13 101 13 [1,9,8,0,7,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step324512 : Forces 13 101 13 [1,9,8,0,7,4,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324513 : Forces 13 101 13 [1,9,8,0,7,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230446 : Forces 13 101 12 [1,9,8,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324510⟩, True.intro⟩, True.intro⟩, step324511⟩, True.intro⟩, step324512⟩, step324513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150871 : Forces 13 101 11 [1,9,8,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230446
  decide +kernel

theorem step88542 : Forces 13 101 10 [1,9,8,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150871
  decide +kernel

theorem step88543 : Forces 13 101 10 [1,0,8,9,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88544 : Forces 13 101 10 [1,0,8,0,7,4,9,6,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step150872 : Forces 13 101 11 [1,0,8,0,7,4,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step150873 : Forces 13 101 11 [1,10,8,0,7,4,0,6,9,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step150874 : Forces 13 101 11 [1,0,8,10,7,4,0,6,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step150875 : Forces 13 101 11 [1,0,8,0,7,4,10,6,9,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150876 : Forces 13 101 11 [1,0,8,0,7,4,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88545 : Forces 13 101 10 [1,0,8,0,7,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step150872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150873⟩, True.intro⟩, step150874⟩, True.intro⟩, True.intro⟩, step150875⟩, True.intro⟩, True.intro⟩, step150876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150877 : Forces 13 101 11 [1,0,8,0,7,4,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step150878 : Forces 13 101 11 [1,10,8,0,7,4,0,6,0,9,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step150879 : Forces 13 101 11 [1,0,8,10,7,4,0,6,0,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step150880 : Forces 13 101 11 [1,0,8,0,7,4,10,6,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150881 : Forces 13 101 11 [1,0,8,0,7,4,0,6,10,9,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step88546 : Forces 13 101 10 [1,0,8,0,7,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step150877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150878⟩, True.intro⟩, step150879⟩, True.intro⟩, True.intro⟩, step150880⟩, True.intro⟩, step150881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42702 : Forces 13 101 9 [1,0,8,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88542⟩, True.intro⟩, step88543⟩, True.intro⟩, True.intro⟩, step88544⟩, True.intro⟩, step88545⟩, step88546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42703 : Forces 13 101 9 [1,0,0,8,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step42704 : Forces 13 101 9 [1,0,0,0,7,4,8,6,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step88547 : Forces 13 101 10 [1,0,0,0,7,4,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step324514 : Forces 13 101 13 [1,9,0,0,7,4,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step391428 : Forces 13 101 14 [1,9,12,0,7,4,0,6,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step442366 : Forces 13 101 16 [1,9,12,13,7,4,0,6,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442367 : Forces 13 101 16 [1,9,12,13,7,4,15,6,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step442368 : Forces 13 101 16 [1,9,12,13,7,4,0,6,8,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step426674 : Forces 13 101 15 [1,9,12,13,7,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step442366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442367⟩, True.intro⟩, True.intro⟩, step442368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391429 : Forces 13 101 14 [1,9,12,13,7,4,0,6,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step426674
  decide +kernel

theorem step391430 : Forces 13 101 14 [1,9,12,0,7,4,13,6,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step391431 : Forces 13 101 14 [1,9,12,0,7,4,0,6,8,13,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step324515 : Forces 13 101 13 [1,9,12,0,7,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step391428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391429⟩, True.intro⟩, True.intro⟩, step391430⟩, True.intro⟩, True.intro⟩, step391431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324516 : Forces 13 101 13 [1,9,0,12,7,4,0,6,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step324517 : Forces 13 101 13 [1,9,0,0,7,4,12,6,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step324518 : Forces 13 101 13 [1,9,0,0,7,4,0,6,8,12,3,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step230447 : Forces 13 101 12 [1,9,0,0,7,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324515⟩, step324516⟩, True.intro⟩, True.intro⟩, step324517⟩, True.intro⟩, True.intro⟩, step324518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150882 : Forces 13 101 11 [1,9,0,0,7,4,0,6,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step230447
  decide +kernel

theorem step88548 : Forces 13 101 10 [1,9,0,0,7,4,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150882
  decide +kernel

theorem step88549 : Forces 13 101 10 [1,0,9,0,7,4,0,6,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step88550 : Forces 13 101 10 [1,0,0,9,7,4,0,6,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88551 : Forces 13 101 10 [1,0,0,0,7,4,9,6,8,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88552 : Forces 13 101 10 [1,0,0,0,7,4,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42705 : Forces 13 101 9 [1,0,0,0,7,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step88547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88548⟩, step88549⟩, step88550⟩, True.intro⟩, True.intro⟩, step88551⟩, True.intro⟩, True.intro⟩, step88552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42706 : Forces 13 101 9 [1,0,0,0,7,4,0,6,0,8,3,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step19224 : Forces 13 101 8 [1,0,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42701⟩, step42702⟩, step42703⟩, True.intro⟩, True.intro⟩, step42704⟩, True.intro⟩, step42705⟩, step42706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42707 : Forces 13 101 9 [1,0,0,0,0,4,7,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step150883 : Forces 13 101 11 [1,8,0,0,0,4,7,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step150884 : Forces 13 101 11 [1,8,10,0,0,4,7,6,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step324519 : Forces 13 101 13 [1,8,0,10,0,4,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step426675 : Forces 13 101 15 [1,8,12,10,0,4,7,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step426676 : Forces 13 101 15 [1,8,12,10,14,4,7,6,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step426677 : Forces 13 101 15 [1,8,12,10,0,4,7,6,14,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426678 : Forces 13 101 15 [1,8,12,10,0,4,7,6,0,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step391432 : Forces 13 101 14 [1,8,12,10,0,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step426675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426677⟩, step426678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324520 : Forces 13 101 13 [1,8,12,10,0,4,7,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391432
  decide +kernel

theorem step426679 : Forces 13 101 15 [1,8,0,10,12,4,7,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step426680 : Forces 13 101 15 [1,8,14,10,12,4,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step426681 : Forces 13 101 15 [1,8,0,10,12,4,7,6,14,0,3,2] [] Required := by
  refine priced 10005 [(444,p 0x19314918a40c51c628c44718838c2),(223,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step426682 : Forces 13 101 15 [1,8,0,10,12,4,7,6,0,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step391433 : Forces 13 101 14 [1,8,0,10,12,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step426679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426681⟩, step426682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324521 : Forces 13 101 13 [1,8,0,10,12,4,7,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391433
  decide +kernel

theorem step426683 : Forces 13 101 15 [1,8,0,10,0,4,7,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step442369 : Forces 13 101 16 [1,8,14,10,0,4,7,6,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442370 : Forces 13 101 16 [1,8,14,10,15,4,7,6,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step442371 : Forces 13 101 16 [1,8,14,10,0,4,7,6,12,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step426684 : Forces 13 101 15 [1,8,14,10,0,4,7,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step442369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426685 : Forces 13 101 15 [1,8,0,10,14,4,7,6,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step426686 : Forces 13 101 15 [1,8,0,10,0,4,7,6,12,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step391434 : Forces 13 101 14 [1,8,0,10,0,4,7,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step426683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426684⟩, True.intro⟩, step426685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324522 : Forces 13 101 13 [1,8,0,10,0,4,7,6,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391434
  decide +kernel

theorem step324523 : Forces 13 101 13 [1,8,0,10,0,4,7,6,0,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step230448 : Forces 13 101 12 [1,8,0,10,0,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324520⟩, True.intro⟩, step324521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324522⟩, step324523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150885 : Forces 13 101 11 [1,8,0,10,0,4,7,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230448
  decide +kernel

theorem step150886 : Forces 13 101 11 [1,8,0,0,10,4,7,6,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e312618929344718838c2),(5,p 0x32992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step324524 : Forces 13 101 13 [1,8,0,0,0,4,7,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324525 : Forces 13 101 13 [1,8,12,0,0,4,7,6,10,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x314a1a2108),(1667,p 0x1a2108),(5000,p 0x2108)] ?_
  decide +kernel

theorem step324526 : Forces 13 101 13 [1,8,0,12,0,4,7,6,10,0,3,2] [] Required := by
  refine priced 10005 [(333,p 0xc98a48c520628e31462649483c618830c2),(334,p 0xc98a48c520628e314626414834518828c2),(2333,p 0x18c6)] ?_
  decide +kernel

theorem step324527 : Forces 13 101 13 [1,8,0,0,12,4,7,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324528 : Forces 13 101 13 [1,8,0,0,0,4,7,6,10,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step230449 : Forces 13 101 12 [1,8,0,0,0,4,7,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324525⟩, step324526⟩, step324527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150887 : Forces 13 101 11 [1,8,0,0,0,4,7,6,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230449
  decide +kernel

theorem step150888 : Forces 13 101 11 [1,8,0,0,0,4,7,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88553 : Forces 13 101 10 [1,8,0,0,0,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150884⟩, step150885⟩, step150886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150887⟩, step150888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42708 : Forces 13 101 9 [1,8,0,0,0,4,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88553
  decide +kernel

theorem step42709 : Forces 13 101 9 [1,0,8,0,0,4,7,6,0,0,3,2] [] Required := by
  refine priced 10006 [(139,p 0x32c98940c49c624c4d320831e3882),(278,p 0x32c98940c49c624c4d120831a3082),(1250,p 0xca64a5034910830e1882),(277,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step88554 : Forces 13 101 10 [1,0,0,8,0,4,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step324529 : Forces 13 101 13 [1,9,0,8,0,4,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step426687 : Forces 13 101 15 [1,9,12,8,0,4,7,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step426688 : Forces 13 101 15 [1,9,12,8,14,4,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step426689 : Forces 13 101 15 [1,9,12,8,0,4,7,6,14,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step426690 : Forces 13 101 15 [1,9,12,8,0,4,7,6,0,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step391435 : Forces 13 101 14 [1,9,12,8,0,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step426687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426689⟩, step426690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324530 : Forces 13 101 13 [1,9,12,8,0,4,7,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391435
  decide +kernel

theorem step324531 : Forces 13 101 13 [1,9,0,8,12,4,7,6,0,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844718838c2),(694,p 0xca64a5024318818c2),(556,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step426691 : Forces 13 101 15 [1,9,0,8,0,4,7,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step442372 : Forces 13 101 16 [1,9,14,8,0,4,7,6,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442373 : Forces 13 101 16 [1,9,14,8,15,4,7,6,12,0,3,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step442374 : Forces 13 101 16 [1,9,14,8,0,4,7,6,12,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step426692 : Forces 13 101 15 [1,9,14,8,0,4,7,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step442372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426693 : Forces 13 101 15 [1,9,0,8,14,4,7,6,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step426694 : Forces 13 101 15 [1,9,0,8,0,4,7,6,12,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step391436 : Forces 13 101 14 [1,9,0,8,0,4,7,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step426691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426692⟩, True.intro⟩, step426693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324532 : Forces 13 101 13 [1,9,0,8,0,4,7,6,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391436
  decide +kernel

theorem step324533 : Forces 13 101 13 [1,9,0,8,0,4,7,6,0,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step230450 : Forces 13 101 12 [1,9,0,8,0,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324530⟩, True.intro⟩, step324531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324532⟩, step324533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150889 : Forces 13 101 11 [1,9,0,8,0,4,7,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230450
  decide +kernel

theorem step88555 : Forces 13 101 10 [1,9,0,8,0,4,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150889
  decide +kernel

theorem step88556 : Forces 13 101 10 [1,0,9,8,0,4,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step88557 : Forces 13 101 10 [1,0,0,8,9,4,7,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step88558 : Forces 13 101 10 [1,0,0,8,0,4,7,6,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88559 : Forces 13 101 10 [1,0,0,8,0,4,7,6,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step42710 : Forces 13 101 9 [1,0,0,8,0,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88555⟩, step88556⟩, True.intro⟩, step88557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88558⟩, step88559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42711 : Forces 13 101 9 [1,0,0,0,8,4,7,6,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42712 : Forces 13 101 9 [1,0,0,0,0,4,7,6,8,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40a51c99e6922082),(769,p 0x64c52479a4922082),(384,p 0x64a52479648e1882),(770,p 0x59238a1082)] ?_
  decide +kernel

theorem step42713 : Forces 13 101 9 [1,0,0,0,0,4,7,6,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19225 : Forces 13 101 8 [1,0,0,0,0,4,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42708⟩, step42709⟩, step42710⟩, step42711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42712⟩, step42713⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
