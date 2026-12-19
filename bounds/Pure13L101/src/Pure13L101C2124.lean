import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98932 : Forces 13 101 10 [3,5,0,0,1,0,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step165062 : Forces 13 101 11 [3,5,9,0,1,0,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step165063 : Forces 13 101 11 [3,5,9,10,1,0,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step348442 : Forces 13 101 13 [3,5,9,0,1,10,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348443 : Forces 13 101 13 [3,5,9,12,1,10,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step403471 : Forces 13 101 14 [3,5,9,0,1,10,12,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step403472 : Forces 13 101 14 [3,5,9,13,1,10,12,7,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step444425 : Forces 13 101 16 [3,5,9,0,1,10,12,7,13,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444426 : Forces 13 101 16 [3,5,9,15,1,10,12,7,13,0,4,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step444427 : Forces 13 101 16 [3,5,9,0,1,10,12,7,13,15,4,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step431882 : Forces 13 101 15 [3,5,9,0,1,10,12,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step444425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403473 : Forces 13 101 14 [3,5,9,0,1,10,12,7,13,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431882
  decide +kernel

theorem step403474 : Forces 13 101 14 [3,5,9,0,1,10,12,7,0,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348444 : Forces 13 101 13 [3,5,9,0,1,10,12,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step403471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403473⟩, step403474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403475 : Forces 13 101 14 [3,5,9,0,1,10,0,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403476 : Forces 13 101 14 [3,5,9,13,1,10,0,7,12,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444428 : Forces 13 101 16 [3,5,9,0,1,10,13,7,12,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444429 : Forces 13 101 16 [3,5,9,15,1,10,13,7,12,0,4,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step444430 : Forces 13 101 16 [3,5,9,0,1,10,13,7,12,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step431883 : Forces 13 101 15 [3,5,9,0,1,10,13,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step444428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403477 : Forces 13 101 14 [3,5,9,0,1,10,13,7,12,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431883
  decide +kernel

theorem step403478 : Forces 13 101 14 [3,5,9,0,1,10,0,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348445 : Forces 13 101 13 [3,5,9,0,1,10,0,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step403475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403476⟩, True.intro⟩, True.intro⟩, step403477⟩, True.intro⟩, True.intro⟩, step403478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348446 : Forces 13 101 13 [3,5,9,0,1,10,0,7,0,12,4,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step252278 : Forces 13 101 12 [3,5,9,0,1,10,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step348442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348443⟩, True.intro⟩, True.intro⟩, step348444⟩, True.intro⟩, step348445⟩, step348446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165064 : Forces 13 101 11 [3,5,9,0,1,10,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252278
  decide +kernel

theorem step165065 : Forces 13 101 11 [3,5,9,0,1,0,10,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step165066 : Forces 13 101 11 [3,5,9,0,1,0,0,7,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step165067 : Forces 13 101 11 [3,5,9,0,1,0,0,7,0,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step98933 : Forces 13 101 10 [3,5,9,0,1,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step165062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165063⟩, True.intro⟩, step165064⟩, step165065⟩, True.intro⟩, step165066⟩, step165067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98934 : Forces 13 101 10 [3,5,0,9,1,0,0,7,0,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x32c9894134c8314418834518828c2),(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step252279 : Forces 13 101 12 [3,5,0,0,1,9,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348447 : Forces 13 101 13 [3,5,11,0,1,9,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348448 : Forces 13 101 13 [3,5,11,12,1,9,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348449 : Forces 13 101 13 [3,5,11,0,1,9,12,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step348450 : Forces 13 101 13 [3,5,11,0,1,9,0,7,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step348451 : Forces 13 101 13 [3,5,11,0,1,9,0,7,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252280 : Forces 13 101 12 [3,5,11,0,1,9,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step348447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348448⟩, True.intro⟩, True.intro⟩, step348449⟩, True.intro⟩, step348450⟩, step348451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252281 : Forces 13 101 12 [3,5,0,11,1,9,0,7,0,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0990730839441c834618830c2),(2500,p 0x5494a439ce)] ?_
  decide +kernel

theorem step348452 : Forces 13 101 13 [3,5,0,0,1,9,11,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step348453 : Forces 13 101 13 [3,5,12,0,1,9,11,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step348454 : Forces 13 101 13 [3,5,0,12,1,9,11,7,0,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step403479 : Forces 13 101 14 [3,5,0,0,1,9,11,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403480 : Forces 13 101 14 [3,5,13,0,1,9,11,7,12,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step403481 : Forces 13 101 14 [3,5,0,13,1,9,11,7,12,0,4,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403482 : Forces 13 101 14 [3,5,0,0,1,9,11,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348455 : Forces 13 101 13 [3,5,0,0,1,9,11,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step403479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403480⟩, step403481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348456 : Forces 13 101 13 [3,5,0,0,1,9,11,7,0,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step252282 : Forces 13 101 12 [3,5,0,0,1,9,11,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step348452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348453⟩, step348454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348455⟩, step348456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348457 : Forces 13 101 13 [3,5,0,0,1,9,0,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403483 : Forces 13 101 14 [3,5,12,0,1,9,0,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403484 : Forces 13 101 14 [3,5,12,13,1,9,0,7,11,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step403485 : Forces 13 101 14 [3,5,12,0,1,9,13,7,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step403486 : Forces 13 101 14 [3,5,12,0,1,9,0,7,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348458 : Forces 13 101 13 [3,5,12,0,1,9,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step403483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403484⟩, True.intro⟩, True.intro⟩, step403485⟩, True.intro⟩, True.intro⟩, step403486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348459 : Forces 13 101 13 [3,5,0,12,1,9,0,7,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step403487 : Forces 13 101 14 [3,5,0,0,1,9,12,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403488 : Forces 13 101 14 [3,5,13,0,1,9,12,7,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step403489 : Forces 13 101 14 [3,5,0,13,1,9,12,7,11,0,4,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403490 : Forces 13 101 14 [3,5,0,0,1,9,12,7,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348460 : Forces 13 101 13 [3,5,0,0,1,9,12,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step403487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403488⟩, step403489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348461 : Forces 13 101 13 [3,5,0,0,1,9,0,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step252283 : Forces 13 101 12 [3,5,0,0,1,9,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step348457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348458⟩, step348459⟩, True.intro⟩, True.intro⟩, step348460⟩, True.intro⟩, True.intro⟩, step348461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348462 : Forces 13 101 13 [3,5,0,0,1,9,0,7,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348463 : Forces 13 101 13 [3,5,12,0,1,9,0,7,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step348464 : Forces 13 101 13 [3,5,0,12,1,9,0,7,0,11,4,2] [] Required := by
  refine priced 10002 [(222,p 0x64c4a0a92730939441c834618830c2),(445,p 0x64c4a0a92730939441c834618828c2),(222,p 0x64c4a0990730839441c834618828c2)] ?_
  decide +kernel

theorem step403491 : Forces 13 101 14 [3,5,0,0,1,9,12,7,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step403492 : Forces 13 101 14 [3,5,13,0,1,9,12,7,0,11,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step403493 : Forces 13 101 14 [3,5,0,13,1,9,12,7,0,11,4,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a04a4e34518828c2),(1667,p 0x94a418c6)] ?_
  decide +kernel

theorem step403494 : Forces 13 101 14 [3,5,0,0,1,9,12,7,13,11,4,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step348465 : Forces 13 101 13 [3,5,0,0,1,9,12,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step403491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403492⟩, step403493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403495 : Forces 13 101 14 [3,5,0,0,1,9,0,7,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step431884 : Forces 13 101 15 [3,5,13,0,1,9,0,7,12,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step431885 : Forces 13 101 15 [3,5,13,14,1,9,0,7,12,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step431886 : Forces 13 101 15 [3,5,13,0,1,9,14,7,12,11,4,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step403496 : Forces 13 101 14 [3,5,13,0,1,9,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step431884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431885⟩, True.intro⟩, True.intro⟩, step431886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403497 : Forces 13 101 14 [3,5,0,13,1,9,0,7,12,11,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step403498 : Forces 13 101 14 [3,5,0,0,1,9,13,7,12,11,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step348466 : Forces 13 101 13 [3,5,0,0,1,9,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step403495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403496⟩, step403497⟩, True.intro⟩, True.intro⟩, step403498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252284 : Forces 13 101 12 [3,5,0,0,1,9,0,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step348462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348463⟩, step348464⟩, True.intro⟩, True.intro⟩, step348465⟩, True.intro⟩, step348466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165068 : Forces 13 101 11 [3,5,0,0,1,9,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step252279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252280⟩, step252281⟩, True.intro⟩, True.intro⟩, step252282⟩, True.intro⟩, step252283⟩, step252284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98935 : Forces 13 101 10 [3,5,0,0,1,9,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step165068
  decide +kernel

theorem step165069 : Forces 13 101 11 [3,5,0,0,1,0,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252285 : Forces 13 101 12 [3,5,10,0,1,0,9,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252286 : Forces 13 101 12 [3,5,10,11,1,0,9,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252287 : Forces 13 101 12 [3,5,10,0,1,11,9,7,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252288 : Forces 13 101 12 [3,5,10,0,1,0,9,7,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step252289 : Forces 13 101 12 [3,5,10,0,1,0,9,7,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165070 : Forces 13 101 11 [3,5,10,0,1,0,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step252285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252286⟩, True.intro⟩, step252287⟩, True.intro⟩, True.intro⟩, step252288⟩, step252289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165071 : Forces 13 101 11 [3,5,0,10,1,0,9,7,0,0,4,2] [] Required := by
  refine priced 10003 [(263,p 0x1964c4a05a4e4c9314418834518828c2),(790,p 0x1964b4a04a4e44831439882c518828c2),(263,p 0x324a5234631418c6)] ?_
  decide +kernel

theorem step165072 : Forces 13 101 11 [3,5,0,0,1,10,9,7,0,0,4,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step165073 : Forces 13 101 11 [3,5,0,0,1,0,9,7,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f34518828c2),(454,p 0x19314918a40a51c992628f34518828c2)] ?_
  decide +kernel

theorem step165074 : Forces 13 101 11 [3,5,0,0,1,0,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step98936 : Forces 13 101 10 [3,5,0,0,1,0,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step165069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165070⟩, step165071⟩, True.intro⟩, step165072⟩, True.intro⟩, True.intro⟩, step165073⟩, step165074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165075 : Forces 13 101 11 [3,5,0,0,1,0,0,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step252290 : Forces 13 101 12 [3,5,10,0,1,0,0,7,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step252291 : Forces 13 101 12 [3,5,10,11,1,0,0,7,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step403499 : Forces 13 101 14 [3,5,10,0,1,11,0,7,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403500 : Forces 13 101 14 [3,5,10,13,1,11,0,7,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431887 : Forces 13 101 15 [3,5,10,0,1,11,13,7,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431888 : Forces 13 101 15 [3,5,10,14,1,11,13,7,9,0,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step431889 : Forces 13 101 15 [3,5,10,0,1,11,13,7,9,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step403501 : Forces 13 101 14 [3,5,10,0,1,11,13,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step431887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431890 : Forces 13 101 15 [3,5,10,0,1,11,0,7,9,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step431891 : Forces 13 101 15 [3,5,10,14,1,11,0,7,9,13,4,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step431892 : Forces 13 101 15 [3,5,10,0,1,11,14,7,9,13,4,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step403502 : Forces 13 101 14 [3,5,10,0,1,11,0,7,9,13,4,2] [] Required := by
  refine splitGap ?_ step431890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431891⟩, True.intro⟩, True.intro⟩, step431892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348467 : Forces 13 101 13 [3,5,10,0,1,11,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step403499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403500⟩, True.intro⟩, True.intro⟩, step403501⟩, True.intro⟩, True.intro⟩, step403502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252292 : Forces 13 101 12 [3,5,10,0,1,11,0,7,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348467
  decide +kernel

theorem step252293 : Forces 13 101 12 [3,5,10,0,1,0,11,7,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step252294 : Forces 13 101 12 [3,5,10,0,1,0,0,7,9,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165076 : Forces 13 101 11 [3,5,10,0,1,0,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step252290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252291⟩, True.intro⟩, step252292⟩, step252293⟩, True.intro⟩, True.intro⟩, step252294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165077 : Forces 13 101 11 [3,5,0,10,1,0,0,7,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step348468 : Forces 13 101 13 [3,5,0,0,1,10,0,7,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403503 : Forces 13 101 14 [3,5,12,0,1,10,0,7,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403504 : Forces 13 101 14 [3,5,12,13,1,10,0,7,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403505 : Forces 13 101 14 [3,5,12,0,1,10,13,7,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step403506 : Forces 13 101 14 [3,5,12,0,1,10,0,7,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348469 : Forces 13 101 13 [3,5,12,0,1,10,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step403503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403504⟩, True.intro⟩, True.intro⟩, step403505⟩, True.intro⟩, True.intro⟩, step403506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348470 : Forces 13 101 13 [3,5,0,12,1,10,0,7,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834618828c2),(527,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step348471 : Forces 13 101 13 [3,5,0,0,1,10,12,7,9,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step348472 : Forces 13 101 13 [3,5,0,0,1,10,0,7,9,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step252295 : Forces 13 101 12 [3,5,0,0,1,10,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step348468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348469⟩, step348470⟩, True.intro⟩, True.intro⟩, step348471⟩, True.intro⟩, True.intro⟩, step348472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165078 : Forces 13 101 11 [3,5,0,0,1,10,0,7,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252295
  decide +kernel

theorem step165079 : Forces 13 101 11 [3,5,0,0,1,0,10,7,9,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step165080 : Forces 13 101 11 [3,5,0,0,1,0,0,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step98937 : Forces 13 101 10 [3,5,0,0,1,0,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step165075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165076⟩, step165077⟩, True.intro⟩, step165078⟩, step165079⟩, True.intro⟩, True.intro⟩, step165080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165081 : Forces 13 101 11 [3,5,0,0,1,0,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step165082 : Forces 13 101 11 [3,5,10,0,1,0,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step165083 : Forces 13 101 11 [3,5,0,10,1,0,0,7,0,9,4,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step348473 : Forces 13 101 13 [3,5,0,0,1,10,0,7,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348474 : Forces 13 101 13 [3,5,12,0,1,10,0,7,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step348475 : Forces 13 101 13 [3,5,0,12,1,10,0,7,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348476 : Forces 13 101 13 [3,5,0,0,1,10,12,7,0,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xa92940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step348477 : Forces 13 101 13 [3,5,0,0,1,10,0,7,12,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c518818c2)] ?_
  decide +kernel

theorem step252296 : Forces 13 101 12 [3,5,0,0,1,10,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step348473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348474⟩, step348475⟩, True.intro⟩, True.intro⟩, step348476⟩, True.intro⟩, step348477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165084 : Forces 13 101 11 [3,5,0,0,1,10,0,7,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step252296
  decide +kernel

theorem step252297 : Forces 13 101 12 [3,5,0,0,1,0,10,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252298 : Forces 13 101 12 [3,5,11,0,1,0,10,7,0,9,4,2] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0524e44831468a41852082902),(1333,p 0x264a503c63142908),(667,p 0x4a523463142908)] ?_
  decide +kernel

theorem step252299 : Forces 13 101 12 [3,5,0,11,1,0,10,7,0,9,4,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step252300 : Forces 13 101 12 [3,5,0,0,1,11,10,7,0,9,4,2] [] Required := by
  refine priced 10000 [(1667,p 0xa92940b1c318818c2),(1666,p 0x4c94a058e18c4),(1667,p 0x25291618c6)] ?_
  decide +kernel

theorem step252301 : Forces 13 101 12 [3,5,0,0,1,0,10,7,11,9,4,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step165085 : Forces 13 101 11 [3,5,0,0,1,0,10,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step252297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252298⟩, step252299⟩, True.intro⟩, step252300⟩, True.intro⟩, True.intro⟩, step252301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165086 : Forces 13 101 11 [3,5,0,0,1,0,0,7,10,9,4,2] [] Required := by
  refine priced 5001 [(513,p 0x2a890628d2c518828c2),(128,p 0x26890628d1c318818c2)] ?_
  decide +kernel

theorem step98938 : Forces 13 101 10 [3,5,0,0,1,0,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step165081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165082⟩, step165083⟩, True.intro⟩, step165084⟩, step165085⟩, True.intro⟩, step165086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48471 : Forces 13 101 9 [3,5,0,0,1,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step98932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98933⟩, step98934⟩, True.intro⟩, step98935⟩, step98936⟩, True.intro⟩, step98937⟩, step98938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21226 : Forces 13 101 8 [3,5,0,0,1,0,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48471
  decide +kernel

end Pure13L101
