import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30735 : Forces 13 101 9 [1,0,0,0,4,6,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step190659 : Forces 13 101 12 [1,8,0,0,4,6,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step278523 : Forces 13 101 13 [1,8,11,0,4,6,0,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278524 : Forces 13 101 13 [1,8,11,12,4,6,0,7,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278525 : Forces 13 101 13 [1,8,11,0,4,6,12,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step278526 : Forces 13 101 13 [1,8,11,0,4,6,0,7,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362861 : Forces 13 101 14 [1,8,11,0,4,6,0,7,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step362862 : Forces 13 101 14 [1,8,11,13,4,6,0,7,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362863 : Forces 13 101 14 [1,8,11,0,4,6,13,7,0,12,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362864 : Forces 13 101 14 [1,8,11,0,4,6,0,7,13,12,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step278527 : Forces 13 101 13 [1,8,11,0,4,6,0,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step362861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362862⟩, True.intro⟩, True.intro⟩, step362863⟩, True.intro⟩, step362864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190660 : Forces 13 101 12 [1,8,11,0,4,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step278523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278524⟩, True.intro⟩, True.intro⟩, step278525⟩, True.intro⟩, step278526⟩, step278527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278528 : Forces 13 101 13 [1,8,0,11,4,6,0,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step278529 : Forces 13 101 13 [1,8,12,11,4,6,0,7,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step278530 : Forces 13 101 13 [1,8,0,11,4,6,12,7,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281293894984a4a34518828c2),(1000,p 0xca64a501c318818c2),(333,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step362865 : Forces 13 101 14 [1,8,0,11,4,6,0,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362866 : Forces 13 101 14 [1,8,13,11,4,6,0,7,12,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step362867 : Forces 13 101 14 [1,8,0,11,4,6,13,7,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step362868 : Forces 13 101 14 [1,8,0,11,4,6,0,7,12,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step278531 : Forces 13 101 13 [1,8,0,11,4,6,0,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step362865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362867⟩, True.intro⟩, True.intro⟩, step362868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278532 : Forces 13 101 13 [1,8,0,11,4,6,0,7,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step190661 : Forces 13 101 12 [1,8,0,11,4,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step278528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278530⟩, True.intro⟩, step278531⟩, step278532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278533 : Forces 13 101 13 [1,8,0,0,4,6,11,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step278534 : Forces 13 101 13 [1,8,12,0,4,6,11,7,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step278535 : Forces 13 101 13 [1,8,0,12,4,6,11,7,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281293894984a4a34518828c2),(1000,p 0xca64a501c318818c2),(333,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step362869 : Forces 13 101 14 [1,8,0,0,4,6,11,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362870 : Forces 13 101 14 [1,8,13,0,4,6,11,7,12,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step362871 : Forces 13 101 14 [1,8,0,13,4,6,11,7,12,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step362872 : Forces 13 101 14 [1,8,0,0,4,6,11,7,12,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278536 : Forces 13 101 13 [1,8,0,0,4,6,11,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step362869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362870⟩, step362871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278537 : Forces 13 101 13 [1,8,0,0,4,6,11,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190662 : Forces 13 101 12 [1,8,0,0,4,6,11,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step278533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278534⟩, step278535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278536⟩, step278537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278538 : Forces 13 101 13 [1,8,0,0,4,6,0,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step362873 : Forces 13 101 14 [1,8,12,0,4,6,0,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362874 : Forces 13 101 14 [1,8,12,13,4,6,0,7,11,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step362875 : Forces 13 101 14 [1,8,12,0,4,6,13,7,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step362876 : Forces 13 101 14 [1,8,12,0,4,6,0,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278539 : Forces 13 101 13 [1,8,12,0,4,6,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step362873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362874⟩, True.intro⟩, True.intro⟩, step362875⟩, True.intro⟩, True.intro⟩, step362876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362877 : Forces 13 101 14 [1,8,0,12,4,6,0,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362878 : Forces 13 101 14 [1,8,13,12,4,6,0,7,11,0,2,3] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step362879 : Forces 13 101 14 [1,8,0,12,4,6,13,7,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step362880 : Forces 13 101 14 [1,8,0,12,4,6,0,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278540 : Forces 13 101 13 [1,8,0,12,4,6,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step362877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362879⟩, True.intro⟩, True.intro⟩, step362880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278541 : Forces 13 101 13 [1,8,0,0,4,6,12,7,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step362881 : Forces 13 101 14 [1,8,0,0,4,6,0,7,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step435348 : Forces 13 101 16 [1,8,13,0,4,6,0,7,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step435349 : Forces 13 101 16 [1,8,13,15,4,6,0,7,11,12,2,3] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step435350 : Forces 13 101 16 [1,8,13,0,4,6,15,7,11,12,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step411050 : Forces 13 101 15 [1,8,13,0,4,6,0,7,11,12,2,3] [] Required := by
  refine splitGap ?_ step435348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435349⟩, True.intro⟩, True.intro⟩, step435350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362882 : Forces 13 101 14 [1,8,13,0,4,6,0,7,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411050
  decide +kernel

theorem step362883 : Forces 13 101 14 [1,8,0,13,4,6,0,7,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362884 : Forces 13 101 14 [1,8,0,0,4,6,13,7,11,12,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step278542 : Forces 13 101 13 [1,8,0,0,4,6,0,7,11,12,2,3] [] Required := by
  refine splitGap ?_ step362881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362882⟩, step362883⟩, True.intro⟩, True.intro⟩, step362884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190663 : Forces 13 101 12 [1,8,0,0,4,6,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step278538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278539⟩, step278540⟩, True.intro⟩, True.intro⟩, step278541⟩, True.intro⟩, True.intro⟩, step278542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278543 : Forces 13 101 13 [1,8,0,0,4,6,0,7,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step411051 : Forces 13 101 15 [1,8,12,0,4,6,0,7,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435351 : Forces 13 101 16 [1,8,12,14,4,6,0,7,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435352 : Forces 13 101 16 [1,8,12,14,4,6,15,7,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step435353 : Forces 13 101 16 [1,8,12,14,4,6,0,7,15,11,2,3] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step411052 : Forces 13 101 15 [1,8,12,14,4,6,0,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step435351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435352⟩, True.intro⟩, step435353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411053 : Forces 13 101 15 [1,8,12,0,4,6,14,7,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step411054 : Forces 13 101 15 [1,8,12,0,4,6,0,7,14,11,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step362885 : Forces 13 101 14 [1,8,12,0,4,6,0,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step411051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411052⟩, True.intro⟩, True.intro⟩, step411053⟩, True.intro⟩, step411054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278544 : Forces 13 101 13 [1,8,12,0,4,6,0,7,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362885
  decide +kernel

theorem step278545 : Forces 13 101 13 [1,8,0,12,4,6,0,7,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step411055 : Forces 13 101 15 [1,8,0,0,4,6,12,7,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step411056 : Forces 13 101 15 [1,8,14,0,4,6,12,7,0,11,2,3] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step411057 : Forces 13 101 15 [1,8,0,14,4,6,12,7,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step411058 : Forces 13 101 15 [1,8,0,0,4,6,12,7,14,11,2,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step362886 : Forces 13 101 14 [1,8,0,0,4,6,12,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step411055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411056⟩, step411057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278546 : Forces 13 101 13 [1,8,0,0,4,6,12,7,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362886
  decide +kernel

theorem step411059 : Forces 13 101 15 [1,8,0,0,4,6,0,7,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step411060 : Forces 13 101 15 [1,8,14,0,4,6,0,7,12,11,2,3] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step435354 : Forces 13 101 16 [1,8,0,14,4,6,0,7,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435355 : Forces 13 101 16 [1,8,15,14,4,6,0,7,12,11,2,3] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step435356 : Forces 13 101 16 [1,8,0,14,4,6,15,7,12,11,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step411061 : Forces 13 101 15 [1,8,0,14,4,6,0,7,12,11,2,3] [] Required := by
  refine splitGap ?_ step435354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411062 : Forces 13 101 15 [1,8,0,0,4,6,14,7,12,11,2,3] [] Required := by
  refine priced 5 [(1,p 0xd2c318818c2)] ?_
  decide +kernel

theorem step362887 : Forces 13 101 14 [1,8,0,0,4,6,0,7,12,11,2,3] [] Required := by
  refine splitGap ?_ step411059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411060⟩, step411061⟩, True.intro⟩, True.intro⟩, step411062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278547 : Forces 13 101 13 [1,8,0,0,4,6,0,7,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362887
  decide +kernel

theorem step190664 : Forces 13 101 12 [1,8,0,0,4,6,0,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step278543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278544⟩, step278545⟩, True.intro⟩, True.intro⟩, step278546⟩, True.intro⟩, step278547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119801 : Forces 13 101 11 [1,8,0,0,4,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step190659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190660⟩, step190661⟩, True.intro⟩, True.intro⟩, step190662⟩, True.intro⟩, step190663⟩, step190664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65101 : Forces 13 101 10 [1,8,0,0,4,6,0,7,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119801
  decide +kernel

theorem step30736 : Forces 13 101 9 [1,8,0,0,4,6,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65101
  decide +kernel

theorem step65102 : Forces 13 101 10 [1,0,8,0,4,6,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step65103 : Forces 13 101 10 [1,9,8,0,4,6,0,7,0,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65104 : Forces 13 101 10 [1,0,8,9,4,6,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65105 : Forces 13 101 10 [1,0,8,0,4,6,9,7,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step65106 : Forces 13 101 10 [1,0,8,0,4,6,0,7,9,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step278548 : Forces 13 101 13 [1,0,8,0,4,6,0,7,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step435357 : Forces 13 101 16 [1,12,8,0,4,6,0,7,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435358 : Forces 13 101 16 [1,12,8,15,4,6,0,7,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca)] ?_
  decide +kernel

theorem step435359 : Forces 13 101 16 [1,12,8,0,4,6,15,7,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step435360 : Forces 13 101 16 [1,12,8,0,4,6,0,7,15,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x890730839468c41842082102)] ?_
  decide +kernel

theorem step411063 : Forces 13 101 15 [1,12,8,0,4,6,0,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step435357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435358⟩, True.intro⟩, True.intro⟩, step435359⟩, True.intro⟩, step435360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362888 : Forces 13 101 14 [1,12,8,0,4,6,0,7,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411063
  decide +kernel

theorem step278549 : Forces 13 101 13 [1,12,8,0,4,6,0,7,0,9,2,3] [] Required := by
  refine advance 0 2 ?_ step362888
  decide +kernel

theorem step278550 : Forces 13 101 13 [1,0,8,12,4,6,0,7,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step278551 : Forces 13 101 13 [1,0,8,0,4,6,12,7,0,9,2,3] [] Required := by
  refine priced 50 [(1,p 0x19312812938d14830e1882),(9,p 0xb92940d14830e1882),(5,p 0x25290a1082)] ?_
  decide +kernel

theorem step278552 : Forces 13 101 13 [1,0,8,0,4,6,0,7,12,9,2,3] [] Required := by
  refine priced 17 [(1,p 0x1524e610728f1883162882),(1,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step190665 : Forces 13 101 12 [1,0,8,0,4,6,0,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step278548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step278549⟩, True.intro⟩, step278550⟩, True.intro⟩, True.intro⟩, step278551⟩, True.intro⟩, step278552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119802 : Forces 13 101 11 [1,0,8,0,4,6,0,7,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step190665
  decide +kernel

theorem step65107 : Forces 13 101 10 [1,0,8,0,4,6,0,7,0,9,2,3] [] Required := by
  refine advance 4 6 ?_ step119802
  decide +kernel

theorem step30737 : Forces 13 101 9 [1,0,8,0,4,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65103⟩, True.intro⟩, step65104⟩, True.intro⟩, True.intro⟩, step65105⟩, True.intro⟩, step65106⟩, step65107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30738 : Forces 13 101 9 [1,0,0,8,4,6,0,7,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30739 : Forces 13 101 9 [1,0,0,0,4,6,8,7,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30740 : Forces 13 101 9 [1,0,0,0,4,6,0,7,8,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30741 : Forces 13 101 9 [1,0,0,0,4,6,0,7,0,8,2,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step14068 : Forces 13 101 8 [1,0,0,0,4,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30736⟩, step30737⟩, step30738⟩, True.intro⟩, True.intro⟩, step30739⟩, True.intro⟩, step30740⟩, step30741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30742 : Forces 13 101 9 [1,0,0,0,4,6,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step190666 : Forces 13 101 12 [1,8,0,0,4,6,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step278553 : Forces 13 101 13 [1,8,11,0,4,6,0,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step278554 : Forces 13 101 13 [1,8,11,12,4,6,0,0,7,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step362889 : Forces 13 101 14 [1,8,11,0,4,6,12,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362890 : Forces 13 101 14 [1,8,11,13,4,6,12,0,7,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step362891 : Forces 13 101 14 [1,8,11,0,4,6,12,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362892 : Forces 13 101 14 [1,8,11,0,4,6,12,0,7,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278555 : Forces 13 101 13 [1,8,11,0,4,6,12,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step362889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362891⟩, True.intro⟩, step362892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278556 : Forces 13 101 13 [1,8,11,0,4,6,0,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step278557 : Forces 13 101 13 [1,8,11,0,4,6,0,0,7,12,2,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step190667 : Forces 13 101 12 [1,8,11,0,4,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278554⟩, True.intro⟩, True.intro⟩, step278555⟩, step278556⟩, True.intro⟩, step278557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278558 : Forces 13 101 13 [1,8,0,11,4,6,0,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step278559 : Forces 13 101 13 [1,8,12,11,4,6,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step362893 : Forces 13 101 14 [1,8,0,11,4,6,12,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362894 : Forces 13 101 14 [1,8,13,11,4,6,12,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step411064 : Forces 13 101 15 [1,8,0,11,4,6,12,13,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411065 : Forces 13 101 15 [1,8,14,11,4,6,12,13,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step411066 : Forces 13 101 15 [1,8,0,11,4,6,12,13,7,14,2,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step362895 : Forces 13 101 14 [1,8,0,11,4,6,12,13,7,0,2,3] [] Required := by
  refine splitGap ?_ step411064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362896 : Forces 13 101 14 [1,8,0,11,4,6,12,0,7,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278560 : Forces 13 101 13 [1,8,0,11,4,6,12,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step362893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362895⟩, True.intro⟩, step362896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362897 : Forces 13 101 14 [1,8,0,11,4,6,0,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362898 : Forces 13 101 14 [1,8,13,11,4,6,0,12,7,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step362899 : Forces 13 101 14 [1,8,0,11,4,6,13,12,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step362900 : Forces 13 101 14 [1,8,0,11,4,6,0,12,7,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step278561 : Forces 13 101 13 [1,8,0,11,4,6,0,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step362897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362899⟩, True.intro⟩, True.intro⟩, step362900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278562 : Forces 13 101 13 [1,8,0,11,4,6,0,0,7,12,2,3] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step190668 : Forces 13 101 12 [1,8,0,11,4,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278560⟩, step278561⟩, True.intro⟩, step278562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278563 : Forces 13 101 13 [1,8,0,0,4,6,11,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step278564 : Forces 13 101 13 [1,8,12,0,4,6,11,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step362901 : Forces 13 101 14 [1,8,0,12,4,6,11,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362902 : Forces 13 101 14 [1,8,13,12,4,6,11,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step411067 : Forces 13 101 15 [1,8,0,12,4,6,11,13,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411068 : Forces 13 101 15 [1,8,14,12,4,6,11,13,7,0,2,3] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step411069 : Forces 13 101 15 [1,8,0,12,4,6,11,13,7,14,2,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step362903 : Forces 13 101 14 [1,8,0,12,4,6,11,13,7,0,2,3] [] Required := by
  refine splitGap ?_ step411067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362904 : Forces 13 101 14 [1,8,0,12,4,6,11,0,7,13,2,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step278565 : Forces 13 101 13 [1,8,0,12,4,6,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step362901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362903⟩, True.intro⟩, step362904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362905 : Forces 13 101 14 [1,8,0,0,4,6,11,12,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362906 : Forces 13 101 14 [1,8,13,0,4,6,11,12,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step362907 : Forces 13 101 14 [1,8,0,13,4,6,11,12,7,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step362908 : Forces 13 101 14 [1,8,0,0,4,6,11,12,7,13,2,3] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step278566 : Forces 13 101 13 [1,8,0,0,4,6,11,12,7,0,2,3] [] Required := by
  refine splitGap ?_ step362905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362906⟩, step362907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278567 : Forces 13 101 13 [1,8,0,0,4,6,11,0,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190669 : Forces 13 101 12 [1,8,0,0,4,6,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278564⟩, step278565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278566⟩, True.intro⟩, step278567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278568 : Forces 13 101 13 [1,8,0,0,4,6,0,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step362909 : Forces 13 101 14 [1,8,12,0,4,6,0,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362910 : Forces 13 101 14 [1,8,12,13,4,6,0,11,7,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step411070 : Forces 13 101 15 [1,8,12,0,4,6,13,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411071 : Forces 13 101 15 [1,8,12,14,4,6,13,11,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step411072 : Forces 13 101 15 [1,8,12,0,4,6,13,11,7,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362911 : Forces 13 101 14 [1,8,12,0,4,6,13,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step411070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362912 : Forces 13 101 14 [1,8,12,0,4,6,0,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278569 : Forces 13 101 13 [1,8,12,0,4,6,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step362909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362910⟩, True.intro⟩, True.intro⟩, step362911⟩, True.intro⟩, True.intro⟩, step362912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362913 : Forces 13 101 14 [1,8,0,12,4,6,0,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362914 : Forces 13 101 14 [1,8,13,12,4,6,0,11,7,0,2,3] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step411073 : Forces 13 101 15 [1,8,0,12,4,6,13,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411074 : Forces 13 101 15 [1,8,14,12,4,6,13,11,7,0,2,3] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step411075 : Forces 13 101 15 [1,8,0,12,4,6,13,11,7,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362915 : Forces 13 101 14 [1,8,0,12,4,6,13,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step411073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362916 : Forces 13 101 14 [1,8,0,12,4,6,0,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278570 : Forces 13 101 13 [1,8,0,12,4,6,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step362913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362915⟩, True.intro⟩, True.intro⟩, step362916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278571 : Forces 13 101 13 [1,8,0,0,4,6,12,11,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step278572 : Forces 13 101 13 [1,8,0,0,4,6,0,11,7,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x111ce60e728d24318818c2),(1,p 0x111ce60e728d1c318818c2),(1,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step190670 : Forces 13 101 12 [1,8,0,0,4,6,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step278568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278569⟩, step278570⟩, True.intro⟩, True.intro⟩, step278571⟩, True.intro⟩, True.intro⟩, step278572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190671 : Forces 13 101 12 [1,8,0,0,4,6,0,0,7,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728d24318818c2)] ?_
  decide +kernel

theorem step119803 : Forces 13 101 11 [1,8,0,0,4,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190667⟩, step190668⟩, True.intro⟩, True.intro⟩, step190669⟩, step190670⟩, True.intro⟩, step190671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65108 : Forces 13 101 10 [1,8,0,0,4,6,0,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119803
  decide +kernel

theorem step30743 : Forces 13 101 9 [1,8,0,0,4,6,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65108
  decide +kernel

theorem step65109 : Forces 13 101 10 [1,0,8,0,4,6,0,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step65110 : Forces 13 101 10 [1,9,8,0,4,6,0,0,7,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65111 : Forces 13 101 10 [1,0,8,9,4,6,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step190672 : Forces 13 101 12 [1,0,8,0,4,6,9,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step190673 : Forces 13 101 12 [1,11,8,0,4,6,9,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step190674 : Forces 13 101 12 [1,0,8,11,4,6,9,0,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step190675 : Forces 13 101 12 [1,0,8,0,4,6,9,11,7,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0xc98a48c520628e314616a29320831e3882),(689,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step190676 : Forces 13 101 12 [1,0,8,0,4,6,9,0,7,11,2,3] [] Required := by
  refine priced 9998 [(161,p 0x32620e310618829320831a3082),(613,p 0x990838f18830e1882),(1484,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step119804 : Forces 13 101 11 [1,0,8,0,4,6,9,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190673⟩, True.intro⟩, step190674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190675⟩, True.intro⟩, step190676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65112 : Forces 13 101 10 [1,0,8,0,4,6,9,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119804
  decide +kernel

theorem step65113 : Forces 13 101 10 [1,0,8,0,4,6,0,9,7,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step65114 : Forces 13 101 10 [1,0,8,0,4,6,0,0,7,9,2,3] [] Required := by
  refine priced 10001 [(385,p 0x65324e612728f18831a3082),(128,p 0x65324e612728f1883162882),(897,p 0x4d120e60e728d10830e1882),(385,p 0x111ce70a1082),(384,p 0x21080a1082)] ?_
  decide +kernel

theorem step30744 : Forces 13 101 9 [1,0,8,0,4,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65110⟩, True.intro⟩, step65111⟩, True.intro⟩, True.intro⟩, step65112⟩, step65113⟩, True.intro⟩, step65114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30745 : Forces 13 101 9 [1,0,0,8,4,6,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(864,p 0x32629265324e61072873906962882),(124,p 0x3262924d320e60e72873905922082),(247,p 0x1931492688e730739448a1082),(370,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step65115 : Forces 13 101 10 [1,0,0,0,4,6,8,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step65116 : Forces 13 101 10 [1,9,0,0,4,6,8,0,7,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65117 : Forces 13 101 10 [1,0,9,0,4,6,8,0,7,0,2,3] [] Required := by
  refine priced 9998 [(370,p 0x193149324a0e250612828f1c83162882),(371,p 0x193149264a0e210610828d14830e1882),(740,p 0xc98a493250710830d14830e1882),(1297,p 0xa1082)] ?_
  decide +kernel

theorem step65118 : Forces 13 101 10 [1,0,0,9,4,6,8,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65119 : Forces 13 101 10 [1,0,0,0,4,6,8,9,7,0,2,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524629031471e69a3082),(123,p 0x32629231481e69a3082),(247,p 0x32629231481e6962882),(618,p 0x1931491658e1882)] ?_
  decide +kernel

theorem step65120 : Forces 13 101 10 [1,0,0,0,4,6,8,0,7,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30746 : Forces 13 101 9 [1,0,0,0,4,6,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65116⟩, step65117⟩, step65118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65119⟩, True.intro⟩, step65120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30747 : Forces 13 101 9 [1,0,0,0,4,6,0,8,7,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30748 : Forces 13 101 9 [1,0,0,0,4,6,0,0,7,8,2,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step14069 : Forces 13 101 8 [1,0,0,0,4,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30743⟩, step30744⟩, step30745⟩, True.intro⟩, True.intro⟩, step30746⟩, step30747⟩, True.intro⟩, step30748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14070 : Forces 13 101 8 [1,0,0,0,4,6,0,0,0,7,2,3] [] Required := by
  refine priced 40 [(1,p 0x32ca641cc20e51e6962882),(3,p 0x32ba241cc20e51a58e1882),(2,p 0x2a8a239cc1ce51a48e1882),(6,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step14071 : Forces 13 101 8 [1,0,0,0,4,0,6,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
