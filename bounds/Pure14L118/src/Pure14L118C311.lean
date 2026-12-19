import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29679 : Forces 14 118 11 [1,3,0,9,0,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29680 : Forces 14 118 11 [1,3,10,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54874 : Forces 14 118 12 [1,3,0,9,10,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54875 : Forces 14 118 12 [1,3,11,9,10,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94844 : Forces 14 118 13 [1,3,0,9,10,11,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94845 : Forces 14 118 13 [1,3,12,9,10,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163356 : Forces 14 118 15 [1,3,0,9,10,11,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163357 : Forces 14 118 15 [1,3,14,9,10,11,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step163358 : Forces 14 118 15 [1,3,0,9,10,11,12,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step163359 : Forces 14 118 15 [1,3,0,9,10,11,12,5,0,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137296 : Forces 14 118 14 [1,3,0,9,10,11,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163358⟩, step163359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94846 : Forces 14 118 13 [1,3,0,9,10,11,12,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137296
  decide +kernel

theorem step163360 : Forces 14 118 15 [1,3,0,9,10,11,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163361 : Forces 14 118 15 [1,3,14,9,10,11,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163362 : Forces 14 118 15 [1,3,0,9,10,11,14,5,12,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step163363 : Forces 14 118 15 [1,3,0,9,10,11,0,5,12,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137297 : Forces 14 118 14 [1,3,0,9,10,11,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163362⟩, True.intro⟩, True.intro⟩, step163363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94847 : Forces 14 118 13 [1,3,0,9,10,11,0,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137297
  decide +kernel

theorem step94848 : Forces 14 118 13 [1,3,0,9,10,11,0,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54876 : Forces 14 118 12 [1,3,0,9,10,11,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94846⟩, True.intro⟩, step94847⟩, step94848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94849 : Forces 14 118 13 [1,3,0,9,10,0,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94850 : Forces 14 118 13 [1,3,12,9,10,0,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163364 : Forces 14 118 15 [1,3,0,9,10,12,11,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163365 : Forces 14 118 15 [1,3,14,9,10,12,11,5,0,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step163366 : Forces 14 118 15 [1,3,0,9,10,12,11,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185172 : Forces 14 118 18 [1,3,0,9,10,12,11,5,0,14,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step185173 : Forces 14 118 18 [1,3,17,9,10,12,11,5,0,14,7,6,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step185174 : Forces 14 118 18 [1,3,0,9,10,12,11,5,17,14,7,6,2] [] Required := by
  refine collision 4 8 8 11 38 ?_
  decide +kernel

theorem step181401 : Forces 14 118 17 [1,3,0,9,10,12,11,5,0,14,7,6,2] [] Required := by
  refine splitGap ?_ step185172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174789 : Forces 14 118 16 [1,3,0,9,10,12,11,5,0,14,7,6,2] [] Required := by
  refine advance 6 8 ?_ step181401
  decide +kernel

theorem step163367 : Forces 14 118 15 [1,3,0,9,10,12,11,5,0,14,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174789
  decide +kernel

theorem step137298 : Forces 14 118 14 [1,3,0,9,10,12,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163366⟩, step163367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94851 : Forces 14 118 13 [1,3,0,9,10,12,11,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137298
  decide +kernel

theorem step94852 : Forces 14 118 13 [1,3,0,9,10,0,11,5,12,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step94853 : Forces 14 118 13 [1,3,0,9,10,0,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54877 : Forces 14 118 12 [1,3,0,9,10,0,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94850⟩, True.intro⟩, True.intro⟩, step94851⟩, True.intro⟩, True.intro⟩, step94852⟩, step94853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94854 : Forces 14 118 13 [1,3,0,9,10,0,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step94855 : Forces 14 118 13 [1,3,12,9,10,0,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163368 : Forces 14 118 15 [1,3,0,9,10,12,0,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163369 : Forces 14 118 15 [1,3,14,9,10,12,0,5,11,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x365a9229482641cc),(2,p 0xa52841ce)] ?_
  decide +kernel

theorem step163370 : Forces 14 118 15 [1,3,0,9,10,12,14,5,11,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step163371 : Forces 14 118 15 [1,3,0,9,10,12,0,5,11,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step137299 : Forces 14 118 14 [1,3,0,9,10,12,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163370⟩, True.intro⟩, True.intro⟩, step163371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94856 : Forces 14 118 13 [1,3,0,9,10,12,0,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137299
  decide +kernel

theorem step94857 : Forces 14 118 13 [1,3,0,9,10,0,12,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step94858 : Forces 14 118 13 [1,3,0,9,10,0,0,5,11,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54878 : Forces 14 118 12 [1,3,0,9,10,0,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step94854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94855⟩, True.intro⟩, True.intro⟩, step94856⟩, step94857⟩, True.intro⟩, True.intro⟩, step94858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94859 : Forces 14 118 13 [1,3,0,9,10,0,0,5,0,11,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step94860 : Forces 14 118 13 [1,3,12,9,10,0,0,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163372 : Forces 14 118 15 [1,3,0,9,10,12,0,5,0,11,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step163373 : Forces 14 118 15 [1,3,14,9,10,12,0,5,0,11,7,6,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step163374 : Forces 14 118 15 [1,3,0,9,10,12,14,5,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step163375 : Forces 14 118 15 [1,3,0,9,10,12,0,5,14,11,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step137300 : Forces 14 118 14 [1,3,0,9,10,12,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step163372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163374⟩, True.intro⟩, step163375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94861 : Forces 14 118 13 [1,3,0,9,10,12,0,5,0,11,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137300
  decide +kernel

theorem step163376 : Forces 14 118 15 [1,3,0,9,10,0,12,5,0,11,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163377 : Forces 14 118 15 [1,3,14,9,10,0,12,5,0,11,7,6,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step163378 : Forces 14 118 15 [1,3,0,9,10,14,12,5,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step163379 : Forces 14 118 15 [1,3,0,9,10,0,12,5,14,11,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step137301 : Forces 14 118 14 [1,3,0,9,10,0,12,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step163376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163377⟩, True.intro⟩, True.intro⟩, step163378⟩, True.intro⟩, True.intro⟩, step163379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94862 : Forces 14 118 13 [1,3,0,9,10,0,12,5,0,11,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137301
  decide +kernel

theorem step94863 : Forces 14 118 13 [1,3,0,9,10,0,0,5,12,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step54879 : Forces 14 118 12 [1,3,0,9,10,0,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step94859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94860⟩, True.intro⟩, True.intro⟩, step94861⟩, step94862⟩, True.intro⟩, step94863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29681 : Forces 14 118 11 [1,3,0,9,10,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54875⟩, True.intro⟩, True.intro⟩, step54876⟩, step54877⟩, True.intro⟩, step54878⟩, step54879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54880 : Forces 14 118 12 [1,3,0,9,0,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54881 : Forces 14 118 12 [1,3,11,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94864 : Forces 14 118 13 [1,3,0,9,11,10,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94865 : Forces 14 118 13 [1,3,12,9,11,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163380 : Forces 14 118 15 [1,3,0,9,11,10,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163381 : Forces 14 118 15 [1,3,14,9,11,10,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step181402 : Forces 14 118 17 [1,3,0,9,11,10,12,5,14,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181403 : Forces 14 118 17 [1,3,16,9,11,10,12,5,14,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181404 : Forces 14 118 17 [1,3,0,9,11,10,12,5,14,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174790 : Forces 14 118 16 [1,3,0,9,11,10,12,5,14,0,7,6,2] [] Required := by
  refine splitGap ?_ step181402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163382 : Forces 14 118 15 [1,3,0,9,11,10,12,5,14,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174790
  decide +kernel

theorem step163383 : Forces 14 118 15 [1,3,0,9,11,10,12,5,0,14,7,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step137302 : Forces 14 118 14 [1,3,0,9,11,10,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163382⟩, step163383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94866 : Forces 14 118 13 [1,3,0,9,11,10,12,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137302
  decide +kernel

theorem step163384 : Forces 14 118 15 [1,3,0,9,11,10,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163385 : Forces 14 118 15 [1,3,14,9,11,10,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181405 : Forces 14 118 17 [1,3,0,9,11,10,14,5,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181406 : Forces 14 118 17 [1,3,16,9,11,10,14,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181407 : Forces 14 118 17 [1,3,0,9,11,10,14,5,12,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174791 : Forces 14 118 16 [1,3,0,9,11,10,14,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step181405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163386 : Forces 14 118 15 [1,3,0,9,11,10,14,5,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174791
  decide +kernel

theorem step163387 : Forces 14 118 15 [1,3,0,9,11,10,0,5,12,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137303 : Forces 14 118 14 [1,3,0,9,11,10,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163386⟩, True.intro⟩, True.intro⟩, step163387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94867 : Forces 14 118 13 [1,3,0,9,11,10,0,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137303
  decide +kernel

theorem step163388 : Forces 14 118 15 [1,3,0,9,11,10,0,5,0,12,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step163389 : Forces 14 118 15 [1,3,14,9,11,10,0,5,0,12,7,6,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step163390 : Forces 14 118 15 [1,3,0,9,11,10,14,5,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step163391 : Forces 14 118 15 [1,3,0,9,11,10,0,5,14,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step137304 : Forces 14 118 14 [1,3,0,9,11,10,0,5,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step163388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163390⟩, True.intro⟩, step163391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94868 : Forces 14 118 13 [1,3,0,9,11,10,0,5,0,12,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137304
  decide +kernel

theorem step54882 : Forces 14 118 12 [1,3,0,9,11,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94866⟩, True.intro⟩, step94867⟩, step94868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94869 : Forces 14 118 13 [1,3,0,9,0,10,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94870 : Forces 14 118 13 [1,3,12,9,0,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step94871 : Forces 14 118 13 [1,3,0,9,12,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step163392 : Forces 14 118 15 [1,3,0,9,0,10,11,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163393 : Forces 14 118 15 [1,3,14,9,0,10,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step186492 : Forces 14 118 19 [1,3,0,9,14,10,11,5,12,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186493 : Forces 14 118 19 [1,3,18,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step186494 : Forces 14 118 19 [1,3,0,9,14,10,11,5,12,18,7,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step185175 : Forces 14 118 18 [1,3,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step186492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181408 : Forces 14 118 17 [1,3,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step185175
  decide +kernel

theorem step174792 : Forces 14 118 16 [1,3,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step181408
  decide +kernel

theorem step163394 : Forces 14 118 15 [1,3,0,9,14,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174792
  decide +kernel

theorem step163395 : Forces 14 118 15 [1,3,0,9,0,10,11,5,12,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step137305 : Forces 14 118 14 [1,3,0,9,0,10,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163393⟩, True.intro⟩, step163394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94872 : Forces 14 118 13 [1,3,0,9,0,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137305
  decide +kernel

theorem step94873 : Forces 14 118 13 [1,3,0,9,0,10,11,5,0,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step54883 : Forces 14 118 12 [1,3,0,9,0,10,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94870⟩, True.intro⟩, step94871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94872⟩, step94873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94874 : Forces 14 118 13 [1,3,0,9,0,10,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94875 : Forces 14 118 13 [1,3,12,9,0,10,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163396 : Forces 14 118 15 [1,3,0,9,12,10,0,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163397 : Forces 14 118 15 [1,3,14,9,12,10,0,5,11,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x365a9229482641cc),(2,p 0xa52841ce)] ?_
  decide +kernel

theorem step185176 : Forces 14 118 18 [1,3,0,9,12,10,14,5,11,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185177 : Forces 14 118 18 [1,3,17,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step185178 : Forces 14 118 18 [1,3,0,9,12,10,14,5,11,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181409 : Forces 14 118 17 [1,3,0,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step185176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174793 : Forces 14 118 16 [1,3,0,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181409
  decide +kernel

theorem step163398 : Forces 14 118 15 [1,3,0,9,12,10,14,5,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174793
  decide +kernel

theorem step163399 : Forces 14 118 15 [1,3,0,9,12,10,0,5,11,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step137306 : Forces 14 118 14 [1,3,0,9,12,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163398⟩, True.intro⟩, True.intro⟩, step163399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94876 : Forces 14 118 13 [1,3,0,9,12,10,0,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137306
  decide +kernel

theorem step163400 : Forces 14 118 15 [1,3,0,9,0,10,12,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163401 : Forces 14 118 15 [1,3,14,9,0,10,12,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step186495 : Forces 14 118 19 [1,3,0,9,14,10,12,5,11,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186496 : Forces 14 118 19 [1,3,18,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step186497 : Forces 14 118 19 [1,3,0,9,14,10,12,5,11,18,7,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step185179 : Forces 14 118 18 [1,3,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step186495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181410 : Forces 14 118 17 [1,3,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step185179
  decide +kernel

theorem step174794 : Forces 14 118 16 [1,3,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181410
  decide +kernel

theorem step163402 : Forces 14 118 15 [1,3,0,9,14,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174794
  decide +kernel

theorem step163403 : Forces 14 118 15 [1,3,0,9,0,10,12,5,11,14,7,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step137307 : Forces 14 118 14 [1,3,0,9,0,10,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163401⟩, True.intro⟩, step163402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94877 : Forces 14 118 13 [1,3,0,9,0,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137307
  decide +kernel

theorem step94878 : Forces 14 118 13 [1,3,0,9,0,10,0,5,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54884 : Forces 14 118 12 [1,3,0,9,0,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step94874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94875⟩, True.intro⟩, step94876⟩, True.intro⟩, step94877⟩, True.intro⟩, True.intro⟩, step94878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54885 : Forces 14 118 12 [1,3,0,9,0,10,0,5,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29682 : Forces 14 118 11 [1,3,0,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54881⟩, True.intro⟩, step54882⟩, True.intro⟩, step54883⟩, True.intro⟩, step54884⟩, step54885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29683 : Forces 14 118 11 [1,3,0,9,0,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29684 : Forces 14 118 11 [1,3,0,9,0,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step29685 : Forces 14 118 11 [1,3,0,9,0,0,0,5,0,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1729282689e314824418820c2)] ?_
  decide +kernel

theorem step15944 : Forces 14 118 10 [1,3,0,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step29679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29680⟩, True.intro⟩, step29681⟩, step29682⟩, step29683⟩, True.intro⟩, step29684⟩, step29685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29686 : Forces 14 118 11 [1,3,0,0,9,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step29687 : Forces 14 118 11 [1,3,10,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step54886 : Forces 14 118 12 [1,3,0,10,9,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54887 : Forces 14 118 12 [1,3,11,10,9,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94879 : Forces 14 118 13 [1,3,0,10,9,11,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94880 : Forces 14 118 13 [1,3,12,10,9,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163404 : Forces 14 118 15 [1,3,0,10,9,11,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163405 : Forces 14 118 15 [1,3,14,10,9,11,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step163406 : Forces 14 118 15 [1,3,0,10,9,11,12,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step181411 : Forces 14 118 17 [1,3,0,10,9,11,12,5,0,14,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181412 : Forces 14 118 17 [1,3,16,10,9,11,12,5,0,14,7,6,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step181413 : Forces 14 118 17 [1,3,0,10,9,11,12,5,16,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step174795 : Forces 14 118 16 [1,3,0,10,9,11,12,5,0,14,7,6,2] [] Required := by
  refine splitGap ?_ step181411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163407 : Forces 14 118 15 [1,3,0,10,9,11,12,5,0,14,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174795
  decide +kernel

theorem step137308 : Forces 14 118 14 [1,3,0,10,9,11,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163406⟩, step163407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94881 : Forces 14 118 13 [1,3,0,10,9,11,12,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137308
  decide +kernel

theorem step163408 : Forces 14 118 15 [1,3,0,10,9,11,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163409 : Forces 14 118 15 [1,3,14,10,9,11,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163410 : Forces 14 118 15 [1,3,0,10,9,11,14,5,12,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step163411 : Forces 14 118 15 [1,3,0,10,9,11,0,5,12,14,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step137309 : Forces 14 118 14 [1,3,0,10,9,11,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163410⟩, True.intro⟩, True.intro⟩, step163411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94882 : Forces 14 118 13 [1,3,0,10,9,11,0,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137309
  decide +kernel

theorem step94883 : Forces 14 118 13 [1,3,0,10,9,11,0,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54888 : Forces 14 118 12 [1,3,0,10,9,11,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94881⟩, True.intro⟩, step94882⟩, step94883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94884 : Forces 14 118 13 [1,3,0,10,9,0,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94885 : Forces 14 118 13 [1,3,12,10,9,0,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163412 : Forces 14 118 15 [1,3,0,10,9,12,11,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163413 : Forces 14 118 15 [1,3,14,10,9,12,11,5,0,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step163414 : Forces 14 118 15 [1,3,0,10,9,12,11,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step163415 : Forces 14 118 15 [1,3,0,10,9,12,11,5,0,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137310 : Forces 14 118 14 [1,3,0,10,9,12,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163414⟩, step163415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94886 : Forces 14 118 13 [1,3,0,10,9,12,11,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137310
  decide +kernel

theorem step94887 : Forces 14 118 13 [1,3,0,10,9,0,11,5,12,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step94888 : Forces 14 118 13 [1,3,0,10,9,0,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54889 : Forces 14 118 12 [1,3,0,10,9,0,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94885⟩, True.intro⟩, True.intro⟩, step94886⟩, True.intro⟩, True.intro⟩, step94887⟩, step94888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94889 : Forces 14 118 13 [1,3,0,10,9,0,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step94890 : Forces 14 118 13 [1,3,12,10,9,0,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163416 : Forces 14 118 15 [1,3,0,10,9,12,0,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163417 : Forces 14 118 15 [1,3,14,10,9,12,0,5,11,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x365a9229482641cc),(2,p 0xa52841ce)] ?_
  decide +kernel

theorem step163418 : Forces 14 118 15 [1,3,0,10,9,12,14,5,11,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step163419 : Forces 14 118 15 [1,3,0,10,9,12,0,5,11,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137311 : Forces 14 118 14 [1,3,0,10,9,12,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163418⟩, True.intro⟩, True.intro⟩, step163419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94891 : Forces 14 118 13 [1,3,0,10,9,12,0,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137311
  decide +kernel

theorem step94892 : Forces 14 118 13 [1,3,0,10,9,0,12,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step94893 : Forces 14 118 13 [1,3,0,10,9,0,0,5,11,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54890 : Forces 14 118 12 [1,3,0,10,9,0,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step94889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94890⟩, True.intro⟩, True.intro⟩, step94891⟩, step94892⟩, True.intro⟩, True.intro⟩, step94893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94894 : Forces 14 118 13 [1,3,0,10,9,0,0,5,0,11,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step94895 : Forces 14 118 13 [1,3,12,10,9,0,0,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163420 : Forces 14 118 15 [1,3,0,10,9,12,0,5,0,11,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step163421 : Forces 14 118 15 [1,3,14,10,9,12,0,5,0,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step163422 : Forces 14 118 15 [1,3,0,10,9,12,14,5,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step163423 : Forces 14 118 15 [1,3,0,10,9,12,0,5,14,11,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step137312 : Forces 14 118 14 [1,3,0,10,9,12,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step163420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163422⟩, True.intro⟩, step163423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94896 : Forces 14 118 13 [1,3,0,10,9,12,0,5,0,11,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137312
  decide +kernel

theorem step163424 : Forces 14 118 15 [1,3,0,10,9,0,12,5,0,11,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163425 : Forces 14 118 15 [1,3,14,10,9,0,12,5,0,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step163426 : Forces 14 118 15 [1,3,0,10,9,14,12,5,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step163427 : Forces 14 118 15 [1,3,0,10,9,0,12,5,14,11,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step137313 : Forces 14 118 14 [1,3,0,10,9,0,12,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step163424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163425⟩, True.intro⟩, True.intro⟩, step163426⟩, True.intro⟩, True.intro⟩, step163427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94897 : Forces 14 118 13 [1,3,0,10,9,0,12,5,0,11,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137313
  decide +kernel

theorem step94898 : Forces 14 118 13 [1,3,0,10,9,0,0,5,12,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step54891 : Forces 14 118 12 [1,3,0,10,9,0,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step94894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94895⟩, True.intro⟩, True.intro⟩, step94896⟩, step94897⟩, True.intro⟩, step94898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29688 : Forces 14 118 11 [1,3,0,10,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54887⟩, True.intro⟩, True.intro⟩, step54888⟩, step54889⟩, True.intro⟩, step54890⟩, step54891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54892 : Forces 14 118 12 [1,3,0,0,9,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step54893 : Forces 14 118 12 [1,3,11,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step94899 : Forces 14 118 13 [1,3,0,11,9,10,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94900 : Forces 14 118 13 [1,3,12,11,9,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163428 : Forces 14 118 15 [1,3,0,11,9,10,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163429 : Forces 14 118 15 [1,3,14,11,9,10,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step163430 : Forces 14 118 15 [1,3,0,11,9,10,12,5,14,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step163431 : Forces 14 118 15 [1,3,0,11,9,10,12,5,0,14,7,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step137314 : Forces 14 118 14 [1,3,0,11,9,10,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163430⟩, step163431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94901 : Forces 14 118 13 [1,3,0,11,9,10,12,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137314
  decide +kernel

theorem step163432 : Forces 14 118 15 [1,3,0,11,9,10,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163433 : Forces 14 118 15 [1,3,14,11,9,10,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163434 : Forces 14 118 15 [1,3,0,11,9,10,14,5,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step163435 : Forces 14 118 15 [1,3,0,11,9,10,0,5,12,14,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step137315 : Forces 14 118 14 [1,3,0,11,9,10,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step163432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163434⟩, True.intro⟩, True.intro⟩, step163435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94902 : Forces 14 118 13 [1,3,0,11,9,10,0,5,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137315
  decide +kernel

theorem step94903 : Forces 14 118 13 [1,3,0,11,9,10,0,5,0,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54894 : Forces 14 118 12 [1,3,0,11,9,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step94899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94901⟩, True.intro⟩, step94902⟩, step94903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54895 : Forces 14 118 12 [1,3,0,0,9,10,11,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step94904 : Forces 14 118 13 [1,3,0,0,9,10,0,5,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step94905 : Forces 14 118 13 [1,3,12,0,9,10,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163436 : Forces 14 118 15 [1,3,0,12,9,10,0,5,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163437 : Forces 14 118 15 [1,3,14,12,9,10,0,5,11,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x365a9229482641cc),(2,p 0xa52841ce)] ?_
  decide +kernel

theorem step163438 : Forces 14 118 15 [1,3,0,12,9,10,14,5,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step163439 : Forces 14 118 15 [1,3,0,12,9,10,0,5,11,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step137316 : Forces 14 118 14 [1,3,0,12,9,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step163436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163438⟩, True.intro⟩, True.intro⟩, step163439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94906 : Forces 14 118 13 [1,3,0,12,9,10,0,5,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step137316
  decide +kernel

theorem step94907 : Forces 14 118 13 [1,3,0,0,9,10,12,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step94908 : Forces 14 118 13 [1,3,0,0,9,10,0,5,11,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54896 : Forces 14 118 12 [1,3,0,0,9,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step94904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94905⟩, step94906⟩, True.intro⟩, True.intro⟩, step94907⟩, True.intro⟩, True.intro⟩, step94908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54897 : Forces 14 118 12 [1,3,0,0,9,10,0,5,0,11,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step29689 : Forces 14 118 11 [1,3,0,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step54892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54893⟩, step54894⟩, True.intro⟩, True.intro⟩, step54895⟩, True.intro⟩, step54896⟩, step54897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29690 : Forces 14 118 11 [1,3,0,0,9,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29691 : Forces 14 118 11 [1,3,0,0,9,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step29692 : Forces 14 118 11 [1,3,0,0,9,0,0,5,0,10,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step15945 : Forces 14 118 10 [1,3,0,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step29686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29687⟩, step29688⟩, True.intro⟩, step29689⟩, step29690⟩, True.intro⟩, step29691⟩, step29692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
