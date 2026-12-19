import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21350 : Forces 14 118 10 [1,6,0,0,0,0,0,4,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step21351 : Forces 14 118 10 [1,6,9,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b5494a089e6962106),(1428,p 0x154c94a089a6962106),(1429,p 0x5532528226962108)] ?_
  decide +kernel

theorem step39875 : Forces 14 118 11 [1,6,0,9,0,0,0,4,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step39876 : Forces 14 118 11 [1,6,10,9,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(714,p 0xdaa52504d13c62902946),(715,p 0x6d529282679a2948),(1428,p 0x5532528226962948)] ?_
  decide +kernel

theorem step124313 : Forces 14 118 13 [1,6,0,9,10,0,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124314 : Forces 14 118 13 [1,6,12,9,10,0,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step171722 : Forces 14 118 15 [1,6,0,9,10,12,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171723 : Forces 14 118 15 [1,6,14,9,10,12,0,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a041ce)] ?_
  decide +kernel

theorem step179792 : Forces 14 118 16 [1,6,0,9,10,12,14,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179793 : Forces 14 118 16 [1,6,15,9,10,12,14,4,0,0,8,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step179794 : Forces 14 118 16 [1,6,0,9,10,12,14,4,15,0,8,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179795 : Forces 14 118 16 [1,6,0,9,10,12,14,4,0,15,8,3,2] [] Required := by
  refine collision 5 7 9 12 26 ?_
  decide +kernel

theorem step171724 : Forces 14 118 15 [1,6,0,9,10,12,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step179792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179794⟩, step179795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179796 : Forces 14 118 16 [1,6,0,9,10,12,0,4,14,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179797 : Forces 14 118 16 [1,6,15,9,10,12,0,4,14,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step179798 : Forces 14 118 16 [1,6,0,9,10,12,15,4,14,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step184319 : Forces 14 118 17 [1,6,0,9,10,12,0,4,14,15,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step184320 : Forces 14 118 17 [1,6,16,9,10,12,0,4,14,15,8,3,2] [] Required := by
  refine collision 0 3 9 11 23 ?_
  decide +kernel

theorem step184321 : Forces 14 118 17 [1,6,0,9,10,12,16,4,14,15,8,3,2] [] Required := by
  refine collision 5 7 9 13 28 ?_
  decide +kernel

theorem step179799 : Forces 14 118 16 [1,6,0,9,10,12,0,4,14,15,8,3,2] [] Required := by
  refine splitGap ?_ step184319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171725 : Forces 14 118 15 [1,6,0,9,10,12,0,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step179796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179798⟩, True.intro⟩, True.intro⟩, step179799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171726 : Forces 14 118 15 [1,6,0,9,10,12,0,4,0,14,8,3,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step156494 : Forces 14 118 14 [1,6,0,9,10,12,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step171722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171724⟩, True.intro⟩, step171725⟩, step171726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124315 : Forces 14 118 13 [1,6,0,9,10,12,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156494
  decide +kernel

theorem step124316 : Forces 14 118 13 [1,6,0,9,10,0,12,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x2a992940631818c6),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step124317 : Forces 14 118 13 [1,6,0,9,10,0,0,4,12,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa4154c8314398834518828c2),(1,p 0x294a22318c24318818c2),(2,p 0x529444631818c6)] ?_
  decide +kernel

theorem step124318 : Forces 14 118 13 [1,6,0,9,10,0,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a089a318a24318818c2),(2,p 0x25291e318c)] ?_
  decide +kernel

theorem step76419 : Forces 14 118 12 [1,6,0,9,10,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124314⟩, True.intro⟩, True.intro⟩, step124315⟩, step124316⟩, True.intro⟩, step124317⟩, step124318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39877 : Forces 14 118 11 [1,6,0,9,10,0,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76419
  decide +kernel

theorem step124319 : Forces 14 118 13 [1,6,0,9,0,10,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step124320 : Forces 14 118 13 [1,6,12,9,0,10,0,4,0,0,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step171727 : Forces 14 118 15 [1,6,0,9,12,10,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171728 : Forces 14 118 15 [1,6,14,9,12,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step179800 : Forces 14 118 16 [1,6,0,9,12,10,14,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179801 : Forces 14 118 16 [1,6,15,9,12,10,14,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step184322 : Forces 14 118 17 [1,6,0,9,12,10,14,4,15,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184323 : Forces 14 118 17 [1,6,16,9,12,10,14,4,15,0,8,3,2] [] Required := by
  refine collision 1 5 5 9 43 ?_
  decide +kernel

theorem step184324 : Forces 14 118 17 [1,6,0,9,12,10,14,4,15,16,8,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step179802 : Forces 14 118 16 [1,6,0,9,12,10,14,4,15,0,8,3,2] [] Required := by
  refine splitGap ?_ step184322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179803 : Forces 14 118 16 [1,6,0,9,12,10,14,4,0,15,8,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step171729 : Forces 14 118 15 [1,6,0,9,12,10,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step179800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179802⟩, step179803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179804 : Forces 14 118 16 [1,6,0,9,12,10,0,4,14,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179805 : Forces 14 118 16 [1,6,15,9,12,10,0,4,14,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step184325 : Forces 14 118 17 [1,6,0,9,12,10,15,4,14,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184326 : Forces 14 118 17 [1,6,16,9,12,10,15,4,14,0,8,3,2] [] Required := by
  refine collision 1 5 5 9 43 ?_
  decide +kernel

theorem step184327 : Forces 14 118 17 [1,6,0,9,12,10,15,4,14,16,8,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step179806 : Forces 14 118 16 [1,6,0,9,12,10,15,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step184325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184328 : Forces 14 118 17 [1,6,0,9,12,10,0,4,14,15,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step184329 : Forces 14 118 17 [1,6,16,9,12,10,0,4,14,15,8,3,2] [] Required := by
  refine collision 0 3 9 11 23 ?_
  decide +kernel

theorem step184330 : Forces 14 118 17 [1,6,0,9,12,10,16,4,14,15,8,3,2] [] Required := by
  refine collision 5 7 9 12 26 ?_
  decide +kernel

theorem step179807 : Forces 14 118 16 [1,6,0,9,12,10,0,4,14,15,8,3,2] [] Required := by
  refine splitGap ?_ step184328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171730 : Forces 14 118 15 [1,6,0,9,12,10,0,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step179804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179806⟩, True.intro⟩, True.intro⟩, step179807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171731 : Forces 14 118 15 [1,6,0,9,12,10,0,4,0,14,8,3,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step156495 : Forces 14 118 14 [1,6,0,9,12,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step171727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171729⟩, True.intro⟩, step171730⟩, step171731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124321 : Forces 14 118 13 [1,6,0,9,12,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156495
  decide +kernel

theorem step124322 : Forces 14 118 13 [1,6,0,9,0,10,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step124323 : Forces 14 118 13 [1,6,0,9,0,10,0,4,12,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step124324 : Forces 14 118 13 [1,6,0,9,0,10,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a294824318818c2)] ?_
  decide +kernel

theorem step76420 : Forces 14 118 12 [1,6,0,9,0,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124320⟩, True.intro⟩, step124321⟩, True.intro⟩, step124322⟩, True.intro⟩, step124323⟩, step124324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39878 : Forces 14 118 11 [1,6,0,9,0,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76420
  decide +kernel

theorem step39879 : Forces 14 118 11 [1,6,0,9,0,0,10,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0xaa64a5034529418c6),(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step39880 : Forces 14 118 11 [1,6,0,9,0,0,0,4,10,0,8,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a9235482a9a231482c518828c2),(1539,p 0x1134529418c6),(1538,p 0x34529418c6)] ?_
  decide +kernel

theorem step39881 : Forces 14 118 11 [1,6,0,9,0,0,0,4,0,10,8,3,2] [] Required := by
  refine priced 10000 [(196,p 0x1b35282e9a241482c518828c2),(980,p 0x1529282689e314824418820c2),(589,p 0x1529282279a294824318818c2),(392,p 0x1a294a)] ?_
  decide +kernel

theorem step21352 : Forces 14 118 10 [1,6,0,9,0,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step39875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39876⟩, True.intro⟩, step39877⟩, step39878⟩, step39879⟩, True.intro⟩, step39880⟩, step39881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39882 : Forces 14 118 11 [1,6,0,0,9,0,0,4,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step39883 : Forces 14 118 11 [1,6,10,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0x32a9294113463142908),(1,p 0x2e99294113463142908),(1,p 0x2a99294113463142908),(1,p 0xa9294913463142908)] ?_
  decide +kernel

theorem step124325 : Forces 14 118 13 [1,6,0,10,9,0,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124326 : Forces 14 118 13 [1,6,12,10,9,0,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step171732 : Forces 14 118 15 [1,6,0,10,9,12,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171733 : Forces 14 118 15 [1,6,14,10,9,12,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step179808 : Forces 14 118 16 [1,6,0,10,9,12,14,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179809 : Forces 14 118 16 [1,6,15,10,9,12,14,4,0,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step179810 : Forces 14 118 16 [1,6,0,10,9,12,14,4,15,0,8,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179811 : Forces 14 118 16 [1,6,0,10,9,12,14,4,0,15,8,3,2] [] Required := by
  refine collision 5 7 9 12 26 ?_
  decide +kernel

theorem step171734 : Forces 14 118 15 [1,6,0,10,9,12,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step179808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179810⟩, step179811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179812 : Forces 14 118 16 [1,6,0,10,9,12,0,4,14,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179813 : Forces 14 118 16 [1,6,15,10,9,12,0,4,14,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step179814 : Forces 14 118 16 [1,6,0,10,9,12,15,4,14,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step184331 : Forces 14 118 17 [1,6,0,10,9,12,0,4,14,15,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step184332 : Forces 14 118 17 [1,6,16,10,9,12,0,4,14,15,8,3,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step184333 : Forces 14 118 17 [1,6,0,10,9,12,16,4,14,15,8,3,2] [] Required := by
  refine collision 5 7 9 13 28 ?_
  decide +kernel

theorem step179815 : Forces 14 118 16 [1,6,0,10,9,12,0,4,14,15,8,3,2] [] Required := by
  refine splitGap ?_ step184331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171735 : Forces 14 118 15 [1,6,0,10,9,12,0,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step179812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179814⟩, True.intro⟩, True.intro⟩, step179815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179816 : Forces 14 118 16 [1,6,0,10,9,12,0,4,0,14,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179817 : Forces 14 118 16 [1,6,15,10,9,12,0,4,0,14,8,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step179818 : Forces 14 118 16 [1,6,0,10,9,12,15,4,0,14,8,3,2] [] Required := by
  refine collision 5 7 9 13 27 ?_
  decide +kernel

theorem step179819 : Forces 14 118 16 [1,6,0,10,9,12,0,4,15,14,8,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step171736 : Forces 14 118 15 [1,6,0,10,9,12,0,4,0,14,8,3,2] [] Required := by
  refine splitGap ?_ step179816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179818⟩, True.intro⟩, step179819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156496 : Forces 14 118 14 [1,6,0,10,9,12,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step171732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171734⟩, True.intro⟩, step171735⟩, step171736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124327 : Forces 14 118 13 [1,6,0,10,9,12,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156496
  decide +kernel

theorem step124328 : Forces 14 118 13 [1,6,0,10,9,0,12,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x2a992940631818c6),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step124329 : Forces 14 118 13 [1,6,0,10,9,0,0,4,12,0,8,3,2] [] Required := by
  refine priced 10001 [(625,p 0x1b35491aa4154c8314398834518828c2),(938,p 0x294a22318c1c318818c2),(937,p 0x529444631818c6)] ?_
  decide +kernel

theorem step124330 : Forces 14 118 13 [1,6,0,10,9,0,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a089a318a24318818c2),(2,p 0x25291e318c)] ?_
  decide +kernel

theorem step76421 : Forces 14 118 12 [1,6,0,10,9,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124326⟩, True.intro⟩, True.intro⟩, step124327⟩, step124328⟩, True.intro⟩, step124329⟩, step124330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39884 : Forces 14 118 11 [1,6,0,10,9,0,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76421
  decide +kernel

theorem step124331 : Forces 14 118 13 [1,6,0,0,9,10,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124332 : Forces 14 118 13 [1,6,12,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step171737 : Forces 14 118 15 [1,6,0,12,9,10,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171738 : Forces 14 118 15 [1,6,14,12,9,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step179820 : Forces 14 118 16 [1,6,0,12,9,10,14,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179821 : Forces 14 118 16 [1,6,15,12,9,10,14,4,0,0,8,3,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step179822 : Forces 14 118 16 [1,6,0,12,9,10,14,4,15,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179823 : Forces 14 118 16 [1,6,0,12,9,10,14,4,0,15,8,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step171739 : Forces 14 118 15 [1,6,0,12,9,10,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step179820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179822⟩, step179823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179824 : Forces 14 118 16 [1,6,0,12,9,10,0,4,14,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179825 : Forces 14 118 16 [1,6,15,12,9,10,0,4,14,0,8,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step179826 : Forces 14 118 16 [1,6,0,12,9,10,15,4,14,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step184334 : Forces 14 118 17 [1,6,0,12,9,10,0,4,14,15,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step184335 : Forces 14 118 17 [1,6,16,12,9,10,0,4,14,15,8,3,2] [] Required := by
  refine collision 2 4 9 13 28 ?_
  decide +kernel

theorem step184336 : Forces 14 118 17 [1,6,0,12,9,10,16,4,14,15,8,3,2] [] Required := by
  refine collision 5 7 9 12 26 ?_
  decide +kernel

theorem step179827 : Forces 14 118 16 [1,6,0,12,9,10,0,4,14,15,8,3,2] [] Required := by
  refine splitGap ?_ step184334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171740 : Forces 14 118 15 [1,6,0,12,9,10,0,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step179824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179826⟩, True.intro⟩, True.intro⟩, step179827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179828 : Forces 14 118 16 [1,6,0,12,9,10,0,4,0,14,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179829 : Forces 14 118 16 [1,6,15,12,9,10,0,4,0,14,8,3,2] [] Required := by
  refine collision 2 4 9 13 27 ?_
  decide +kernel

theorem step179830 : Forces 14 118 16 [1,6,0,12,9,10,15,4,0,14,8,3,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step179831 : Forces 14 118 16 [1,6,0,12,9,10,0,4,15,14,8,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step171741 : Forces 14 118 15 [1,6,0,12,9,10,0,4,0,14,8,3,2] [] Required := by
  refine splitGap ?_ step179828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179830⟩, True.intro⟩, step179831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156497 : Forces 14 118 14 [1,6,0,12,9,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step171737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171739⟩, True.intro⟩, step171740⟩, step171741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124333 : Forces 14 118 13 [1,6,0,12,9,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156497
  decide +kernel

theorem step124334 : Forces 14 118 13 [1,6,0,0,9,10,12,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x55325281218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step124335 : Forces 14 118 13 [1,6,0,0,9,10,0,4,12,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x529420e71218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step124336 : Forces 14 118 13 [1,6,0,0,9,10,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a0890730b1c318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step76422 : Forces 14 118 12 [1,6,0,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124332⟩, step124333⟩, True.intro⟩, True.intro⟩, step124334⟩, True.intro⟩, step124335⟩, step124336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39885 : Forces 14 118 11 [1,6,0,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76422
  decide +kernel

theorem step39886 : Forces 14 118 11 [1,6,0,0,9,0,10,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0xaa64a5018c61218c6),(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step39887 : Forces 14 118 11 [1,6,0,0,9,0,0,4,10,0,8,3,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9235482a990628d2c518828c2),(1177,p 0x294a2268c628b1c318818c2),(1176,p 0x529444d18c51618c6)] ?_
  decide +kernel

theorem step39888 : Forces 14 118 11 [1,6,0,0,9,0,0,4,0,10,8,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21353 : Forces 14 118 10 [1,6,0,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step39882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39883⟩, step39884⟩, True.intro⟩, step39885⟩, step39886⟩, True.intro⟩, step39887⟩, step39888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39889 : Forces 14 118 11 [1,6,0,0,0,9,0,4,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step39890 : Forces 14 118 11 [1,6,10,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x36a94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(417,p 0x36a92941120e61a58841842082102),(417,p 0x2e992940f1ce61a2108),(1666,p 0x2a992940f1ce61a2108),(417,p 0xaa64a501ce71a2108),(417,p 0xaa64a501ce7162108)] ?_
  decide +kernel

theorem step124337 : Forces 14 118 13 [1,6,0,10,0,9,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step124338 : Forces 14 118 13 [1,6,12,10,0,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a92941120e61a3148),(476,p 0x2a99294111ce61a2948),(476,p 0x2a992940839c314a),(1905,p 0x2a992940739c294a)] ?_
  decide +kernel

theorem step171742 : Forces 14 118 15 [1,6,0,10,12,9,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171743 : Forces 14 118 15 [1,6,14,10,12,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step179832 : Forces 14 118 16 [1,6,0,10,12,9,14,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179833 : Forces 14 118 16 [1,6,15,10,12,9,14,4,0,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step184337 : Forces 14 118 17 [1,6,0,10,12,9,14,4,15,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184338 : Forces 14 118 17 [1,6,16,10,12,9,14,4,15,0,8,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step184339 : Forces 14 118 17 [1,6,0,10,12,9,14,4,15,16,8,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step179834 : Forces 14 118 16 [1,6,0,10,12,9,14,4,15,0,8,3,2] [] Required := by
  refine splitGap ?_ step184337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179835 : Forces 14 118 16 [1,6,0,10,12,9,14,4,0,15,8,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step171744 : Forces 14 118 15 [1,6,0,10,12,9,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step179832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179834⟩, step179835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179836 : Forces 14 118 16 [1,6,0,10,12,9,0,4,14,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179837 : Forces 14 118 16 [1,6,15,10,12,9,0,4,14,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step184340 : Forces 14 118 17 [1,6,0,10,12,9,15,4,14,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184341 : Forces 14 118 17 [1,6,16,10,12,9,15,4,14,0,8,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step184342 : Forces 14 118 17 [1,6,0,10,12,9,15,4,14,16,8,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step179838 : Forces 14 118 16 [1,6,0,10,12,9,15,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step184340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184343 : Forces 14 118 17 [1,6,0,10,12,9,0,4,14,15,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step184344 : Forces 14 118 17 [1,6,16,10,12,9,0,4,14,15,8,3,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step184345 : Forces 14 118 17 [1,6,0,10,12,9,16,4,14,15,8,3,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step179839 : Forces 14 118 16 [1,6,0,10,12,9,0,4,14,15,8,3,2] [] Required := by
  refine splitGap ?_ step184343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171745 : Forces 14 118 15 [1,6,0,10,12,9,0,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step179836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179838⟩, True.intro⟩, True.intro⟩, step179839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171746 : Forces 14 118 15 [1,6,0,10,12,9,0,4,0,14,8,3,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step156498 : Forces 14 118 14 [1,6,0,10,12,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step171742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171744⟩, True.intro⟩, step171745⟩, step171746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124339 : Forces 14 118 13 [1,6,0,10,12,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156498
  decide +kernel

theorem step124340 : Forces 14 118 13 [1,6,0,10,0,9,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step124341 : Forces 14 118 13 [1,6,0,10,0,9,0,4,12,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step124342 : Forces 14 118 13 [1,6,0,10,0,9,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a294824318818c2)] ?_
  decide +kernel

theorem step76423 : Forces 14 118 12 [1,6,0,10,0,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124338⟩, True.intro⟩, step124339⟩, True.intro⟩, step124340⟩, True.intro⟩, step124341⟩, step124342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39891 : Forces 14 118 11 [1,6,0,10,0,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76423
  decide +kernel

theorem step124343 : Forces 14 118 13 [1,6,0,0,10,9,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124344 : Forces 14 118 13 [1,6,12,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step171747 : Forces 14 118 15 [1,6,0,12,10,9,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171748 : Forces 14 118 15 [1,6,14,12,10,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a041ce)] ?_
  decide +kernel

theorem step179840 : Forces 14 118 16 [1,6,0,12,10,9,14,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179841 : Forces 14 118 16 [1,6,15,12,10,9,14,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step179842 : Forces 14 118 16 [1,6,0,12,10,9,14,4,15,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179843 : Forces 14 118 16 [1,6,0,12,10,9,14,4,0,15,8,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step171749 : Forces 14 118 15 [1,6,0,12,10,9,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step179840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179842⟩, step179843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179844 : Forces 14 118 16 [1,6,0,12,10,9,0,4,14,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179845 : Forces 14 118 16 [1,6,15,12,10,9,0,4,14,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step179846 : Forces 14 118 16 [1,6,0,12,10,9,15,4,14,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step184346 : Forces 14 118 17 [1,6,0,12,10,9,0,4,14,15,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step184347 : Forces 14 118 17 [1,6,16,12,10,9,0,4,14,15,8,3,2] [] Required := by
  refine collision 2 4 9 13 28 ?_
  decide +kernel

theorem step184348 : Forces 14 118 17 [1,6,0,12,10,9,16,4,14,15,8,3,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step179847 : Forces 14 118 16 [1,6,0,12,10,9,0,4,14,15,8,3,2] [] Required := by
  refine splitGap ?_ step184346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171750 : Forces 14 118 15 [1,6,0,12,10,9,0,4,14,0,8,3,2] [] Required := by
  refine splitGap ?_ step179844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179846⟩, True.intro⟩, True.intro⟩, step179847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171751 : Forces 14 118 15 [1,6,0,12,10,9,0,4,0,14,8,3,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step156499 : Forces 14 118 14 [1,6,0,12,10,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step171747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171749⟩, True.intro⟩, step171750⟩, step171751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124345 : Forces 14 118 13 [1,6,0,12,10,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156499
  decide +kernel

theorem step124346 : Forces 14 118 13 [1,6,0,0,10,9,12,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x55325281218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step124347 : Forces 14 118 13 [1,6,0,0,10,9,0,4,12,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x529420e71218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step124348 : Forces 14 118 13 [1,6,0,0,10,9,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a0890730b1c318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step76424 : Forces 14 118 12 [1,6,0,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124344⟩, step124345⟩, True.intro⟩, True.intro⟩, step124346⟩, True.intro⟩, step124347⟩, step124348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39892 : Forces 14 118 11 [1,6,0,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76424
  decide +kernel

theorem step39893 : Forces 14 118 11 [1,6,0,0,0,9,10,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step39894 : Forces 14 118 11 [1,6,0,0,0,9,0,4,10,0,8,3,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9235482a49cc44d2c418820c2),(2353,p 0x14a50839c59218c6),(3530,p 0x59218c6)] ?_
  decide +kernel

theorem step39895 : Forces 14 118 11 [1,6,0,0,0,9,0,4,0,10,8,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21354 : Forces 14 118 10 [1,6,0,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step39889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39890⟩, step39891⟩, step39892⟩, True.intro⟩, step39893⟩, True.intro⟩, step39894⟩, step39895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21355 : Forces 14 118 10 [1,6,0,0,0,0,9,4,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step21356 : Forces 14 118 10 [1,6,0,0,0,0,0,4,9,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step21357 : Forces 14 118 10 [1,6,0,0,0,0,0,4,0,9,8,3,2] [] Required := by
  refine priced 10000 [(357,p 0x366a5055144d2c418820c2),(1429,p 0x264a5044f34b1c318818c2),(1428,p 0x4c94a089a59218c6),(1786,p 0x1a59218c6)] ?_
  decide +kernel

theorem step11419 : Forces 14 118 9 [1,6,0,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step21350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21351⟩, step21352⟩, step21353⟩, step21354⟩, step21355⟩, True.intro⟩, step21356⟩, step21357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4829 : Forces 14 118 8 [1,0,6,0,0,0,0,4,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f1883162882),(2,p 0x36daa52504d13cd1083122082),(2,p 0xdaa99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
