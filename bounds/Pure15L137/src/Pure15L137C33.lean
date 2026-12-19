import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3901 : Forces 15 137 11 [1,3,0,0,0,0,0,5,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step3902 : Forces 15 137 11 [1,3,10,0,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step8768 : Forces 15 137 12 [1,3,0,10,0,0,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step8769 : Forces 15 137 12 [1,3,11,10,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17663 : Forces 15 137 13 [1,3,0,10,11,0,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step17664 : Forces 15 137 13 [1,3,12,10,11,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35339 : Forces 15 137 15 [1,3,0,10,11,12,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35340 : Forces 15 137 15 [1,3,14,10,11,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35341 : Forces 15 137 15 [1,3,0,10,11,12,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35342 : Forces 15 137 15 [1,3,0,10,11,12,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step35343 : Forces 15 137 15 [1,3,0,10,11,12,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step28715 : Forces 15 137 14 [1,3,0,10,11,12,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35341⟩, True.intro⟩, step35342⟩, True.intro⟩, step35343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17665 : Forces 15 137 13 [1,3,0,10,11,12,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28715
  decide +kernel

theorem step17666 : Forces 15 137 13 [1,3,0,10,11,0,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17667 : Forces 15 137 13 [1,3,0,10,11,0,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step17668 : Forces 15 137 13 [1,3,0,10,11,0,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step8770 : Forces 15 137 12 [1,3,0,10,11,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17664⟩, True.intro⟩, True.intro⟩, step17665⟩, step17666⟩, True.intro⟩, step17667⟩, True.intro⟩, step17668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17669 : Forces 15 137 13 [1,3,0,10,0,11,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17670 : Forces 15 137 13 [1,3,12,10,0,11,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35344 : Forces 15 137 15 [1,3,0,10,12,11,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35345 : Forces 15 137 15 [1,3,14,10,12,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35346 : Forces 15 137 15 [1,3,0,10,12,11,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35347 : Forces 15 137 15 [1,3,0,10,12,11,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step35348 : Forces 15 137 15 [1,3,0,10,12,11,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step28716 : Forces 15 137 14 [1,3,0,10,12,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35346⟩, True.intro⟩, step35347⟩, True.intro⟩, step35348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17671 : Forces 15 137 13 [1,3,0,10,12,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28716
  decide +kernel

theorem step17672 : Forces 15 137 13 [1,3,0,10,0,11,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step35349 : Forces 15 137 15 [1,3,0,10,0,11,0,5,12,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35350 : Forces 15 137 15 [1,3,14,10,0,11,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step40434 : Forces 15 137 17 [1,3,0,10,14,11,0,5,12,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40435 : Forces 15 137 17 [1,3,16,10,14,11,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step40436 : Forces 15 137 17 [1,3,0,10,14,11,16,5,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step40437 : Forces 15 137 17 [1,3,0,10,14,11,0,5,12,9,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step38523 : Forces 15 137 16 [1,3,0,10,14,11,0,5,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step40434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35351 : Forces 15 137 15 [1,3,0,10,14,11,0,5,12,9,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38523
  decide +kernel

theorem step35352 : Forces 15 137 15 [1,3,0,10,0,11,14,5,12,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35353 : Forces 15 137 15 [1,3,0,10,0,11,0,5,12,9,14,7,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step28717 : Forces 15 137 14 [1,3,0,10,0,11,0,5,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35350⟩, True.intro⟩, step35351⟩, True.intro⟩, step35352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17673 : Forces 15 137 13 [1,3,0,10,0,11,0,5,12,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28717
  decide +kernel

theorem step17674 : Forces 15 137 13 [1,3,0,10,0,11,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8771 : Forces 15 137 12 [1,3,0,10,0,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17670⟩, True.intro⟩, step17671⟩, True.intro⟩, step17672⟩, True.intro⟩, step17673⟩, True.intro⟩, step17674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8772 : Forces 15 137 12 [1,3,0,10,0,0,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(390,p 0x74e5a8c96940a49caa239482c518828c2),(519,p 0x74e5a8b94940a49c9a239482c518828c2),(43,p 0x74c5a8a94940a49c89a294824418820c2),(260,p 0x64b5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step8773 : Forces 15 137 12 [1,3,0,10,0,0,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 10000 [(317,p 0x74e5a872d235682aaa6414834618830c2),(80,p 0x74e5a862d22d682a9a239482c518828c2),(635,p 0x1d316a2689a314824418820c2),(555,p 0x2d6b2269629481c318818c2),(794,p 0x79a294a)] ?_
  decide +kernel

theorem step8774 : Forces 15 137 12 [1,3,0,10,0,0,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step3903 : Forces 15 137 11 [1,3,0,10,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step8768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8769⟩, True.intro⟩, step8770⟩, step8771⟩, step8772⟩, True.intro⟩, step8773⟩, True.intro⟩, step8774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8775 : Forces 15 137 12 [1,3,0,0,10,0,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8776 : Forces 15 137 12 [1,3,11,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17675 : Forces 15 137 13 [1,3,0,11,10,0,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step17676 : Forces 15 137 13 [1,3,12,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35354 : Forces 15 137 15 [1,3,0,11,10,12,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35355 : Forces 15 137 15 [1,3,14,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35356 : Forces 15 137 15 [1,3,0,11,10,12,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step40438 : Forces 15 137 17 [1,3,0,11,10,12,0,5,14,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40439 : Forces 15 137 17 [1,3,16,11,10,12,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step40440 : Forces 15 137 17 [1,3,0,11,10,12,16,5,14,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 10 28 ?_
  decide +kernel

theorem step40441 : Forces 15 137 17 [1,3,0,11,10,12,0,5,14,9,16,7,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step38524 : Forces 15 137 16 [1,3,0,11,10,12,0,5,14,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step40438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35357 : Forces 15 137 15 [1,3,0,11,10,12,0,5,14,9,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38524
  decide +kernel

theorem step35358 : Forces 15 137 15 [1,3,0,11,10,12,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step28718 : Forces 15 137 14 [1,3,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35356⟩, True.intro⟩, step35357⟩, True.intro⟩, step35358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17677 : Forces 15 137 13 [1,3,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28718
  decide +kernel

theorem step17678 : Forces 15 137 13 [1,3,0,11,10,0,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17679 : Forces 15 137 13 [1,3,0,11,10,0,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step17680 : Forces 15 137 13 [1,3,0,11,10,0,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step8777 : Forces 15 137 12 [1,3,0,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17676⟩, True.intro⟩, True.intro⟩, step17677⟩, step17678⟩, True.intro⟩, step17679⟩, True.intro⟩, step17680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17681 : Forces 15 137 13 [1,3,0,0,10,11,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17682 : Forces 15 137 13 [1,3,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35359 : Forces 15 137 15 [1,3,0,12,10,11,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35360 : Forces 15 137 15 [1,3,14,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35361 : Forces 15 137 15 [1,3,0,12,10,11,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step35362 : Forces 15 137 15 [1,3,0,12,10,11,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step35363 : Forces 15 137 15 [1,3,0,12,10,11,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step28719 : Forces 15 137 14 [1,3,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35361⟩, True.intro⟩, step35362⟩, True.intro⟩, step35363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17683 : Forces 15 137 13 [1,3,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28719
  decide +kernel

theorem step35364 : Forces 15 137 15 [1,3,0,0,10,11,12,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step35365 : Forces 15 137 15 [1,3,14,0,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step35366 : Forces 15 137 15 [1,3,0,14,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35367 : Forces 15 137 15 [1,3,0,0,10,11,12,5,14,9,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step35368 : Forces 15 137 15 [1,3,0,0,10,11,12,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step28720 : Forces 15 137 14 [1,3,0,0,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35365⟩, step35366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35367⟩, True.intro⟩, step35368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17684 : Forces 15 137 13 [1,3,0,0,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28720
  decide +kernel

theorem step17685 : Forces 15 137 13 [1,3,0,0,10,11,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step17686 : Forces 15 137 13 [1,3,0,0,10,11,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step8778 : Forces 15 137 12 [1,3,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17682⟩, step17683⟩, True.intro⟩, True.intro⟩, step17684⟩, True.intro⟩, step17685⟩, True.intro⟩, step17686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8779 : Forces 15 137 12 [1,3,0,0,10,0,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8b96940a49c990628f2c518828c2),(477,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step8780 : Forces 15 137 12 [1,3,0,0,10,0,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 9999 [(238,p 0x74e5a872d239682ea94629334618830c2),(79,p 0x74e5a872d239682ea92629134618830c2),(318,p 0x74e5a862d22d682a990628d2c518828c2),(1111,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8781 : Forces 15 137 12 [1,3,0,0,10,0,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3904 : Forces 15 137 11 [1,3,0,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step8775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8776⟩, step8777⟩, True.intro⟩, step8778⟩, step8779⟩, True.intro⟩, step8780⟩, True.intro⟩, step8781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8782 : Forces 15 137 12 [1,3,0,0,0,10,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8783 : Forces 15 137 12 [1,3,11,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17687 : Forces 15 137 13 [1,3,0,11,0,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17688 : Forces 15 137 13 [1,3,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35369 : Forces 15 137 15 [1,3,0,11,12,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35370 : Forces 15 137 15 [1,3,14,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35371 : Forces 15 137 15 [1,3,0,11,12,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35372 : Forces 15 137 15 [1,3,0,11,12,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step35373 : Forces 15 137 15 [1,3,0,11,12,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step28721 : Forces 15 137 14 [1,3,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35371⟩, True.intro⟩, step35372⟩, True.intro⟩, step35373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17689 : Forces 15 137 13 [1,3,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28721
  decide +kernel

theorem step17690 : Forces 15 137 13 [1,3,0,11,0,10,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step35374 : Forces 15 137 15 [1,3,0,11,0,10,0,5,12,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35375 : Forces 15 137 15 [1,3,14,11,0,10,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step40442 : Forces 15 137 17 [1,3,0,11,14,10,0,5,12,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40443 : Forces 15 137 17 [1,3,16,11,14,10,0,5,12,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2641cc),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step40444 : Forces 15 137 17 [1,3,0,11,14,10,16,5,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step40445 : Forces 15 137 17 [1,3,0,11,14,10,0,5,12,9,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step38525 : Forces 15 137 16 [1,3,0,11,14,10,0,5,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step40442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35376 : Forces 15 137 15 [1,3,0,11,14,10,0,5,12,9,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38525
  decide +kernel

theorem step35377 : Forces 15 137 15 [1,3,0,11,0,10,14,5,12,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35378 : Forces 15 137 15 [1,3,0,11,0,10,0,5,12,9,14,7,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step28722 : Forces 15 137 14 [1,3,0,11,0,10,0,5,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35375⟩, True.intro⟩, step35376⟩, True.intro⟩, step35377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17691 : Forces 15 137 13 [1,3,0,11,0,10,0,5,12,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28722
  decide +kernel

theorem step17692 : Forces 15 137 13 [1,3,0,11,0,10,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8784 : Forces 15 137 12 [1,3,0,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17688⟩, True.intro⟩, step17689⟩, True.intro⟩, step17690⟩, True.intro⟩, step17691⟩, True.intro⟩, step17692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17693 : Forces 15 137 13 [1,3,0,0,11,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17694 : Forces 15 137 13 [1,3,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35379 : Forces 15 137 15 [1,3,0,12,11,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35380 : Forces 15 137 15 [1,3,14,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35381 : Forces 15 137 15 [1,3,0,12,11,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35382 : Forces 15 137 15 [1,3,0,12,11,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step35383 : Forces 15 137 15 [1,3,0,12,11,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step28723 : Forces 15 137 14 [1,3,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35381⟩, True.intro⟩, step35382⟩, True.intro⟩, step35383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17695 : Forces 15 137 13 [1,3,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28723
  decide +kernel

theorem step35384 : Forces 15 137 15 [1,3,0,0,11,10,12,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step35385 : Forces 15 137 15 [1,3,14,0,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step35386 : Forces 15 137 15 [1,3,0,14,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35387 : Forces 15 137 15 [1,3,0,0,11,10,12,5,14,9,0,7,6,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step35388 : Forces 15 137 15 [1,3,0,0,11,10,12,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 8 10 13 27 ?_
  decide +kernel

theorem step28724 : Forces 15 137 14 [1,3,0,0,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35385⟩, step35386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35387⟩, True.intro⟩, step35388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17696 : Forces 15 137 13 [1,3,0,0,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28724
  decide +kernel

theorem step17697 : Forces 15 137 13 [1,3,0,0,11,10,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step17698 : Forces 15 137 13 [1,3,0,0,11,10,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step8785 : Forces 15 137 12 [1,3,0,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17694⟩, step17695⟩, True.intro⟩, True.intro⟩, step17696⟩, True.intro⟩, step17697⟩, True.intro⟩, step17698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8786 : Forces 15 137 12 [1,3,0,0,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(333,p 0x74e5a8b94940a49c4a4c44f2c518828c2),(667,p 0x74d5a8a94940a49c4a4c44d24418820c2),(333,p 0x3a62d454a4a04a4e3cd24418820c2),(334,p 0x2d6b2a4a5034b1c318818c2)] ?_
  decide +kernel

theorem step8787 : Forces 15 137 12 [1,3,0,0,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 9997 [(286,p 0x74e5a872d239682e51cc4d134618830c2),(285,p 0x74e5a872d235682a51cc4d134618830c2),(858,p 0xb5ac41ce2c91c318818c2),(571,p 0x739c59218c6)] ?_
  decide +kernel

theorem step8788 : Forces 15 137 12 [1,3,0,0,0,10,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3905 : Forces 15 137 11 [1,3,0,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step8782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8783⟩, step8784⟩, step8785⟩, True.intro⟩, step8786⟩, True.intro⟩, step8787⟩, True.intro⟩, step8788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3906 : Forces 15 137 11 [1,3,0,0,0,0,10,5,0,9,0,7,6,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3907 : Forces 15 137 11 [1,3,0,0,0,0,0,5,10,9,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step3908 : Forces 15 137 11 [1,3,0,0,0,0,0,5,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x325a5055344f34518828c2),(2,p 0x2e52504d13cd24418820c2),(2,p 0x2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1966 : Forces 15 137 10 [1,3,0,0,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step3901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3902⟩, step3903⟩, step3904⟩, step3905⟩, step3906⟩, True.intro⟩, step3907⟩, True.intro⟩, step3908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1967 : Forces 15 137 10 [1,3,0,0,0,0,0,5,0,0,9,7,6,2] [] Required := by
  refine priced 50 [(1,p 0xeba62505554cf34618830c2),(1,p 0xeb2525055344f2c518828c2),(1,p 0xeb2525055344d2c518828c2),(2,p 0xcaa52504d13cd24418820c2),(1,p 0xaaa4a5044f34b24318818c2),(1,p 0xaaa4a5044f34b1c318818c2),(1,p 0x5494a479a59218c6)] ?_
  decide +kernel

theorem step406 : Forces 15 137 7 [1,3,0,0,0,0,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0x3aebae98a49755344f34518828c2),(2,p 0x3aebab96a4954d13cd24418820c2),(2,p 0x3aeaea94a49344f3491c318818c2),(3,p 0x735a)] ?_
  decide +kernel

theorem step407 : Forces 15 137 7 [1,3,6,0,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(149,p 0x1d75d74c524baeaa678c41862083102),(123,p 0x1d75d74c524baa9a278c41862083102),(124,p 0x1d75d74c524baa9a278c41852082902),(248,p 0x1d75d64b524aaa99e68a41852082902),(148,p 0x1d75d64b524aa689e58a41842082102),(495,p 0x1d7595ca5249a279a48841842082102),(1238,p 0x1d657294a2279a294a)] ?_
  decide +kernel

theorem step408 : Forces 15 137 7 [1,3,0,6,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d74e524caaaa6414834618830c2),(2,p 0x1d75d6cc524aaa99e39482c518828c2),(1,p 0x1d75d5cb524aa689e314824418820c2),(1,p 0x1d75b5ca524aa689a314824418820c2)] ?_
  decide +kernel

end Pure15L137
