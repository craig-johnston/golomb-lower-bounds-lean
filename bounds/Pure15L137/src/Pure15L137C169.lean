import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5722 : Forces 15 137 11 [1,3,0,0,0,0,0,6,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step5723 : Forces 15 137 11 [1,3,10,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step13123 : Forces 15 137 12 [1,3,0,10,0,0,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step13124 : Forces 15 137 12 [1,3,11,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23652 : Forces 15 137 13 [1,3,0,10,11,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23653 : Forces 15 137 13 [1,3,12,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36970 : Forces 15 137 15 [1,3,0,10,11,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36971 : Forces 15 137 15 [1,3,14,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36972 : Forces 15 137 15 [1,3,0,10,11,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step36973 : Forces 15 137 15 [1,3,0,10,11,12,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step36974 : Forces 15 137 15 [1,3,0,10,11,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step31999 : Forces 15 137 14 [1,3,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36972⟩, True.intro⟩, step36973⟩, True.intro⟩, step36974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23654 : Forces 15 137 13 [1,3,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31999
  decide +kernel

theorem step23655 : Forces 15 137 13 [1,3,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23656 : Forces 15 137 13 [1,3,0,10,11,0,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step23657 : Forces 15 137 13 [1,3,0,10,11,0,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step13125 : Forces 15 137 12 [1,3,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23653⟩, True.intro⟩, True.intro⟩, step23654⟩, step23655⟩, True.intro⟩, step23656⟩, True.intro⟩, step23657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23658 : Forces 15 137 13 [1,3,0,10,0,11,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23659 : Forces 15 137 13 [1,3,12,10,0,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36975 : Forces 15 137 15 [1,3,0,10,12,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36976 : Forces 15 137 15 [1,3,14,10,12,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36977 : Forces 15 137 15 [1,3,0,10,12,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step36978 : Forces 15 137 15 [1,3,0,10,12,11,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step36979 : Forces 15 137 15 [1,3,0,10,12,11,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step32000 : Forces 15 137 14 [1,3,0,10,12,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36977⟩, True.intro⟩, step36978⟩, True.intro⟩, step36979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23660 : Forces 15 137 13 [1,3,0,10,12,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32000
  decide +kernel

theorem step23661 : Forces 15 137 13 [1,3,0,10,0,11,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36980 : Forces 15 137 15 [1,3,0,10,0,11,0,6,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36981 : Forces 15 137 15 [1,3,14,10,0,11,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step41275 : Forces 15 137 17 [1,3,0,10,14,11,0,6,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41276 : Forces 15 137 17 [1,3,16,10,14,11,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1d2d6a2641cc)] ?_
  decide +kernel

theorem step41277 : Forces 15 137 17 [1,3,0,10,14,11,16,6,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 10 27 ?_
  decide +kernel

theorem step41278 : Forces 15 137 17 [1,3,0,10,14,11,0,6,12,9,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step39520 : Forces 15 137 16 [1,3,0,10,14,11,0,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36982 : Forces 15 137 15 [1,3,0,10,14,11,0,6,12,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39520
  decide +kernel

theorem step36983 : Forces 15 137 15 [1,3,0,10,0,11,14,6,12,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step36984 : Forces 15 137 15 [1,3,0,10,0,11,0,6,12,9,14,8,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step32001 : Forces 15 137 14 [1,3,0,10,0,11,0,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36981⟩, True.intro⟩, step36982⟩, True.intro⟩, step36983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23662 : Forces 15 137 13 [1,3,0,10,0,11,0,6,12,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32001
  decide +kernel

theorem step23663 : Forces 15 137 13 [1,3,0,10,0,11,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13126 : Forces 15 137 12 [1,3,0,10,0,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23659⟩, True.intro⟩, step23660⟩, True.intro⟩, step23661⟩, True.intro⟩, step23662⟩, True.intro⟩, step23663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23664 : Forces 15 137 13 [1,3,0,10,0,0,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step23665 : Forces 15 137 13 [1,3,12,10,0,0,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23666 : Forces 15 137 13 [1,3,0,10,12,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23667 : Forces 15 137 13 [1,3,0,10,0,12,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step23668 : Forces 15 137 13 [1,3,0,10,0,0,11,6,12,9,0,8,5,2] [] Required := by
  refine priced 10002 [(556,p 0x1d396a18b48b5a09a239482c518828c2),(740,p 0x74b5a889a294824418820c2),(185,p 0xb5ac69629481c318818c2),(1852,p 0x1a294a)] ?_
  decide +kernel

theorem step23669 : Forces 15 137 13 [1,3,0,10,0,0,11,6,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step13127 : Forces 15 137 12 [1,3,0,10,0,0,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23665⟩, True.intro⟩, step23666⟩, step23667⟩, True.intro⟩, True.intro⟩, step23668⟩, True.intro⟩, step23669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23670 : Forces 15 137 13 [1,3,0,10,0,0,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step23671 : Forces 15 137 13 [1,3,12,10,0,0,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23672 : Forces 15 137 13 [1,3,0,10,12,0,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a72d4316916b4154c831431882c518828c2),(834,p 0x2d6b22318c1c318818c2),(833,p 0x1e318c),(1667,p 0x318c)] ?_
  decide +kernel

theorem step36985 : Forces 15 137 15 [1,3,0,10,0,12,0,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36986 : Forces 15 137 15 [1,3,14,10,0,12,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step36987 : Forces 15 137 15 [1,3,0,10,14,12,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 10 26 ?_
  decide +kernel

theorem step36988 : Forces 15 137 15 [1,3,0,10,0,12,14,6,11,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36989 : Forces 15 137 15 [1,3,0,10,0,12,0,6,11,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step32002 : Forces 15 137 14 [1,3,0,10,0,12,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36986⟩, True.intro⟩, step36987⟩, True.intro⟩, step36988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23673 : Forces 15 137 13 [1,3,0,10,0,12,0,6,11,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32002
  decide +kernel

theorem step23674 : Forces 15 137 13 [1,3,0,10,0,0,12,6,11,9,0,8,5,2] [] Required := by
  refine priced 10002 [(556,p 0x1d396a18b48b5a09a239482c518828c2),(740,p 0x74b5a889a294824418820c2),(185,p 0xb5ac69629481c318818c2),(1852,p 0x1a294a)] ?_
  decide +kernel

theorem step23675 : Forces 15 137 13 [1,3,0,10,0,0,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step13128 : Forces 15 137 12 [1,3,0,10,0,0,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23671⟩, True.intro⟩, step23672⟩, step23673⟩, step23674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13129 : Forces 15 137 12 [1,3,0,10,0,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5724 : Forces 15 137 11 [1,3,0,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13124⟩, True.intro⟩, step13125⟩, step13126⟩, step13127⟩, True.intro⟩, step13128⟩, True.intro⟩, step13129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13130 : Forces 15 137 12 [1,3,0,0,10,0,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step13131 : Forces 15 137 12 [1,3,11,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23676 : Forces 15 137 13 [1,3,0,11,10,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23677 : Forces 15 137 13 [1,3,12,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36990 : Forces 15 137 15 [1,3,0,11,10,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36991 : Forces 15 137 15 [1,3,14,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36992 : Forces 15 137 15 [1,3,0,11,10,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step41279 : Forces 15 137 17 [1,3,0,11,10,12,0,6,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41280 : Forces 15 137 17 [1,3,16,11,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step41281 : Forces 15 137 17 [1,3,0,11,10,12,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step41282 : Forces 15 137 17 [1,3,0,11,10,12,0,6,14,9,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step39521 : Forces 15 137 16 [1,3,0,11,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36993 : Forces 15 137 15 [1,3,0,11,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39521
  decide +kernel

theorem step36994 : Forces 15 137 15 [1,3,0,11,10,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step32003 : Forces 15 137 14 [1,3,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36992⟩, True.intro⟩, step36993⟩, True.intro⟩, step36994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23678 : Forces 15 137 13 [1,3,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32003
  decide +kernel

theorem step23679 : Forces 15 137 13 [1,3,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step23680 : Forces 15 137 13 [1,3,0,11,10,0,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step23681 : Forces 15 137 13 [1,3,0,11,10,0,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step13132 : Forces 15 137 12 [1,3,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23677⟩, True.intro⟩, True.intro⟩, step23678⟩, step23679⟩, True.intro⟩, step23680⟩, True.intro⟩, step23681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23682 : Forces 15 137 13 [1,3,0,0,10,11,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23683 : Forces 15 137 13 [1,3,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36995 : Forces 15 137 15 [1,3,0,12,10,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36996 : Forces 15 137 15 [1,3,14,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36997 : Forces 15 137 15 [1,3,0,12,10,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step41283 : Forces 15 137 17 [1,3,0,12,10,11,0,6,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41284 : Forces 15 137 17 [1,3,16,12,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step41285 : Forces 15 137 17 [1,3,0,12,10,11,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step41286 : Forces 15 137 17 [1,3,0,12,10,11,0,6,14,9,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step39522 : Forces 15 137 16 [1,3,0,12,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36998 : Forces 15 137 15 [1,3,0,12,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39522
  decide +kernel

theorem step36999 : Forces 15 137 15 [1,3,0,12,10,11,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step32004 : Forces 15 137 14 [1,3,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36997⟩, True.intro⟩, step36998⟩, True.intro⟩, step36999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23684 : Forces 15 137 13 [1,3,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32004
  decide +kernel

theorem step37000 : Forces 15 137 15 [1,3,0,0,10,11,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37001 : Forces 15 137 15 [1,3,14,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step37002 : Forces 15 137 15 [1,3,0,14,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37003 : Forces 15 137 15 [1,3,0,0,10,11,12,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step37004 : Forces 15 137 15 [1,3,0,0,10,11,12,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step32005 : Forces 15 137 14 [1,3,0,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37001⟩, step37002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37003⟩, True.intro⟩, step37004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23685 : Forces 15 137 13 [1,3,0,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32005
  decide +kernel

theorem step23686 : Forces 15 137 13 [1,3,0,0,10,11,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step23687 : Forces 15 137 13 [1,3,0,0,10,11,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step13133 : Forces 15 137 12 [1,3,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23683⟩, step23684⟩, True.intro⟩, True.intro⟩, step23685⟩, True.intro⟩, step23686⟩, True.intro⟩, step23687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23688 : Forces 15 137 13 [1,3,0,0,10,0,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step23689 : Forces 15 137 13 [1,3,12,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23690 : Forces 15 137 13 [1,3,0,12,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step37005 : Forces 15 137 15 [1,3,0,0,10,12,11,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37006 : Forces 15 137 15 [1,3,14,0,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step37007 : Forces 15 137 15 [1,3,0,14,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37008 : Forces 15 137 15 [1,3,0,0,10,12,11,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step37009 : Forces 15 137 15 [1,3,0,0,10,12,11,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step32006 : Forces 15 137 14 [1,3,0,0,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37006⟩, step37007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37008⟩, True.intro⟩, step37009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23691 : Forces 15 137 13 [1,3,0,0,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32006
  decide +kernel

theorem step23692 : Forces 15 137 13 [1,3,0,0,10,0,11,6,12,9,0,8,5,2] [] Required := by
  refine priced 9996 [(128,p 0x1d396a18b48b5a0a92628f2c518828c2),(257,p 0x1d396a18b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628d2c518828c2),(641,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step23693 : Forces 15 137 13 [1,3,0,0,10,0,11,6,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step13134 : Forces 15 137 12 [1,3,0,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23689⟩, step23690⟩, True.intro⟩, step23691⟩, True.intro⟩, True.intro⟩, step23692⟩, True.intro⟩, step23693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13135 : Forces 15 137 12 [1,3,0,0,10,0,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 10005 [(253,p 0x74e5a872d239682ea94629334618830c2),(50,p 0x74e5a872d235682aa92629134618830c2),(354,p 0x74e5a862d22d682a990628d2c518828c2),(1060,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13136 : Forces 15 137 12 [1,3,0,0,10,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5725 : Forces 15 137 11 [1,3,0,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13131⟩, step13132⟩, True.intro⟩, step13133⟩, step13134⟩, True.intro⟩, step13135⟩, True.intro⟩, step13136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13137 : Forces 15 137 12 [1,3,0,0,0,10,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step13138 : Forces 15 137 12 [1,3,11,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23694 : Forces 15 137 13 [1,3,0,11,0,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23695 : Forces 15 137 13 [1,3,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37010 : Forces 15 137 15 [1,3,0,11,12,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37011 : Forces 15 137 15 [1,3,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d316a2a52504c839839ca)] ?_
  decide +kernel

theorem step41287 : Forces 15 137 17 [1,3,0,11,12,10,14,6,0,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41288 : Forces 15 137 17 [1,3,16,11,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step41289 : Forces 15 137 17 [1,3,0,11,12,10,14,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step41290 : Forces 15 137 17 [1,3,0,11,12,10,14,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39523 : Forces 15 137 16 [1,3,0,11,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41289⟩, True.intro⟩, step41290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37012 : Forces 15 137 15 [1,3,0,11,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39523
  decide +kernel

theorem step37013 : Forces 15 137 15 [1,3,0,11,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step37014 : Forces 15 137 15 [1,3,0,11,12,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step32007 : Forces 15 137 14 [1,3,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37012⟩, True.intro⟩, step37013⟩, True.intro⟩, step37014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23696 : Forces 15 137 13 [1,3,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32007
  decide +kernel

theorem step23697 : Forces 15 137 13 [1,3,0,11,0,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step37015 : Forces 15 137 15 [1,3,0,11,0,10,0,6,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37016 : Forces 15 137 15 [1,3,14,11,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step41291 : Forces 15 137 17 [1,3,0,11,14,10,0,6,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41292 : Forces 15 137 17 [1,3,16,11,14,10,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step42306 : Forces 15 137 18 [1,3,0,11,14,10,16,6,12,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42307 : Forces 15 137 18 [1,3,17,11,14,10,16,6,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42308 : Forces 15 137 18 [1,3,0,11,14,10,16,6,12,9,17,8,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step41293 : Forces 15 137 17 [1,3,0,11,14,10,16,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41294 : Forces 15 137 17 [1,3,0,11,14,10,0,6,12,9,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step39524 : Forces 15 137 16 [1,3,0,11,14,10,0,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37017 : Forces 15 137 15 [1,3,0,11,14,10,0,6,12,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39524
  decide +kernel

theorem step41295 : Forces 15 137 17 [1,3,0,11,0,10,14,6,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41296 : Forces 15 137 17 [1,3,16,11,0,10,14,6,12,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step41297 : Forces 15 137 17 [1,3,0,11,16,10,14,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step41298 : Forces 15 137 17 [1,3,0,11,0,10,14,6,12,9,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39525 : Forces 15 137 16 [1,3,0,11,0,10,14,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41296⟩, True.intro⟩, step41297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37018 : Forces 15 137 15 [1,3,0,11,0,10,14,6,12,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39525
  decide +kernel

theorem step37019 : Forces 15 137 15 [1,3,0,11,0,10,0,6,12,9,14,8,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step32008 : Forces 15 137 14 [1,3,0,11,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37016⟩, True.intro⟩, step37017⟩, True.intro⟩, step37018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23698 : Forces 15 137 13 [1,3,0,11,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32008
  decide +kernel

theorem step23699 : Forces 15 137 13 [1,3,0,11,0,10,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13139 : Forces 15 137 12 [1,3,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23695⟩, True.intro⟩, step23696⟩, True.intro⟩, step23697⟩, True.intro⟩, step23698⟩, True.intro⟩, step23699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23700 : Forces 15 137 13 [1,3,0,0,11,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23701 : Forces 15 137 13 [1,3,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37020 : Forces 15 137 15 [1,3,0,12,11,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37021 : Forces 15 137 15 [1,3,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d316a2a52504c839839ca)] ?_
  decide +kernel

theorem step41299 : Forces 15 137 17 [1,3,0,12,11,10,14,6,0,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41300 : Forces 15 137 17 [1,3,16,12,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step42309 : Forces 15 137 18 [1,3,0,12,11,10,14,6,16,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42310 : Forces 15 137 18 [1,3,17,12,11,10,14,6,16,9,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step42311 : Forces 15 137 18 [1,3,0,12,11,10,14,6,16,9,17,8,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step41301 : Forces 15 137 17 [1,3,0,12,11,10,14,6,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41302 : Forces 15 137 17 [1,3,0,12,11,10,14,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39526 : Forces 15 137 16 [1,3,0,12,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41301⟩, True.intro⟩, step41302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37022 : Forces 15 137 15 [1,3,0,12,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39526
  decide +kernel

theorem step37023 : Forces 15 137 15 [1,3,0,12,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step37024 : Forces 15 137 15 [1,3,0,12,11,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step32009 : Forces 15 137 14 [1,3,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37022⟩, True.intro⟩, step37023⟩, True.intro⟩, step37024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23702 : Forces 15 137 13 [1,3,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32009
  decide +kernel

theorem step37025 : Forces 15 137 15 [1,3,0,0,11,10,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37026 : Forces 15 137 15 [1,3,14,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step41303 : Forces 15 137 17 [1,3,0,14,11,10,12,6,0,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41304 : Forces 15 137 17 [1,3,16,14,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step41305 : Forces 15 137 17 [1,3,0,14,11,10,12,6,16,9,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step41306 : Forces 15 137 17 [1,3,0,14,11,10,12,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 33 ?_
  decide +kernel

theorem step39527 : Forces 15 137 16 [1,3,0,14,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41305⟩, True.intro⟩, step41306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37027 : Forces 15 137 15 [1,3,0,14,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39527
  decide +kernel

theorem step37028 : Forces 15 137 15 [1,3,0,0,11,10,12,6,14,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d396a16b48d24418820c2),(1429,p 0x16b5891c318818c2),(2857,p 0x2108)] ?_
  decide +kernel

theorem step37029 : Forces 15 137 15 [1,3,0,0,11,10,12,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step32010 : Forces 15 137 14 [1,3,0,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37026⟩, step37027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37028⟩, True.intro⟩, step37029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23703 : Forces 15 137 13 [1,3,0,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32010
  decide +kernel

theorem step23704 : Forces 15 137 13 [1,3,0,0,11,10,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step23705 : Forces 15 137 13 [1,3,0,0,11,10,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step13140 : Forces 15 137 12 [1,3,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23701⟩, step23702⟩, True.intro⟩, True.intro⟩, step23703⟩, True.intro⟩, step23704⟩, True.intro⟩, step23705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23706 : Forces 15 137 13 [1,3,0,0,0,10,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step23707 : Forces 15 137 13 [1,3,12,0,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23708 : Forces 15 137 13 [1,3,0,12,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step37030 : Forces 15 137 15 [1,3,0,0,12,10,11,6,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37031 : Forces 15 137 15 [1,3,14,0,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step41307 : Forces 15 137 17 [1,3,0,14,12,10,11,6,0,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41308 : Forces 15 137 17 [1,3,16,14,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step41309 : Forces 15 137 17 [1,3,0,14,12,10,11,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step41310 : Forces 15 137 17 [1,3,0,14,12,10,11,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 33 ?_
  decide +kernel

theorem step39528 : Forces 15 137 16 [1,3,0,14,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step41307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41309⟩, True.intro⟩, step41310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37032 : Forces 15 137 15 [1,3,0,14,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39528
  decide +kernel

theorem step37033 : Forces 15 137 15 [1,3,0,0,12,10,11,6,14,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d396a16b48d24418820c2),(1429,p 0x16b5891c318818c2),(2857,p 0x2108)] ?_
  decide +kernel

theorem step37034 : Forces 15 137 15 [1,3,0,0,12,10,11,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 8 10 13 27 ?_
  decide +kernel

theorem step32011 : Forces 15 137 14 [1,3,0,0,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37031⟩, step37032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37033⟩, True.intro⟩, step37034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23709 : Forces 15 137 13 [1,3,0,0,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32011
  decide +kernel

theorem step23710 : Forces 15 137 13 [1,3,0,0,0,10,11,6,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step23711 : Forces 15 137 13 [1,3,0,0,0,10,11,6,0,9,12,8,5,2] [] Required := by
  refine collision 5 8 10 14 27 ?_
  decide +kernel

theorem step13141 : Forces 15 137 12 [1,3,0,0,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23707⟩, step23708⟩, step23709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23710⟩, True.intro⟩, step23711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23712 : Forces 15 137 13 [1,3,0,0,0,10,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23713 : Forces 15 137 13 [1,3,12,0,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37035 : Forces 15 137 15 [1,3,0,12,0,10,0,6,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37036 : Forces 15 137 15 [1,3,14,12,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step37037 : Forces 15 137 15 [1,3,0,12,14,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step37038 : Forces 15 137 15 [1,3,0,12,0,10,14,6,11,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37039 : Forces 15 137 15 [1,3,0,12,0,10,0,6,11,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step32012 : Forces 15 137 14 [1,3,0,12,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step37035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37036⟩, True.intro⟩, step37037⟩, True.intro⟩, step37038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23714 : Forces 15 137 13 [1,3,0,12,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step32012
  decide +kernel

theorem step23715 : Forces 15 137 13 [1,3,0,0,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23716 : Forces 15 137 13 [1,3,0,0,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step23717 : Forces 15 137 13 [1,3,0,0,0,10,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step13142 : Forces 15 137 12 [1,3,0,0,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23713⟩, step23714⟩, step23715⟩, True.intro⟩, step23716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13143 : Forces 15 137 12 [1,3,0,0,0,10,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5726 : Forces 15 137 11 [1,3,0,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13138⟩, step13139⟩, step13140⟩, True.intro⟩, step13141⟩, True.intro⟩, step13142⟩, True.intro⟩, step13143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13144 : Forces 15 137 12 [1,3,0,0,0,0,10,6,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d2814939344f34518828c2),(2,p 0xe96b51729281293913cd24418820c2),(2,p 0xb5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step13145 : Forces 15 137 12 [1,3,11,0,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step13146 : Forces 15 137 12 [1,3,0,11,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x74e5a8b96940a49c9a239482c518828c2),(334,p 0x74e5a8b94940a49c9a239482c518828c2),(333,p 0x74c5a8a94940949c89a314824418820c2),(333,p 0x74b5a8a94940949c89a294824418820c2),(1000,p 0x25291a294a)] ?_
  decide +kernel

theorem step23718 : Forces 15 137 13 [1,3,0,0,11,0,10,6,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step23719 : Forces 15 137 13 [1,3,12,0,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23720 : Forces 15 137 13 [1,3,0,12,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step23721 : Forces 15 137 13 [1,3,0,0,11,12,10,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(541,p 0x1d396a2e5250292712930f2c518828c2),(540,p 0x1d396a2e5250292712930d2c418820c2),(270,p 0xb5aca9294091c318818c2),(541,p 0x25291218c6)] ?_
  decide +kernel

theorem step23722 : Forces 15 137 13 [1,3,0,0,11,0,10,6,12,9,0,8,5,2] [] Required := by
  refine priced 9996 [(128,p 0x1d396a18b48b5a0a92628f2c518828c2),(257,p 0x1d396a18b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628d2c518828c2),(641,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step23723 : Forces 15 137 13 [1,3,0,0,11,0,10,6,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step13147 : Forces 15 137 12 [1,3,0,0,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step23718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23719⟩, step23720⟩, True.intro⟩, step23721⟩, True.intro⟩, True.intro⟩, step23722⟩, True.intro⟩, step23723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13148 : Forces 15 137 12 [1,3,0,0,0,11,10,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(435,p 0x74e5a8b94940a49c4a4c44f2c518828c2),(652,p 0x74e5a8b94940a49c4a4c44d2c418820c2),(217,p 0x2d6b264a502c91c318818c2),(870,p 0x94a459218c6)] ?_
  decide +kernel

theorem step13149 : Forces 15 137 12 [1,3,0,0,0,0,10,6,11,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d22d6816b3954d12c518828c2),(4,p 0x16b58f2cb1c318818c2),(1,p 0x16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step13150 : Forces 15 137 12 [1,3,0,0,0,0,10,6,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d2814939344f34518828c2),(2,p 0x1729281293913cd24418820c2),(2,p 0xa92940f3491c318818c2)] ?_
  decide +kernel

theorem step5727 : Forces 15 137 11 [1,3,0,0,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13145⟩, step13146⟩, step13147⟩, step13148⟩, True.intro⟩, True.intro⟩, step13149⟩, True.intro⟩, step13150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5728 : Forces 15 137 11 [1,3,0,0,0,0,0,6,10,9,0,8,5,2] [] Required := by
  refine priced 9999 [(331,p 0xe9cb50e5a472d05d54d134618830c2),(66,p 0xe9cb50e5a472d05d54d134518828c2),(133,p 0xe9cb50c5a45ad05533cd2c518828c2),(132,p 0x3a5ad44d134b24418820c2),(1126,p 0x5ad63cd2c91c318818c2),(1589,p 0x1e6962108)] ?_
  decide +kernel

theorem step5729 : Forces 15 137 11 [1,3,0,0,0,0,0,6,0,9,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x325a5055344f34518828c2),(2,p 0x2e52504d13cd24418820c2),(2,p 0x2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2497 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step5722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5723⟩, step5724⟩, step5725⟩, step5726⟩, step5727⟩, True.intro⟩, step5728⟩, True.intro⟩, step5729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2498 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,0,9,8,5,2] [] Required := by
  refine priced 10000 [(119,p 0xeba72505d34d134518828c2),(357,p 0xeb25a5055344f34518828c2),(119,p 0xeb25a5055344f2c518828c2),(238,p 0xbae52504d13cd24418820c2),(119,p 0xbaa4a504cf34b24318818c2),(477,p 0xba64a5044f34b24318818c2),(119,p 0xba64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step1499 : Forces 15 137 9 [1,3,0,0,0,0,0,0,6,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0xebae98a49755344f34518828c2),(2,p 0xebab96a4954d13cd24418820c2),(2,p 0xeaea94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step1500 : Forces 15 137 9 [1,3,8,0,0,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195ca52889e6962108)] ?_
  decide +kernel

theorem step2499 : Forces 15 137 10 [1,3,0,8,0,0,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa9a2394834518828c2),(2,p 0x75d5cb524aa689e314824418820c2),(2,p 0x1d5d529492689e314a1c318818c2)] ?_
  decide +kernel

end Pure15L137
