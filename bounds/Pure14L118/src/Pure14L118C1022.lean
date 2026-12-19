import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42793 : Forces 14 118 11 [3,1,0,9,0,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step42794 : Forces 14 118 11 [3,1,10,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(517,p 0x36d9694154d11ca40c51852882942),(62,p 0x36b9494134511ca40a51852882942),(27,p 0x36b94941344f18a40a51852882942),(418,p 0x6d729282689e3148),(27,p 0x6d725282679e3148),(10,p 0x65325282279a3148),(99,p 0x5d325282279a2948),(275,p 0x154c94a089e314a),(89,p 0x154c94a089a314a),(10,p 0x5494a489a294a),(179,p 0x94a479a294a)] ?_
  decide +kernel

theorem step81742 : Forces 14 118 12 [3,1,0,9,10,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81743 : Forces 14 118 12 [3,1,11,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129957 : Forces 14 118 13 [3,1,0,9,10,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129958 : Forces 14 118 13 [3,1,12,9,10,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172861 : Forces 14 118 15 [3,1,0,9,10,11,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172862 : Forces 14 118 15 [3,1,14,9,10,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184703 : Forces 14 118 17 [3,1,0,9,10,11,12,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184704 : Forces 14 118 17 [3,1,16,9,10,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step184705 : Forces 14 118 17 [3,1,0,9,10,11,12,6,14,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step180381 : Forces 14 118 16 [3,1,0,9,10,11,12,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step184703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172863 : Forces 14 118 15 [3,1,0,9,10,11,12,6,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180381
  decide +kernel

theorem step172864 : Forces 14 118 15 [3,1,0,9,10,11,12,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step159127 : Forces 14 118 14 [3,1,0,9,10,11,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step172861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172863⟩, step172864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129959 : Forces 14 118 13 [3,1,0,9,10,11,12,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159127
  decide +kernel

theorem step172865 : Forces 14 118 15 [3,1,0,9,10,11,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172866 : Forces 14 118 15 [3,1,14,9,10,11,0,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184706 : Forces 14 118 17 [3,1,0,9,10,11,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184707 : Forces 14 118 17 [3,1,16,9,10,11,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step184708 : Forces 14 118 17 [3,1,0,9,10,11,14,6,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180382 : Forces 14 118 16 [3,1,0,9,10,11,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step184706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172867 : Forces 14 118 15 [3,1,0,9,10,11,14,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180382
  decide +kernel

theorem step172868 : Forces 14 118 15 [3,1,0,9,10,11,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step159128 : Forces 14 118 14 [3,1,0,9,10,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172867⟩, True.intro⟩, True.intro⟩, step172868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129960 : Forces 14 118 13 [3,1,0,9,10,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159128
  decide +kernel

theorem step129961 : Forces 14 118 13 [3,1,0,9,10,11,0,6,0,12,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81744 : Forces 14 118 12 [3,1,0,9,10,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129959⟩, True.intro⟩, step129960⟩, step129961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129962 : Forces 14 118 13 [3,1,0,9,10,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129963 : Forces 14 118 13 [3,1,12,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172869 : Forces 14 118 15 [3,1,0,9,10,12,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172870 : Forces 14 118 15 [3,1,14,9,10,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172871 : Forces 14 118 15 [3,1,0,9,10,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172872 : Forces 14 118 15 [3,1,0,9,10,12,11,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step159129 : Forces 14 118 14 [3,1,0,9,10,12,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step172869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172871⟩, step172872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129964 : Forces 14 118 13 [3,1,0,9,10,12,11,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159129
  decide +kernel

theorem step129965 : Forces 14 118 13 [3,1,0,9,10,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step129966 : Forces 14 118 13 [3,1,0,9,10,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81745 : Forces 14 118 12 [3,1,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129963⟩, True.intro⟩, True.intro⟩, step129964⟩, True.intro⟩, True.intro⟩, step129965⟩, step129966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129967 : Forces 14 118 13 [3,1,0,9,10,0,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step129968 : Forces 14 118 13 [3,1,12,9,10,0,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172873 : Forces 14 118 15 [3,1,0,9,10,12,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172874 : Forces 14 118 15 [3,1,14,9,10,12,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172875 : Forces 14 118 15 [3,1,0,9,10,12,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172876 : Forces 14 118 15 [3,1,0,9,10,12,0,6,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step159130 : Forces 14 118 14 [3,1,0,9,10,12,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172875⟩, True.intro⟩, True.intro⟩, step172876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129969 : Forces 14 118 13 [3,1,0,9,10,12,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159130
  decide +kernel

theorem step129970 : Forces 14 118 13 [3,1,0,9,10,0,12,6,11,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step129971 : Forces 14 118 13 [3,1,0,9,10,0,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step81746 : Forces 14 118 12 [3,1,0,9,10,0,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step129967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129968⟩, True.intro⟩, True.intro⟩, step129969⟩, step129970⟩, True.intro⟩, True.intro⟩, step129971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81747 : Forces 14 118 12 [3,1,0,9,10,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step42795 : Forces 14 118 11 [3,1,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81743⟩, True.intro⟩, True.intro⟩, step81744⟩, step81745⟩, True.intro⟩, step81746⟩, step81747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81748 : Forces 14 118 12 [3,1,0,9,0,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step81749 : Forces 14 118 12 [3,1,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129972 : Forces 14 118 13 [3,1,0,9,11,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129973 : Forces 14 118 13 [3,1,12,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172877 : Forces 14 118 15 [3,1,0,9,11,10,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172878 : Forces 14 118 15 [3,1,14,9,11,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172879 : Forces 14 118 15 [3,1,0,9,11,10,12,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step172880 : Forces 14 118 15 [3,1,0,9,11,10,12,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step159131 : Forces 14 118 14 [3,1,0,9,11,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step172877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172879⟩, step172880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129974 : Forces 14 118 13 [3,1,0,9,11,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159131
  decide +kernel

theorem step172881 : Forces 14 118 15 [3,1,0,9,11,10,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172882 : Forces 14 118 15 [3,1,14,9,11,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172883 : Forces 14 118 15 [3,1,0,9,11,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step172884 : Forces 14 118 15 [3,1,0,9,11,10,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step159132 : Forces 14 118 14 [3,1,0,9,11,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172883⟩, True.intro⟩, True.intro⟩, step172884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129975 : Forces 14 118 13 [3,1,0,9,11,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159132
  decide +kernel

theorem step129976 : Forces 14 118 13 [3,1,0,9,11,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81750 : Forces 14 118 12 [3,1,0,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129974⟩, True.intro⟩, step129975⟩, step129976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129977 : Forces 14 118 13 [3,1,0,9,0,10,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step129978 : Forces 14 118 13 [3,1,12,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129979 : Forces 14 118 13 [3,1,0,9,12,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172885 : Forces 14 118 15 [3,1,0,9,0,10,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172886 : Forces 14 118 15 [3,1,14,9,0,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184709 : Forces 14 118 17 [3,1,0,9,14,10,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184710 : Forces 14 118 17 [3,1,16,9,14,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step184711 : Forces 14 118 17 [3,1,0,9,14,10,11,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step180383 : Forces 14 118 16 [3,1,0,9,14,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step184709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172887 : Forces 14 118 15 [3,1,0,9,14,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180383
  decide +kernel

theorem step172888 : Forces 14 118 15 [3,1,0,9,0,10,11,6,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159133 : Forces 14 118 14 [3,1,0,9,0,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172886⟩, True.intro⟩, step172887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129980 : Forces 14 118 13 [3,1,0,9,0,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159133
  decide +kernel

theorem step129981 : Forces 14 118 13 [3,1,0,9,0,10,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step81751 : Forces 14 118 12 [3,1,0,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129978⟩, True.intro⟩, step129979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129980⟩, step129981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129982 : Forces 14 118 13 [3,1,0,9,0,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129983 : Forces 14 118 13 [3,1,12,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172889 : Forces 14 118 15 [3,1,0,9,12,10,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172890 : Forces 14 118 15 [3,1,14,9,12,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172891 : Forces 14 118 15 [3,1,0,9,12,10,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172892 : Forces 14 118 15 [3,1,0,9,12,10,0,6,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step159134 : Forces 14 118 14 [3,1,0,9,12,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172891⟩, True.intro⟩, True.intro⟩, step172892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129984 : Forces 14 118 13 [3,1,0,9,12,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159134
  decide +kernel

theorem step172893 : Forces 14 118 15 [3,1,0,9,0,10,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172894 : Forces 14 118 15 [3,1,14,9,0,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184712 : Forces 14 118 17 [3,1,0,9,14,10,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184713 : Forces 14 118 17 [3,1,16,9,14,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step184714 : Forces 14 118 17 [3,1,0,9,14,10,12,6,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step180384 : Forces 14 118 16 [3,1,0,9,14,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step184712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172895 : Forces 14 118 15 [3,1,0,9,14,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180384
  decide +kernel

theorem step172896 : Forces 14 118 15 [3,1,0,9,0,10,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159135 : Forces 14 118 14 [3,1,0,9,0,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172894⟩, True.intro⟩, step172895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129985 : Forces 14 118 13 [3,1,0,9,0,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159135
  decide +kernel

theorem step129986 : Forces 14 118 13 [3,1,0,9,0,10,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81752 : Forces 14 118 12 [3,1,0,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step129982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129983⟩, True.intro⟩, step129984⟩, True.intro⟩, step129985⟩, True.intro⟩, True.intro⟩, step129986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81753 : Forces 14 118 12 [3,1,0,9,0,10,0,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42796 : Forces 14 118 11 [3,1,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81749⟩, True.intro⟩, step81750⟩, True.intro⟩, step81751⟩, True.intro⟩, step81752⟩, step81753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81754 : Forces 14 118 12 [3,1,0,9,0,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step81755 : Forces 14 118 12 [3,1,11,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129987 : Forces 14 118 13 [3,1,0,9,11,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129988 : Forces 14 118 13 [3,1,12,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172897 : Forces 14 118 15 [3,1,0,9,11,12,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172898 : Forces 14 118 15 [3,1,14,9,11,12,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172899 : Forces 14 118 15 [3,1,0,9,11,12,10,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step172900 : Forces 14 118 15 [3,1,0,9,11,12,10,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step159136 : Forces 14 118 14 [3,1,0,9,11,12,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step172897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172899⟩, step172900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129989 : Forces 14 118 13 [3,1,0,9,11,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159136
  decide +kernel

theorem step129990 : Forces 14 118 13 [3,1,0,9,11,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step129991 : Forces 14 118 13 [3,1,0,9,11,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81756 : Forces 14 118 12 [3,1,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129988⟩, True.intro⟩, True.intro⟩, step129989⟩, True.intro⟩, True.intro⟩, step129990⟩, step129991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129992 : Forces 14 118 13 [3,1,0,9,0,11,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step129993 : Forces 14 118 13 [3,1,12,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129994 : Forces 14 118 13 [3,1,0,9,12,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172901 : Forces 14 118 15 [3,1,0,9,0,11,10,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172902 : Forces 14 118 15 [3,1,14,9,0,11,10,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step186349 : Forces 14 118 18 [3,1,0,9,14,11,10,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186350 : Forces 14 118 18 [3,1,17,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step186351 : Forces 14 118 18 [3,1,0,9,14,11,10,6,12,17,8,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step184715 : Forces 14 118 17 [3,1,0,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step186349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180385 : Forces 14 118 16 [3,1,0,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step184715
  decide +kernel

theorem step172903 : Forces 14 118 15 [3,1,0,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180385
  decide +kernel

theorem step172904 : Forces 14 118 15 [3,1,0,9,0,11,10,6,12,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step159137 : Forces 14 118 14 [3,1,0,9,0,11,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172902⟩, True.intro⟩, step172903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129995 : Forces 14 118 13 [3,1,0,9,0,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159137
  decide +kernel

theorem step129996 : Forces 14 118 13 [3,1,0,9,0,11,10,6,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step81757 : Forces 14 118 12 [3,1,0,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129993⟩, True.intro⟩, step129994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129995⟩, step129996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81758 : Forces 14 118 12 [3,1,0,9,0,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1b354918a40a51c9a239482c518828c2),(2000,p 0x14a50d14a50e18c4),(1333,p 0x1a294a)] ?_
  decide +kernel

theorem step81759 : Forces 14 118 12 [3,1,0,9,0,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(556,p 0xb94940949c89e314824418820c2),(555,p 0xa94940949c89e314824418820c2),(556,p 0xa94940949c89a294824418820c2),(1111,p 0x25291a294a)] ?_
  decide +kernel

theorem step42797 : Forces 14 118 11 [3,1,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81755⟩, True.intro⟩, step81756⟩, step81757⟩, True.intro⟩, True.intro⟩, step81758⟩, step81759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81760 : Forces 14 118 12 [3,1,0,9,0,0,0,6,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step81761 : Forces 14 118 12 [3,1,11,9,0,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129997 : Forces 14 118 13 [3,1,0,9,11,0,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step129998 : Forces 14 118 13 [3,1,12,9,11,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172905 : Forces 14 118 15 [3,1,0,9,11,12,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172906 : Forces 14 118 15 [3,1,14,9,11,12,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172907 : Forces 14 118 15 [3,1,0,9,11,12,14,6,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step172908 : Forces 14 118 15 [3,1,0,9,11,12,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step159138 : Forces 14 118 14 [3,1,0,9,11,12,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172907⟩, True.intro⟩, True.intro⟩, step172908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129999 : Forces 14 118 13 [3,1,0,9,11,12,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159138
  decide +kernel

theorem step130000 : Forces 14 118 13 [3,1,0,9,11,0,12,6,10,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step130001 : Forces 14 118 13 [3,1,0,9,11,0,0,6,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81762 : Forces 14 118 12 [3,1,0,9,11,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129998⟩, True.intro⟩, True.intro⟩, step129999⟩, step130000⟩, True.intro⟩, True.intro⟩, step130001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130002 : Forces 14 118 13 [3,1,0,9,0,11,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130003 : Forces 14 118 13 [3,1,12,9,0,11,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172909 : Forces 14 118 15 [3,1,0,9,12,11,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172910 : Forces 14 118 15 [3,1,14,9,12,11,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step186352 : Forces 14 118 18 [3,1,0,9,12,11,14,6,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186353 : Forces 14 118 18 [3,1,17,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step186354 : Forces 14 118 18 [3,1,0,9,12,11,14,6,10,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step184716 : Forces 14 118 17 [3,1,0,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step186352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180386 : Forces 14 118 16 [3,1,0,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step184716
  decide +kernel

theorem step172911 : Forces 14 118 15 [3,1,0,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180386
  decide +kernel

theorem step172912 : Forces 14 118 15 [3,1,0,9,12,11,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step159139 : Forces 14 118 14 [3,1,0,9,12,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172911⟩, True.intro⟩, True.intro⟩, step172912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130004 : Forces 14 118 13 [3,1,0,9,12,11,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159139
  decide +kernel

theorem step130005 : Forces 14 118 13 [3,1,0,9,0,11,12,6,10,0,8,5,2] [] Required := by
  refine priced 9998 [(588,p 0x6cd5246a9029472239482c518828c2),(2353,p 0x529414a50e18c4),(1765,p 0x294a)] ?_
  decide +kernel

theorem step130006 : Forces 14 118 13 [3,1,0,9,0,11,0,6,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81763 : Forces 14 118 12 [3,1,0,9,0,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step130002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130003⟩, True.intro⟩, step130004⟩, True.intro⟩, step130005⟩, True.intro⟩, True.intro⟩, step130006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81764 : Forces 14 118 12 [3,1,0,9,0,0,11,6,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1b354918a40a51c9a239482c518828c2),(2000,p 0x14a50d14a50e18c4),(1333,p 0x1a294a)] ?_
  decide +kernel

theorem step81765 : Forces 14 118 12 [3,1,0,9,0,0,0,6,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step42798 : Forces 14 118 11 [3,1,0,9,0,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step81760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81761⟩, True.intro⟩, step81762⟩, step81763⟩, step81764⟩, True.intro⟩, True.intro⟩, step81765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42799 : Forces 14 118 11 [3,1,0,9,0,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x1b35282a8a239482c518828c2),(1111,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step22601 : Forces 14 118 10 [3,1,0,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42794⟩, True.intro⟩, step42795⟩, step42796⟩, step42797⟩, True.intro⟩, step42798⟩, step42799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42800 : Forces 14 118 11 [3,1,0,0,9,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step42801 : Forces 14 118 11 [3,1,10,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x36b94941344731458a41852082902),(526,p 0x2e99294113c63142108),(526,p 0xba64a504463182108),(527,p 0xaa64a504463182108)] ?_
  decide +kernel

theorem step81766 : Forces 14 118 12 [3,1,0,10,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81767 : Forces 14 118 12 [3,1,11,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130007 : Forces 14 118 13 [3,1,0,10,9,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130008 : Forces 14 118 13 [3,1,12,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172913 : Forces 14 118 15 [3,1,0,10,9,11,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172914 : Forces 14 118 15 [3,1,14,10,9,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172915 : Forces 14 118 15 [3,1,0,10,9,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step172916 : Forces 14 118 15 [3,1,0,10,9,11,12,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step159140 : Forces 14 118 14 [3,1,0,10,9,11,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step172913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172915⟩, step172916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130009 : Forces 14 118 13 [3,1,0,10,9,11,12,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159140
  decide +kernel

theorem step130010 : Forces 14 118 13 [3,1,0,10,9,11,0,6,12,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step130011 : Forces 14 118 13 [3,1,0,10,9,11,0,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step81768 : Forces 14 118 12 [3,1,0,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step130007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130009⟩, True.intro⟩, step130010⟩, step130011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130012 : Forces 14 118 13 [3,1,0,10,9,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130013 : Forces 14 118 13 [3,1,12,10,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172917 : Forces 14 118 15 [3,1,0,10,9,12,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172918 : Forces 14 118 15 [3,1,14,10,9,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172919 : Forces 14 118 15 [3,1,0,10,9,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172920 : Forces 14 118 15 [3,1,0,10,9,12,11,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step159141 : Forces 14 118 14 [3,1,0,10,9,12,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step172917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172919⟩, step172920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130014 : Forces 14 118 13 [3,1,0,10,9,12,11,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159141
  decide +kernel

theorem step130015 : Forces 14 118 13 [3,1,0,10,9,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step172921 : Forces 14 118 15 [3,1,0,10,9,0,11,6,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172922 : Forces 14 118 15 [3,1,14,10,9,0,11,6,0,12,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172923 : Forces 14 118 15 [3,1,0,10,9,14,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step172924 : Forces 14 118 15 [3,1,0,10,9,0,11,6,14,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step159142 : Forces 14 118 14 [3,1,0,10,9,0,11,6,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step172921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172922⟩, True.intro⟩, True.intro⟩, step172923⟩, True.intro⟩, True.intro⟩, step172924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130016 : Forces 14 118 13 [3,1,0,10,9,0,11,6,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159142
  decide +kernel

theorem step81769 : Forces 14 118 12 [3,1,0,10,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step130012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130013⟩, True.intro⟩, True.intro⟩, step130014⟩, True.intro⟩, True.intro⟩, step130015⟩, step130016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130017 : Forces 14 118 13 [3,1,0,10,9,0,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step130018 : Forces 14 118 13 [3,1,12,10,9,0,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130019 : Forces 14 118 13 [3,1,0,10,9,12,0,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step130020 : Forces 14 118 13 [3,1,0,10,9,0,12,6,11,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step130021 : Forces 14 118 13 [3,1,0,10,9,0,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step81770 : Forces 14 118 12 [3,1,0,10,9,0,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step130017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130018⟩, True.intro⟩, True.intro⟩, step130019⟩, step130020⟩, True.intro⟩, True.intro⟩, step130021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81771 : Forces 14 118 12 [3,1,0,10,9,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step42802 : Forces 14 118 11 [3,1,0,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81767⟩, True.intro⟩, True.intro⟩, step81768⟩, step81769⟩, True.intro⟩, step81770⟩, step81771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81772 : Forces 14 118 12 [3,1,0,0,9,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step81773 : Forces 14 118 12 [3,1,11,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130022 : Forces 14 118 13 [3,1,0,11,9,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130023 : Forces 14 118 13 [3,1,12,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130024 : Forces 14 118 13 [3,1,0,11,9,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step130025 : Forces 14 118 13 [3,1,0,11,9,10,0,6,12,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step130026 : Forces 14 118 13 [3,1,0,11,9,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81774 : Forces 14 118 12 [3,1,0,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step130022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130024⟩, True.intro⟩, step130025⟩, step130026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81775 : Forces 14 118 12 [3,1,0,0,9,10,11,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(345,p 0x1b6cd4a05a4e252612929134618828c2),(345,p 0x6d7292812938d24418820c2),(1379,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step130027 : Forces 14 118 13 [3,1,0,0,9,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130028 : Forces 14 118 13 [3,1,12,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130029 : Forces 14 118 13 [3,1,0,12,9,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step130030 : Forces 14 118 13 [3,1,0,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine priced 9999 [(588,p 0x366a92354814a39134618828c2),(1177,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step130031 : Forces 14 118 13 [3,1,0,0,9,10,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step81776 : Forces 14 118 12 [3,1,0,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step130027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130028⟩, step130029⟩, True.intro⟩, True.intro⟩, step130030⟩, True.intro⟩, True.intro⟩, step130031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81777 : Forces 14 118 12 [3,1,0,0,9,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step42803 : Forces 14 118 11 [3,1,0,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81773⟩, step81774⟩, True.intro⟩, True.intro⟩, step81775⟩, True.intro⟩, step81776⟩, step81777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81778 : Forces 14 118 12 [3,1,0,0,9,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81779 : Forces 14 118 12 [3,1,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130032 : Forces 14 118 13 [3,1,0,11,9,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130033 : Forces 14 118 13 [3,1,12,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130034 : Forces 14 118 13 [3,1,0,11,9,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step130035 : Forces 14 118 13 [3,1,0,11,9,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(1539,p 0x529418c60e18c4),(1538,p 0x318c)] ?_
  decide +kernel

theorem step130036 : Forces 14 118 13 [3,1,0,11,9,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step81780 : Forces 14 118 12 [3,1,0,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step130032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130033⟩, True.intro⟩, True.intro⟩, step130034⟩, True.intro⟩, True.intro⟩, step130035⟩, step130036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81781 : Forces 14 118 12 [3,1,0,0,9,11,10,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(345,p 0x1b6cd4a05a4e252612929134618828c2),(345,p 0x6d7292812938d24418820c2),(1379,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step81782 : Forces 14 118 12 [3,1,0,0,9,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x14a50631848e18c4),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step81783 : Forces 14 118 12 [3,1,0,0,9,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 10000 [(296,p 0xd9a940a49c990628f2c518828c2),(1111,p 0xa94940949c88e628d24418820c2),(149,p 0x5494a088c628b1c318818c2),(74,p 0x1325280c63091c318818c2)] ?_
  decide +kernel

theorem step42804 : Forces 14 118 11 [3,1,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81779⟩, step81780⟩, True.intro⟩, step81781⟩, True.intro⟩, True.intro⟩, step81782⟩, step81783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42805 : Forces 14 118 11 [3,1,0,0,9,0,0,6,10,0,8,5,2] [] Required := by
  refine priced 10004 [(111,p 0x366a9235482e992629134618830c2),(222,p 0x366a9235482e992629134618828c2),(111,p 0x366a9235482a992628f34618828c2),(223,p 0x366a9235482a992628f2c518828c2),(1000,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step42806 : Forces 14 118 11 [3,1,0,0,9,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1b2d282a890628f2c518828c2),(476,p 0x1729282288e628d24418820c2),(953,p 0x1525282278c628b1c318818c2),(476,p 0x3c63182108)] ?_
  decide +kernel

theorem step22602 : Forces 14 118 10 [3,1,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42801⟩, step42802⟩, True.intro⟩, step42803⟩, step42804⟩, True.intro⟩, step42805⟩, step42806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
