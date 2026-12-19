import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40898 : Forces 14 118 11 [1,6,0,9,0,0,0,8,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step40899 : Forces 14 118 11 [1,6,10,9,0,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 9998 [(1111,p 0x6cd5a8b94941544f18a40a51852882942),(370,p 0xd9ab51529282689a2948),(371,p 0x25291e318c)] ?_
  decide +kernel

theorem step78714 : Forces 14 118 12 [1,6,0,9,10,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step78715 : Forces 14 118 12 [1,6,11,9,10,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step126952 : Forces 14 118 13 [1,6,0,9,10,11,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126953 : Forces 14 118 13 [1,6,12,9,10,11,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step157871 : Forces 14 118 14 [1,6,0,9,10,11,12,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157872 : Forces 14 118 14 [1,6,13,9,10,11,12,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step157873 : Forces 14 118 14 [1,6,0,9,10,11,12,8,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157874 : Forces 14 118 14 [1,6,0,9,10,11,12,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step126954 : Forces 14 118 13 [1,6,0,9,10,11,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157873⟩, True.intro⟩, step157874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126955 : Forces 14 118 13 [1,6,0,9,10,11,0,8,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step126956 : Forces 14 118 13 [1,6,0,9,10,11,0,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step78716 : Forces 14 118 12 [1,6,0,9,10,11,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126954⟩, True.intro⟩, step126955⟩, True.intro⟩, step126956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78717 : Forces 14 118 12 [1,6,0,9,10,0,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step78718 : Forces 14 118 12 [1,6,0,9,10,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step78719 : Forces 14 118 12 [1,6,0,9,10,0,0,8,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step40900 : Forces 14 118 11 [1,6,0,9,10,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78715⟩, True.intro⟩, True.intro⟩, step78716⟩, step78717⟩, True.intro⟩, step78718⟩, True.intro⟩, step78719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78720 : Forces 14 118 12 [1,6,0,9,0,10,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step78721 : Forces 14 118 12 [1,6,11,9,0,10,0,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step126957 : Forces 14 118 13 [1,6,0,9,11,10,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126958 : Forces 14 118 13 [1,6,12,9,11,10,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step126959 : Forces 14 118 13 [1,6,0,9,11,10,12,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step126960 : Forces 14 118 13 [1,6,0,9,11,10,0,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step126961 : Forces 14 118 13 [1,6,0,9,11,10,0,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step78722 : Forces 14 118 12 [1,6,0,9,11,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126959⟩, True.intro⟩, step126960⟩, True.intro⟩, step126961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126962 : Forces 14 118 13 [1,6,0,9,0,10,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126963 : Forces 14 118 13 [1,6,12,9,0,10,11,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step126964 : Forces 14 118 13 [1,6,0,9,12,10,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step126965 : Forces 14 118 13 [1,6,0,9,0,10,11,8,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126966 : Forces 14 118 13 [1,6,0,9,0,10,11,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78723 : Forces 14 118 12 [1,6,0,9,0,10,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126963⟩, True.intro⟩, step126964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126965⟩, True.intro⟩, step126966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78724 : Forces 14 118 12 [1,6,0,9,0,10,0,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41528e622394834518828c2)] ?_
  decide +kernel

theorem step78725 : Forces 14 118 12 [1,6,0,9,0,10,0,8,0,4,11,3,2] [] Required := by
  refine priced 10000 [(645,p 0xd94941320e61e314824418820c2),(323,p 0xa94941320e61e314824418820c2),(645,p 0xa94941120e61e314824418820c2),(322,p 0x29292239cc34529018c6)] ?_
  decide +kernel

theorem step40901 : Forces 14 118 11 [1,6,0,9,0,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78721⟩, True.intro⟩, step78722⟩, True.intro⟩, step78723⟩, True.intro⟩, step78724⟩, True.intro⟩, step78725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78726 : Forces 14 118 12 [1,6,0,9,0,0,10,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step78727 : Forces 14 118 12 [1,6,11,9,0,0,10,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step126967 : Forces 14 118 13 [1,6,0,9,11,0,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126968 : Forces 14 118 13 [1,6,12,9,11,0,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157875 : Forces 14 118 14 [1,6,0,9,11,12,10,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157876 : Forces 14 118 14 [1,6,13,9,11,12,10,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step157877 : Forces 14 118 14 [1,6,0,9,11,12,10,8,13,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034518828c2)] ?_
  decide +kernel

theorem step157878 : Forces 14 118 14 [1,6,0,9,11,12,10,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126969 : Forces 14 118 13 [1,6,0,9,11,12,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157877⟩, True.intro⟩, step157878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126970 : Forces 14 118 13 [1,6,0,9,11,0,10,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step126971 : Forces 14 118 13 [1,6,0,9,11,0,10,8,0,4,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x15292822318a24318818c2)] ?_
  decide +kernel

theorem step78728 : Forces 14 118 12 [1,6,0,9,11,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126968⟩, True.intro⟩, True.intro⟩, step126969⟩, True.intro⟩, True.intro⟩, step126970⟩, True.intro⟩, step126971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126972 : Forces 14 118 13 [1,6,0,9,0,11,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126973 : Forces 14 118 13 [1,6,12,9,0,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step126974 : Forces 14 118 13 [1,6,0,9,12,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step126975 : Forces 14 118 13 [1,6,0,9,0,11,10,8,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126976 : Forces 14 118 13 [1,6,0,9,0,11,10,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78729 : Forces 14 118 12 [1,6,0,9,0,11,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126973⟩, True.intro⟩, step126974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126975⟩, True.intro⟩, step126976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78730 : Forces 14 118 12 [1,6,0,9,0,0,10,8,11,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4aa239482c518828c2),(1,p 0xd9ab50b5a489e31482c418820c2)] ?_
  decide +kernel

theorem step78731 : Forces 14 118 12 [1,6,0,9,0,0,10,8,0,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step40902 : Forces 14 118 11 [1,6,0,9,0,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78727⟩, True.intro⟩, step78728⟩, step78729⟩, True.intro⟩, True.intro⟩, step78730⟩, True.intro⟩, step78731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40903 : Forces 14 118 11 [1,6,0,9,0,0,0,8,10,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aaa2394834518828c2),(454,p 0x6cd5a86ad22d682a9a2394834518828c2),(455,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40904 : Forces 14 118 11 [1,6,0,9,0,0,0,8,0,4,10,3,2] [] Required := by
  refine priced 10000 [(196,p 0x1b35282e9a241482c518828c2),(980,p 0x1529282689e314824418820c2),(589,p 0x1529282279a294824318818c2),(392,p 0x1a294a)] ?_
  decide +kernel

theorem step21841 : Forces 14 118 10 [1,6,0,9,0,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40899⟩, True.intro⟩, step40900⟩, step40901⟩, step40902⟩, True.intro⟩, step40903⟩, True.intro⟩, step40904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40905 : Forces 14 118 11 [1,6,0,0,9,0,0,8,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step78732 : Forces 14 118 12 [1,6,10,0,9,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78733 : Forces 14 118 12 [1,6,10,11,9,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step126977 : Forces 14 118 13 [1,6,10,0,9,11,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126978 : Forces 14 118 13 [1,6,10,12,9,11,0,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step126979 : Forces 14 118 13 [1,6,10,0,9,11,12,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126980 : Forces 14 118 13 [1,6,10,0,9,11,0,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126981 : Forces 14 118 13 [1,6,10,0,9,11,0,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78734 : Forces 14 118 12 [1,6,10,0,9,11,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126978⟩, True.intro⟩, True.intro⟩, step126979⟩, True.intro⟩, step126980⟩, True.intro⟩, step126981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126982 : Forces 14 118 13 [1,6,10,0,9,0,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126983 : Forces 14 118 13 [1,6,10,12,9,0,11,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step157879 : Forces 14 118 14 [1,6,10,0,9,12,11,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157880 : Forces 14 118 14 [1,6,10,13,9,12,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step157881 : Forces 14 118 14 [1,6,10,0,9,12,11,8,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157882 : Forces 14 118 14 [1,6,10,0,9,12,11,8,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step126984 : Forces 14 118 13 [1,6,10,0,9,12,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157881⟩, True.intro⟩, step157882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126985 : Forces 14 118 13 [1,6,10,0,9,0,11,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126986 : Forces 14 118 13 [1,6,10,0,9,0,11,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78735 : Forces 14 118 12 [1,6,10,0,9,0,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126983⟩, True.intro⟩, step126984⟩, True.intro⟩, True.intro⟩, step126985⟩, True.intro⟩, step126986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78736 : Forces 14 118 12 [1,6,10,0,9,0,0,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step78737 : Forces 14 118 12 [1,6,10,0,9,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40906 : Forces 14 118 11 [1,6,10,0,9,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78733⟩, True.intro⟩, step78734⟩, step78735⟩, True.intro⟩, step78736⟩, True.intro⟩, step78737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78738 : Forces 14 118 12 [1,6,0,10,9,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step78739 : Forces 14 118 12 [1,6,11,10,9,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step126987 : Forces 14 118 13 [1,6,0,10,9,11,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126988 : Forces 14 118 13 [1,6,12,10,9,11,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step126989 : Forces 14 118 13 [1,6,0,10,9,11,12,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126990 : Forces 14 118 13 [1,6,0,10,9,11,0,8,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step126991 : Forces 14 118 13 [1,6,0,10,9,11,0,8,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step78740 : Forces 14 118 12 [1,6,0,10,9,11,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126989⟩, True.intro⟩, step126990⟩, True.intro⟩, step126991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78741 : Forces 14 118 12 [1,6,0,10,9,0,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step78742 : Forces 14 118 12 [1,6,0,10,9,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step78743 : Forces 14 118 12 [1,6,0,10,9,0,0,8,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step40907 : Forces 14 118 11 [1,6,0,10,9,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78739⟩, True.intro⟩, True.intro⟩, step78740⟩, step78741⟩, True.intro⟩, step78742⟩, True.intro⟩, step78743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78744 : Forces 14 118 12 [1,6,0,0,9,10,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step126992 : Forces 14 118 13 [1,6,11,0,9,10,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126993 : Forces 14 118 13 [1,6,11,12,9,10,0,8,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step157883 : Forces 14 118 14 [1,6,11,0,9,10,12,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157884 : Forces 14 118 14 [1,6,11,13,9,10,12,8,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step157885 : Forces 14 118 14 [1,6,11,0,9,10,12,8,13,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157886 : Forces 14 118 14 [1,6,11,0,9,10,12,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step126994 : Forces 14 118 13 [1,6,11,0,9,10,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157885⟩, True.intro⟩, step157886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126995 : Forces 14 118 13 [1,6,11,0,9,10,0,8,12,4,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step126996 : Forces 14 118 13 [1,6,11,0,9,10,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78745 : Forces 14 118 12 [1,6,11,0,9,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126993⟩, True.intro⟩, True.intro⟩, step126994⟩, True.intro⟩, step126995⟩, True.intro⟩, step126996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126997 : Forces 14 118 13 [1,6,0,11,9,10,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126998 : Forces 14 118 13 [1,6,12,11,9,10,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step126999 : Forces 14 118 13 [1,6,0,11,9,10,12,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step127000 : Forces 14 118 13 [1,6,0,11,9,10,0,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step127001 : Forces 14 118 13 [1,6,0,11,9,10,0,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step78746 : Forces 14 118 12 [1,6,0,11,9,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126999⟩, True.intro⟩, step127000⟩, True.intro⟩, step127001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78747 : Forces 14 118 12 [1,6,0,0,9,10,11,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step78748 : Forces 14 118 12 [1,6,0,0,9,10,0,8,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step78749 : Forces 14 118 12 [1,6,0,0,9,10,0,8,0,4,11,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40908 : Forces 14 118 11 [1,6,0,0,9,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78745⟩, step78746⟩, True.intro⟩, True.intro⟩, step78747⟩, True.intro⟩, step78748⟩, True.intro⟩, step78749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78750 : Forces 14 118 12 [1,6,0,0,9,0,10,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step78751 : Forces 14 118 12 [1,6,11,0,9,0,10,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step127002 : Forces 14 118 13 [1,6,0,11,9,0,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127003 : Forces 14 118 13 [1,6,12,11,9,0,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157887 : Forces 14 118 14 [1,6,0,11,9,12,10,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157888 : Forces 14 118 14 [1,6,13,11,9,12,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step157889 : Forces 14 118 14 [1,6,0,11,9,12,10,8,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157890 : Forces 14 118 14 [1,6,0,11,9,12,10,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127004 : Forces 14 118 13 [1,6,0,11,9,12,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157889⟩, True.intro⟩, step157890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127005 : Forces 14 118 13 [1,6,0,11,9,0,10,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step127006 : Forces 14 118 13 [1,6,0,11,9,0,10,8,0,4,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x15292822318a24318818c2)] ?_
  decide +kernel

theorem step78752 : Forces 14 118 12 [1,6,0,11,9,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127003⟩, True.intro⟩, True.intro⟩, step127004⟩, True.intro⟩, True.intro⟩, step127005⟩, True.intro⟩, step127006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127007 : Forces 14 118 13 [1,6,0,0,9,11,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127008 : Forces 14 118 13 [1,6,12,0,9,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step127009 : Forces 14 118 13 [1,6,0,12,9,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step127010 : Forces 14 118 13 [1,6,0,0,9,11,10,8,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step127011 : Forces 14 118 13 [1,6,0,0,9,11,10,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78753 : Forces 14 118 12 [1,6,0,0,9,11,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127008⟩, step127009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127010⟩, True.intro⟩, step127011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78754 : Forces 14 118 12 [1,6,0,0,9,0,10,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step78755 : Forces 14 118 12 [1,6,0,0,9,0,10,8,0,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step40909 : Forces 14 118 11 [1,6,0,0,9,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78751⟩, step78752⟩, True.intro⟩, step78753⟩, True.intro⟩, True.intro⟩, step78754⟩, True.intro⟩, step78755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40910 : Forces 14 118 11 [1,6,0,0,9,0,0,8,10,4,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40911 : Forces 14 118 11 [1,6,0,0,9,0,0,8,0,4,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21842 : Forces 14 118 10 [1,6,0,0,9,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40906⟩, step40907⟩, True.intro⟩, step40908⟩, step40909⟩, True.intro⟩, step40910⟩, True.intro⟩, step40911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40912 : Forces 14 118 11 [1,6,0,0,0,9,0,8,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step78756 : Forces 14 118 12 [1,6,10,0,0,9,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step127012 : Forces 14 118 13 [1,6,10,11,0,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step127013 : Forces 14 118 13 [1,6,10,11,12,9,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step127014 : Forces 14 118 13 [1,6,10,11,0,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step127015 : Forces 14 118 13 [1,6,10,11,0,9,0,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127016 : Forces 14 118 13 [1,6,10,11,0,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78757 : Forces 14 118 12 [1,6,10,11,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127013⟩, True.intro⟩, step127014⟩, True.intro⟩, step127015⟩, True.intro⟩, step127016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127017 : Forces 14 118 13 [1,6,10,0,11,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step157891 : Forces 14 118 14 [1,6,10,12,11,9,0,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step157892 : Forces 14 118 14 [1,6,10,12,11,9,13,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step157893 : Forces 14 118 14 [1,6,10,12,11,9,0,8,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157894 : Forces 14 118 14 [1,6,10,12,11,9,0,8,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step127018 : Forces 14 118 13 [1,6,10,12,11,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157892⟩, True.intro⟩, step157893⟩, True.intro⟩, step157894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127019 : Forces 14 118 13 [1,6,10,0,11,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step127020 : Forces 14 118 13 [1,6,10,0,11,9,0,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127021 : Forces 14 118 13 [1,6,10,0,11,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78758 : Forces 14 118 12 [1,6,10,0,11,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127018⟩, True.intro⟩, True.intro⟩, step127019⟩, True.intro⟩, step127020⟩, True.intro⟩, step127021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127022 : Forces 14 118 13 [1,6,10,0,0,9,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step127023 : Forces 14 118 13 [1,6,10,12,0,9,11,8,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step157895 : Forces 14 118 14 [1,6,10,0,12,9,11,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172350 : Forces 14 118 15 [1,6,10,13,12,9,11,8,0,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step172351 : Forces 14 118 15 [1,6,10,13,12,9,11,8,14,4,0,3,2] [] Required := by
  refine collision 0 5 5 9 42 ?_
  decide +kernel

theorem step172352 : Forces 14 118 15 [1,6,10,13,12,9,11,8,0,4,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step157896 : Forces 14 118 14 [1,6,10,13,12,9,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step172350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172351⟩, True.intro⟩, step172352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157897 : Forces 14 118 14 [1,6,10,0,12,9,11,8,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157898 : Forces 14 118 14 [1,6,10,0,12,9,11,8,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step127024 : Forces 14 118 13 [1,6,10,0,12,9,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157897⟩, True.intro⟩, step157898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127025 : Forces 14 118 13 [1,6,10,0,0,9,11,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127026 : Forces 14 118 13 [1,6,10,0,0,9,11,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78759 : Forces 14 118 12 [1,6,10,0,0,9,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127023⟩, step127024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127025⟩, True.intro⟩, step127026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78760 : Forces 14 118 12 [1,6,10,0,0,9,0,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41528e62278c41852082902)] ?_
  decide +kernel

theorem step78761 : Forces 14 118 12 [1,6,10,0,0,9,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40913 : Forces 14 118 11 [1,6,10,0,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78757⟩, step78758⟩, True.intro⟩, step78759⟩, True.intro⟩, step78760⟩, True.intro⟩, step78761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78762 : Forces 14 118 12 [1,6,0,10,0,9,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step127027 : Forces 14 118 13 [1,6,11,10,0,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step127028 : Forces 14 118 13 [1,6,11,10,12,9,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step127029 : Forces 14 118 13 [1,6,11,10,0,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step127030 : Forces 14 118 13 [1,6,11,10,0,9,0,8,12,4,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(285,p 0x1b356a1ab48d5a0a9473111ca40c51852882942),(286,p 0x1b356a1ab48c5a0a9473111ca40c51852882942)] ?_
  decide +kernel

theorem step127031 : Forces 14 118 13 [1,6,11,10,0,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78763 : Forces 14 118 12 [1,6,11,10,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127028⟩, True.intro⟩, step127029⟩, True.intro⟩, step127030⟩, True.intro⟩, step127031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127032 : Forces 14 118 13 [1,6,0,10,11,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127033 : Forces 14 118 13 [1,6,12,10,11,9,0,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step127034 : Forces 14 118 13 [1,6,0,10,11,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step127035 : Forces 14 118 13 [1,6,0,10,11,9,0,8,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step127036 : Forces 14 118 13 [1,6,0,10,11,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 13 21 ?_
  decide +kernel

theorem step78764 : Forces 14 118 12 [1,6,0,10,11,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127034⟩, True.intro⟩, step127035⟩, True.intro⟩, step127036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127037 : Forces 14 118 13 [1,6,0,10,0,9,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127038 : Forces 14 118 13 [1,6,12,10,0,9,11,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157899 : Forces 14 118 14 [1,6,0,10,12,9,11,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157900 : Forces 14 118 14 [1,6,13,10,12,9,11,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157901 : Forces 14 118 14 [1,6,0,10,12,9,11,8,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157902 : Forces 14 118 14 [1,6,0,10,12,9,11,8,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step127039 : Forces 14 118 13 [1,6,0,10,12,9,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157901⟩, True.intro⟩, step157902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127040 : Forces 14 118 13 [1,6,0,10,0,9,11,8,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step127041 : Forces 14 118 13 [1,6,0,10,0,9,11,8,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step78765 : Forces 14 118 12 [1,6,0,10,0,9,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127038⟩, True.intro⟩, step127039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127040⟩, True.intro⟩, step127041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78766 : Forces 14 118 12 [1,6,0,10,0,9,0,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41528e622394834518828c2)] ?_
  decide +kernel

theorem step78767 : Forces 14 118 12 [1,6,0,10,0,9,0,8,0,4,11,3,2] [] Required := by
  refine priced 10000 [(645,p 0xd94941320e61e314824418820c2),(323,p 0xa94941320e61e314824418820c2),(645,p 0xa94941120e61e314824418820c2),(322,p 0x29292239cc34529018c6)] ?_
  decide +kernel

theorem step40914 : Forces 14 118 11 [1,6,0,10,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78763⟩, True.intro⟩, step78764⟩, True.intro⟩, step78765⟩, True.intro⟩, step78766⟩, True.intro⟩, step78767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78768 : Forces 14 118 12 [1,6,0,0,10,9,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127042 : Forces 14 118 13 [1,6,11,0,10,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step157903 : Forces 14 118 14 [1,6,11,12,10,9,0,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step157904 : Forces 14 118 14 [1,6,11,12,10,9,13,8,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step157905 : Forces 14 118 14 [1,6,11,12,10,9,0,8,13,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157906 : Forces 14 118 14 [1,6,11,12,10,9,0,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step127043 : Forces 14 118 13 [1,6,11,12,10,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157904⟩, True.intro⟩, step157905⟩, True.intro⟩, step157906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157907 : Forces 14 118 14 [1,6,11,0,10,9,12,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157908 : Forces 14 118 14 [1,6,11,13,10,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step157909 : Forces 14 118 14 [1,6,11,0,10,9,12,8,13,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step157910 : Forces 14 118 14 [1,6,11,0,10,9,12,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step127044 : Forces 14 118 13 [1,6,11,0,10,9,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157909⟩, True.intro⟩, step157910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127045 : Forces 14 118 13 [1,6,11,0,10,9,0,8,12,4,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step127046 : Forces 14 118 13 [1,6,11,0,10,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78769 : Forces 14 118 12 [1,6,11,0,10,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127043⟩, True.intro⟩, True.intro⟩, step127044⟩, True.intro⟩, step127045⟩, True.intro⟩, step127046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127047 : Forces 14 118 13 [1,6,0,11,10,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step127048 : Forces 14 118 13 [1,6,12,11,10,9,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step127049 : Forces 14 118 13 [1,6,0,11,10,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step127050 : Forces 14 118 13 [1,6,0,11,10,9,0,8,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step127051 : Forces 14 118 13 [1,6,0,11,10,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 13 21 ?_
  decide +kernel

theorem step78770 : Forces 14 118 12 [1,6,0,11,10,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127049⟩, True.intro⟩, step127050⟩, True.intro⟩, step127051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78771 : Forces 14 118 12 [1,6,0,0,10,9,11,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step78772 : Forces 14 118 12 [1,6,0,0,10,9,0,8,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step78773 : Forces 14 118 12 [1,6,0,0,10,9,0,8,0,4,11,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40915 : Forces 14 118 11 [1,6,0,0,10,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78769⟩, step78770⟩, True.intro⟩, True.intro⟩, step78771⟩, True.intro⟩, step78772⟩, True.intro⟩, step78773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78774 : Forces 14 118 12 [1,6,0,0,0,9,10,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step78775 : Forces 14 118 12 [1,6,11,0,0,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step127052 : Forces 14 118 13 [1,6,0,11,0,9,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127053 : Forces 14 118 13 [1,6,12,11,0,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157911 : Forces 14 118 14 [1,6,0,11,12,9,10,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157912 : Forces 14 118 14 [1,6,13,11,12,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157913 : Forces 14 118 14 [1,6,0,11,12,9,10,8,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157914 : Forces 14 118 14 [1,6,0,11,12,9,10,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127054 : Forces 14 118 13 [1,6,0,11,12,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157913⟩, True.intro⟩, step157914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127055 : Forces 14 118 13 [1,6,0,11,0,9,10,8,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step127056 : Forces 14 118 13 [1,6,0,11,0,9,10,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78776 : Forces 14 118 12 [1,6,0,11,0,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127053⟩, True.intro⟩, step127054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127055⟩, True.intro⟩, step127056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127057 : Forces 14 118 13 [1,6,0,0,11,9,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127058 : Forces 14 118 13 [1,6,12,0,11,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157915 : Forces 14 118 14 [1,6,0,12,11,9,10,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157916 : Forces 14 118 14 [1,6,13,12,11,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157917 : Forces 14 118 14 [1,6,0,12,11,9,10,8,13,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034518828c2)] ?_
  decide +kernel

theorem step157918 : Forces 14 118 14 [1,6,0,12,11,9,10,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127059 : Forces 14 118 13 [1,6,0,12,11,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157917⟩, True.intro⟩, step157918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127060 : Forces 14 118 13 [1,6,0,0,11,9,10,8,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step127061 : Forces 14 118 13 [1,6,0,0,11,9,10,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78777 : Forces 14 118 12 [1,6,0,0,11,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127058⟩, step127059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127060⟩, True.intro⟩, step127061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78778 : Forces 14 118 12 [1,6,0,0,0,9,10,8,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step78779 : Forces 14 118 12 [1,6,0,0,0,9,10,8,0,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step40916 : Forces 14 118 11 [1,6,0,0,0,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78775⟩, step78776⟩, step78777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78778⟩, True.intro⟩, step78779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40917 : Forces 14 118 11 [1,6,0,0,0,9,0,8,10,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x6cd5a86ad235682a51cc4cf34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step40918 : Forces 14 118 11 [1,6,0,0,0,9,0,8,0,4,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21843 : Forces 14 118 10 [1,6,0,0,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40913⟩, step40914⟩, step40915⟩, True.intro⟩, step40916⟩, True.intro⟩, step40917⟩, True.intro⟩, step40918⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
