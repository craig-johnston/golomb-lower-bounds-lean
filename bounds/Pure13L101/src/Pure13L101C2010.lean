import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96962 : Forces 13 101 10 [3,1,0,0,0,6,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96963 : Forces 13 101 10 [3,1,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step162288 : Forces 13 101 11 [3,1,0,9,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162289 : Forces 13 101 11 [3,1,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step247952 : Forces 13 101 12 [3,1,0,9,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247953 : Forces 13 101 12 [3,1,11,9,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step247954 : Forces 13 101 12 [3,1,0,9,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step247955 : Forces 13 101 12 [3,1,0,9,10,6,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step247956 : Forces 13 101 12 [3,1,0,9,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162290 : Forces 13 101 11 [3,1,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247954⟩, True.intro⟩, step247955⟩, step247956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247957 : Forces 13 101 12 [3,1,0,9,0,6,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247958 : Forces 13 101 12 [3,1,11,9,0,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step344643 : Forces 13 101 13 [3,1,0,9,11,6,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344644 : Forces 13 101 13 [3,1,12,9,11,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344645 : Forces 13 101 13 [3,1,0,9,11,6,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344646 : Forces 13 101 13 [3,1,0,9,11,6,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247959 : Forces 13 101 12 [3,1,0,9,11,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344645⟩, step344646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344647 : Forces 13 101 13 [3,1,0,9,0,6,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344648 : Forces 13 101 13 [3,1,12,9,0,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344649 : Forces 13 101 13 [3,1,0,9,12,6,10,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step344650 : Forces 13 101 13 [3,1,0,9,0,6,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247960 : Forces 13 101 12 [3,1,0,9,0,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344648⟩, True.intro⟩, step344649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247961 : Forces 13 101 12 [3,1,0,9,0,6,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162291 : Forces 13 101 11 [3,1,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247958⟩, True.intro⟩, step247959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247960⟩, step247961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247962 : Forces 13 101 12 [3,1,0,9,0,6,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step401822 : Forces 13 101 14 [3,1,11,9,0,6,0,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step431177 : Forces 13 101 15 [3,1,11,9,13,6,0,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431178 : Forces 13 101 15 [3,1,11,9,13,6,14,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step431179 : Forces 13 101 15 [3,1,11,9,13,6,0,8,10,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step401823 : Forces 13 101 14 [3,1,11,9,13,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step431177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431178⟩, True.intro⟩, True.intro⟩, step431179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401824 : Forces 13 101 14 [3,1,11,9,0,6,13,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step401825 : Forces 13 101 14 [3,1,11,9,0,6,0,8,10,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step344651 : Forces 13 101 13 [3,1,11,9,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step401822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401823⟩, True.intro⟩, step401824⟩, True.intro⟩, True.intro⟩, step401825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247963 : Forces 13 101 12 [3,1,11,9,0,6,0,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344651
  decide +kernel

theorem step344652 : Forces 13 101 13 [3,1,0,9,11,6,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344653 : Forces 13 101 13 [3,1,12,9,11,6,0,8,10,0,5,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step344654 : Forces 13 101 13 [3,1,0,9,11,6,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step344655 : Forces 13 101 13 [3,1,0,9,11,6,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247964 : Forces 13 101 12 [3,1,0,9,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344654⟩, True.intro⟩, True.intro⟩, step344655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344656 : Forces 13 101 13 [3,1,0,9,0,6,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344657 : Forces 13 101 13 [3,1,12,9,0,6,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step344658 : Forces 13 101 13 [3,1,0,9,12,6,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step344659 : Forces 13 101 13 [3,1,0,9,0,6,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247965 : Forces 13 101 12 [3,1,0,9,0,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344657⟩, True.intro⟩, step344658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247966 : Forces 13 101 12 [3,1,0,9,0,6,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162292 : Forces 13 101 11 [3,1,0,9,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247963⟩, True.intro⟩, step247964⟩, True.intro⟩, step247965⟩, True.intro⟩, True.intro⟩, step247966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247967 : Forces 13 101 12 [3,1,0,9,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247968 : Forces 13 101 12 [3,1,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247969 : Forces 13 101 12 [3,1,0,9,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step247970 : Forces 13 101 12 [3,1,0,9,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step344660 : Forces 13 101 13 [3,1,0,9,0,6,0,8,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344661 : Forces 13 101 13 [3,1,12,9,0,6,0,8,11,10,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step344662 : Forces 13 101 13 [3,1,0,9,12,6,0,8,11,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step344663 : Forces 13 101 13 [3,1,0,9,0,6,12,8,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step247971 : Forces 13 101 12 [3,1,0,9,0,6,0,8,11,10,5,2] [] Required := by
  refine splitGap ?_ step344660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344661⟩, True.intro⟩, step344662⟩, True.intro⟩, step344663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162293 : Forces 13 101 11 [3,1,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step247967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247968⟩, True.intro⟩, step247969⟩, True.intro⟩, step247970⟩, True.intro⟩, step247971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96964 : Forces 13 101 10 [3,1,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162289⟩, True.intro⟩, step162290⟩, True.intro⟩, step162291⟩, True.intro⟩, step162292⟩, step162293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162294 : Forces 13 101 11 [3,1,0,0,9,6,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step162295 : Forces 13 101 11 [3,1,10,0,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step247972 : Forces 13 101 12 [3,1,0,10,9,6,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247973 : Forces 13 101 12 [3,1,11,10,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step247974 : Forces 13 101 12 [3,1,0,10,9,6,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step247975 : Forces 13 101 12 [3,1,0,10,9,6,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step344664 : Forces 13 101 13 [3,1,0,10,9,6,0,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344665 : Forces 13 101 13 [3,1,12,10,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344666 : Forces 13 101 13 [3,1,0,10,9,6,12,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step401826 : Forces 13 101 14 [3,1,0,10,9,6,0,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401827 : Forces 13 101 14 [3,1,13,10,9,6,0,8,12,11,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step401828 : Forces 13 101 14 [3,1,0,10,9,6,13,8,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step344667 : Forces 13 101 13 [3,1,0,10,9,6,0,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step401826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247976 : Forces 13 101 12 [3,1,0,10,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step344664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344666⟩, True.intro⟩, step344667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162296 : Forces 13 101 11 [3,1,0,10,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247974⟩, True.intro⟩, step247975⟩, step247976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247977 : Forces 13 101 12 [3,1,0,0,9,6,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247978 : Forces 13 101 12 [3,1,11,0,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344668 : Forces 13 101 13 [3,1,0,11,9,6,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344669 : Forces 13 101 13 [3,1,12,11,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step344670 : Forces 13 101 13 [3,1,0,11,9,6,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step401829 : Forces 13 101 14 [3,1,0,11,9,6,10,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401830 : Forces 13 101 14 [3,1,13,11,9,6,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401831 : Forces 13 101 14 [3,1,0,11,9,6,10,8,13,12,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step344671 : Forces 13 101 13 [3,1,0,11,9,6,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step401829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247979 : Forces 13 101 12 [3,1,0,11,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344670⟩, step344671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344672 : Forces 13 101 13 [3,1,0,0,9,6,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344673 : Forces 13 101 13 [3,1,12,0,9,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step401832 : Forces 13 101 14 [3,1,0,12,9,6,10,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401833 : Forces 13 101 14 [3,1,13,12,9,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step401834 : Forces 13 101 14 [3,1,0,12,9,6,10,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step344674 : Forces 13 101 13 [3,1,0,12,9,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step401832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344675 : Forces 13 101 13 [3,1,0,0,9,6,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247980 : Forces 13 101 12 [3,1,0,0,9,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344673⟩, step344674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247981 : Forces 13 101 12 [3,1,0,0,9,6,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162297 : Forces 13 101 11 [3,1,0,0,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247978⟩, step247979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247980⟩, step247981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247982 : Forces 13 101 12 [3,1,0,0,9,6,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step247983 : Forces 13 101 12 [3,1,11,0,9,6,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344676 : Forces 13 101 13 [3,1,0,11,9,6,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344677 : Forces 13 101 13 [3,1,12,11,9,6,0,8,10,0,5,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step344678 : Forces 13 101 13 [3,1,0,11,9,6,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step401835 : Forces 13 101 14 [3,1,0,11,9,6,0,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401836 : Forces 13 101 14 [3,1,13,11,9,6,0,8,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401837 : Forces 13 101 14 [3,1,0,11,9,6,13,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step344679 : Forces 13 101 13 [3,1,0,11,9,6,0,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step401835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247984 : Forces 13 101 12 [3,1,0,11,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344678⟩, True.intro⟩, True.intro⟩, step344679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344680 : Forces 13 101 13 [3,1,0,0,9,6,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344681 : Forces 13 101 13 [3,1,12,0,9,6,11,8,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step401838 : Forces 13 101 14 [3,1,0,12,9,6,11,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401839 : Forces 13 101 14 [3,1,13,12,9,6,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step401840 : Forces 13 101 14 [3,1,0,12,9,6,11,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step344682 : Forces 13 101 13 [3,1,0,12,9,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step401838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344683 : Forces 13 101 13 [3,1,0,0,9,6,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247985 : Forces 13 101 12 [3,1,0,0,9,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344681⟩, step344682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247986 : Forces 13 101 12 [3,1,0,0,9,6,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162298 : Forces 13 101 11 [3,1,0,0,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247983⟩, step247984⟩, True.intro⟩, True.intro⟩, step247985⟩, True.intro⟩, True.intro⟩, step247986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162299 : Forces 13 101 11 [3,1,0,0,9,6,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96965 : Forces 13 101 10 [3,1,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162295⟩, step162296⟩, True.intro⟩, True.intro⟩, step162297⟩, True.intro⟩, step162298⟩, step162299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162300 : Forces 13 101 11 [3,1,0,0,0,6,9,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step162301 : Forces 13 101 11 [3,1,10,0,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x32992940d24420c2104),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step247987 : Forces 13 101 12 [3,1,0,10,0,6,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247988 : Forces 13 101 12 [3,1,11,10,0,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step247989 : Forces 13 101 12 [3,1,0,10,11,6,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step344684 : Forces 13 101 13 [3,1,0,10,0,6,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344685 : Forces 13 101 13 [3,1,12,10,0,6,9,8,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step344686 : Forces 13 101 13 [3,1,0,10,12,6,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344687 : Forces 13 101 13 [3,1,0,10,0,6,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247990 : Forces 13 101 12 [3,1,0,10,0,6,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344685⟩, True.intro⟩, step344686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344688 : Forces 13 101 13 [3,1,0,10,0,6,9,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344689 : Forces 13 101 13 [3,1,12,10,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344690 : Forces 13 101 13 [3,1,0,10,12,6,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344691 : Forces 13 101 13 [3,1,0,10,0,6,9,8,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step247991 : Forces 13 101 12 [3,1,0,10,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step344688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344689⟩, True.intro⟩, step344690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162302 : Forces 13 101 11 [3,1,0,10,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247988⟩, True.intro⟩, step247989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247990⟩, step247991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247992 : Forces 13 101 12 [3,1,0,0,10,6,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247993 : Forces 13 101 12 [3,1,11,0,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344692 : Forces 13 101 13 [3,1,0,11,10,6,9,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344693 : Forces 13 101 13 [3,1,12,11,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step401841 : Forces 13 101 14 [3,1,0,11,10,6,9,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401842 : Forces 13 101 14 [3,1,13,11,10,6,9,8,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step401843 : Forces 13 101 14 [3,1,0,11,10,6,9,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344694 : Forces 13 101 13 [3,1,0,11,10,6,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step401841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344695 : Forces 13 101 13 [3,1,0,11,10,6,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247994 : Forces 13 101 12 [3,1,0,11,10,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344694⟩, step344695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344696 : Forces 13 101 13 [3,1,0,0,10,6,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344697 : Forces 13 101 13 [3,1,12,0,10,6,9,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344698 : Forces 13 101 13 [3,1,0,12,10,6,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344699 : Forces 13 101 13 [3,1,0,0,10,6,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247995 : Forces 13 101 12 [3,1,0,0,10,6,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344697⟩, step344698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247996 : Forces 13 101 12 [3,1,0,0,10,6,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162303 : Forces 13 101 11 [3,1,0,0,10,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247993⟩, step247994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247995⟩, step247996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247997 : Forces 13 101 12 [3,1,0,0,0,6,9,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step247998 : Forces 13 101 12 [3,1,11,0,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344700 : Forces 13 101 13 [3,1,0,11,0,6,9,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344701 : Forces 13 101 13 [3,1,12,11,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step344702 : Forces 13 101 13 [3,1,0,11,12,6,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step344703 : Forces 13 101 13 [3,1,0,11,0,6,9,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247999 : Forces 13 101 12 [3,1,0,11,0,6,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344701⟩, True.intro⟩, step344702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248000 : Forces 13 101 12 [3,1,0,0,11,6,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step248001 : Forces 13 101 12 [3,1,0,0,0,6,9,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162304 : Forces 13 101 11 [3,1,0,0,0,6,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247998⟩, step247999⟩, step248000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162305 : Forces 13 101 11 [3,1,0,0,0,6,9,8,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96966 : Forces 13 101 10 [3,1,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162301⟩, step162302⟩, step162303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162304⟩, step162305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162306 : Forces 13 101 11 [3,1,0,0,0,6,0,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step344704 : Forces 13 101 13 [3,1,10,0,0,6,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step401844 : Forces 13 101 14 [3,1,10,12,0,6,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step444066 : Forces 13 101 16 [3,1,10,12,13,6,0,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444067 : Forces 13 101 16 [3,1,10,12,13,6,15,8,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step444068 : Forces 13 101 16 [3,1,10,12,13,6,0,8,9,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431180 : Forces 13 101 15 [3,1,10,12,13,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444067⟩, True.intro⟩, True.intro⟩, step444068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401845 : Forces 13 101 14 [3,1,10,12,13,6,0,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431180
  decide +kernel

theorem step444069 : Forces 13 101 16 [3,1,10,12,0,6,13,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step444070 : Forces 13 101 16 [3,1,10,12,15,6,13,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step444071 : Forces 13 101 16 [3,1,10,12,0,6,13,8,9,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431181 : Forces 13 101 15 [3,1,10,12,0,6,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401846 : Forces 13 101 14 [3,1,10,12,0,6,13,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431181
  decide +kernel

theorem step401847 : Forces 13 101 14 [3,1,10,12,0,6,0,8,9,13,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step344705 : Forces 13 101 13 [3,1,10,12,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401845⟩, True.intro⟩, step401846⟩, True.intro⟩, True.intro⟩, step401847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401848 : Forces 13 101 14 [3,1,10,0,12,6,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step444072 : Forces 13 101 16 [3,1,10,13,12,6,0,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444073 : Forces 13 101 16 [3,1,10,13,12,6,15,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step444074 : Forces 13 101 16 [3,1,10,13,12,6,0,8,9,15,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step431182 : Forces 13 101 15 [3,1,10,13,12,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444073⟩, True.intro⟩, True.intro⟩, step444074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401849 : Forces 13 101 14 [3,1,10,13,12,6,0,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431182
  decide +kernel

theorem step444075 : Forces 13 101 16 [3,1,10,0,12,6,13,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444076 : Forces 13 101 16 [3,1,10,15,12,6,13,8,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step444077 : Forces 13 101 16 [3,1,10,0,12,6,13,8,9,15,5,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step431183 : Forces 13 101 15 [3,1,10,0,12,6,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401850 : Forces 13 101 14 [3,1,10,0,12,6,13,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431183
  decide +kernel

theorem step401851 : Forces 13 101 14 [3,1,10,0,12,6,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344706 : Forces 13 101 13 [3,1,10,0,12,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401849⟩, True.intro⟩, True.intro⟩, step401850⟩, True.intro⟩, True.intro⟩, step401851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401852 : Forces 13 101 14 [3,1,10,0,0,6,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step444078 : Forces 13 101 16 [3,1,10,13,0,6,12,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step449094 : Forces 13 101 17 [3,1,10,13,15,6,12,8,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449095 : Forces 13 101 17 [3,1,10,13,15,6,12,8,9,16,5,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step444079 : Forces 13 101 16 [3,1,10,13,15,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step449094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444080 : Forces 13 101 16 [3,1,10,13,0,6,12,8,9,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step431184 : Forces 13 101 15 [3,1,10,13,0,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401853 : Forces 13 101 14 [3,1,10,13,0,6,12,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431184
  decide +kernel

theorem step444081 : Forces 13 101 16 [3,1,10,0,13,6,12,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444082 : Forces 13 101 16 [3,1,10,15,13,6,12,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step444083 : Forces 13 101 16 [3,1,10,0,13,6,12,8,9,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step431185 : Forces 13 101 15 [3,1,10,0,13,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401854 : Forces 13 101 14 [3,1,10,0,13,6,12,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431185
  decide +kernel

theorem step401855 : Forces 13 101 14 [3,1,10,0,0,6,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344707 : Forces 13 101 13 [3,1,10,0,0,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401853⟩, step401854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344708 : Forces 13 101 13 [3,1,10,0,0,6,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248002 : Forces 13 101 12 [3,1,10,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step344704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step344705⟩, step344706⟩, True.intro⟩, step344707⟩, True.intro⟩, True.intro⟩, step344708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162307 : Forces 13 101 11 [3,1,10,0,0,6,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step248002
  decide +kernel

theorem step248003 : Forces 13 101 12 [3,1,0,10,0,6,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step401856 : Forces 13 101 14 [3,1,11,10,0,6,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step431186 : Forces 13 101 15 [3,1,11,10,13,6,0,8,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431187 : Forces 13 101 15 [3,1,11,10,13,6,14,8,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step431188 : Forces 13 101 15 [3,1,11,10,13,6,0,8,9,14,5,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step401857 : Forces 13 101 14 [3,1,11,10,13,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step431186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431187⟩, True.intro⟩, True.intro⟩, step431188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401858 : Forces 13 101 14 [3,1,11,10,0,6,13,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401859 : Forces 13 101 14 [3,1,11,10,0,6,0,8,9,13,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step344709 : Forces 13 101 13 [3,1,11,10,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401857⟩, True.intro⟩, step401858⟩, True.intro⟩, True.intro⟩, step401859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248004 : Forces 13 101 12 [3,1,11,10,0,6,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344709
  decide +kernel

theorem step248005 : Forces 13 101 12 [3,1,0,10,11,6,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step248006 : Forces 13 101 12 [3,1,0,10,0,6,11,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step344710 : Forces 13 101 13 [3,1,0,10,0,6,0,8,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344711 : Forces 13 101 13 [3,1,12,10,0,6,0,8,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344712 : Forces 13 101 13 [3,1,0,10,12,6,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344713 : Forces 13 101 13 [3,1,0,10,0,6,12,8,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step248007 : Forces 13 101 12 [3,1,0,10,0,6,0,8,9,11,5,2] [] Required := by
  refine splitGap ?_ step344710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344711⟩, True.intro⟩, step344712⟩, True.intro⟩, step344713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162308 : Forces 13 101 11 [3,1,0,10,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step248003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248004⟩, True.intro⟩, step248005⟩, True.intro⟩, step248006⟩, True.intro⟩, True.intro⟩, step248007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248008 : Forces 13 101 12 [3,1,0,0,10,6,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step401860 : Forces 13 101 14 [3,1,11,0,10,6,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431189 : Forces 13 101 15 [3,1,11,13,10,6,0,8,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431190 : Forces 13 101 15 [3,1,11,13,10,6,14,8,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step431191 : Forces 13 101 15 [3,1,11,13,10,6,0,8,9,14,5,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step401861 : Forces 13 101 14 [3,1,11,13,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step431189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431190⟩, True.intro⟩, True.intro⟩, step431191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431192 : Forces 13 101 15 [3,1,11,0,10,6,13,8,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431193 : Forces 13 101 15 [3,1,11,14,10,6,13,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431194 : Forces 13 101 15 [3,1,11,0,10,6,13,8,9,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step401862 : Forces 13 101 14 [3,1,11,0,10,6,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step431192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401863 : Forces 13 101 14 [3,1,11,0,10,6,0,8,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step344714 : Forces 13 101 13 [3,1,11,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401861⟩, True.intro⟩, True.intro⟩, step401862⟩, True.intro⟩, True.intro⟩, step401863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248009 : Forces 13 101 12 [3,1,11,0,10,6,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344714
  decide +kernel

theorem step344715 : Forces 13 101 13 [3,1,0,11,10,6,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344716 : Forces 13 101 13 [3,1,12,11,10,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401864 : Forces 13 101 14 [3,1,0,11,10,6,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401865 : Forces 13 101 14 [3,1,13,11,10,6,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step401866 : Forces 13 101 14 [3,1,0,11,10,6,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344717 : Forces 13 101 13 [3,1,0,11,10,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344718 : Forces 13 101 13 [3,1,0,11,10,6,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248010 : Forces 13 101 12 [3,1,0,11,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step344715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344717⟩, True.intro⟩, True.intro⟩, step344718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248011 : Forces 13 101 12 [3,1,0,0,10,6,11,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248012 : Forces 13 101 12 [3,1,0,0,10,6,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162309 : Forces 13 101 11 [3,1,0,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step248008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248009⟩, step248010⟩, True.intro⟩, True.intro⟩, step248011⟩, True.intro⟩, True.intro⟩, step248012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248013 : Forces 13 101 12 [3,1,0,0,0,6,10,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248014 : Forces 13 101 12 [3,1,11,0,0,6,10,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step344719 : Forces 13 101 13 [3,1,0,11,0,6,10,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344720 : Forces 13 101 13 [3,1,12,11,0,6,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step344721 : Forces 13 101 13 [3,1,0,11,12,6,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step344722 : Forces 13 101 13 [3,1,0,11,0,6,10,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248015 : Forces 13 101 12 [3,1,0,11,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step344719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344720⟩, True.intro⟩, step344721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248016 : Forces 13 101 12 [3,1,0,0,11,6,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step248017 : Forces 13 101 12 [3,1,0,0,0,6,10,8,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162310 : Forces 13 101 11 [3,1,0,0,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step248013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248014⟩, step248015⟩, step248016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162311 : Forces 13 101 11 [3,1,0,0,0,6,0,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step96967 : Forces 13 101 10 [3,1,0,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step162306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162307⟩, step162308⟩, step162309⟩, True.intro⟩, step162310⟩, True.intro⟩, True.intro⟩, step162311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162312 : Forces 13 101 11 [3,1,0,0,0,6,0,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162313 : Forces 13 101 11 [3,1,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248018 : Forces 13 101 12 [3,1,0,10,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248019 : Forces 13 101 12 [3,1,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step344723 : Forces 13 101 13 [3,1,0,10,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344724 : Forces 13 101 13 [3,1,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401867 : Forces 13 101 14 [3,1,0,10,11,6,12,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401868 : Forces 13 101 14 [3,1,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401869 : Forces 13 101 14 [3,1,0,10,11,6,12,8,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step344725 : Forces 13 101 13 [3,1,0,10,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step401867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344726 : Forces 13 101 13 [3,1,0,10,11,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step248020 : Forces 13 101 12 [3,1,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step344723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344725⟩, True.intro⟩, step344726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344727 : Forces 13 101 13 [3,1,0,10,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344728 : Forces 13 101 13 [3,1,12,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401870 : Forces 13 101 14 [3,1,0,10,12,6,11,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401871 : Forces 13 101 14 [3,1,13,10,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401872 : Forces 13 101 14 [3,1,0,10,12,6,11,8,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step344729 : Forces 13 101 13 [3,1,0,10,12,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step401870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401873 : Forces 13 101 14 [3,1,0,10,0,6,11,8,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401874 : Forces 13 101 14 [3,1,13,10,0,6,11,8,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401875 : Forces 13 101 14 [3,1,0,10,13,6,11,8,12,9,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step344730 : Forces 13 101 13 [3,1,0,10,0,6,11,8,12,9,5,2] [] Required := by
  refine splitGap ?_ step401873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401874⟩, True.intro⟩, step401875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248021 : Forces 13 101 12 [3,1,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step344727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344728⟩, True.intro⟩, step344729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344731 : Forces 13 101 13 [3,1,0,10,0,6,0,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344732 : Forces 13 101 13 [3,1,12,10,0,6,0,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344733 : Forces 13 101 13 [3,1,0,10,12,6,0,8,11,9,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step344734 : Forces 13 101 13 [3,1,0,10,0,6,12,8,11,9,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step248022 : Forces 13 101 12 [3,1,0,10,0,6,0,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step344731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344732⟩, True.intro⟩, step344733⟩, True.intro⟩, step344734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162314 : Forces 13 101 11 [3,1,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step248018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248019⟩, True.intro⟩, step248020⟩, True.intro⟩, step248021⟩, True.intro⟩, step248022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162315 : Forces 13 101 11 [3,1,0,0,10,6,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step162316 : Forces 13 101 11 [3,1,0,0,0,6,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step162317 : Forces 13 101 11 [3,1,0,0,0,6,0,8,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step96968 : Forces 13 101 10 [3,1,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step162312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162313⟩, step162314⟩, step162315⟩, True.intro⟩, step162316⟩, True.intro⟩, step162317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47212 : Forces 13 101 9 [3,1,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step96962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96963⟩, step96964⟩, step96965⟩, True.intro⟩, step96966⟩, True.intro⟩, step96967⟩, step96968⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
