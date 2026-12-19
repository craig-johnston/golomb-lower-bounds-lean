import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22879 : Forces 13 101 9 [1,2,0,0,0,6,0,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22880 : Forces 13 101 9 [1,2,8,0,0,6,0,0,0,7,4,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step22881 : Forces 13 101 9 [1,2,0,8,0,6,0,0,0,7,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step101804 : Forces 13 101 11 [1,2,0,0,8,6,0,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step101805 : Forces 13 101 11 [1,2,10,0,8,6,0,0,0,7,4,5] [] Required := by
  refine priced 10000 [(10000,p 0x9a239ce)] ?_
  decide +kernel

theorem step101806 : Forces 13 101 11 [1,2,0,10,8,6,0,0,0,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a89e39cc1c318818c2),(3334,p 0x9a239ce),(3333,p 0x4210)] ?_
  decide +kernel

theorem step101807 : Forces 13 101 11 [1,2,0,0,8,6,10,0,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step254628 : Forces 13 101 13 [1,2,0,0,8,6,0,10,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step254629 : Forces 13 101 13 [1,2,12,0,8,6,0,10,0,7,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step349757 : Forces 13 101 14 [1,2,0,12,8,6,0,10,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349758 : Forces 13 101 14 [1,2,13,12,8,6,0,10,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432327 : Forces 13 101 16 [1,2,0,12,8,6,13,10,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432328 : Forces 13 101 16 [1,2,15,12,8,6,13,10,0,7,4,5] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step432329 : Forces 13 101 16 [1,2,0,12,8,6,13,10,15,7,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step404275 : Forces 13 101 15 [1,2,0,12,8,6,13,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step432327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349759 : Forces 13 101 14 [1,2,0,12,8,6,13,10,0,7,4,5] [] Required := by
  refine advance 4 6 ?_ step404275
  decide +kernel

theorem step349760 : Forces 13 101 14 [1,2,0,12,8,6,0,10,13,7,4,5] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step254630 : Forces 13 101 13 [1,2,0,12,8,6,0,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step349757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349759⟩, True.intro⟩, step349760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254631 : Forces 13 101 13 [1,2,0,0,8,6,12,10,0,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step254632 : Forces 13 101 13 [1,2,0,0,8,6,0,10,12,7,4,5] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step167429 : Forces 13 101 12 [1,2,0,0,8,6,0,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step254628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254629⟩, step254630⟩, True.intro⟩, True.intro⟩, step254631⟩, True.intro⟩, step254632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101808 : Forces 13 101 11 [1,2,0,0,8,6,0,10,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167429
  decide +kernel

theorem step101809 : Forces 13 101 11 [1,2,0,0,8,6,0,0,10,7,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step51299 : Forces 13 101 10 [1,2,0,0,8,6,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101805⟩, step101806⟩, True.intro⟩, True.intro⟩, step101807⟩, step101808⟩, step101809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22882 : Forces 13 101 9 [1,2,0,0,8,6,0,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51299
  decide +kernel

theorem step101810 : Forces 13 101 11 [1,2,0,0,0,6,8,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step101811 : Forces 13 101 11 [1,2,10,0,0,6,8,0,0,7,4,5] [] Required := by
  refine priced 2 [(1,p 0x1321081a2108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step254633 : Forces 13 101 13 [1,2,0,10,0,6,8,0,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step254634 : Forces 13 101 13 [1,2,12,10,0,6,8,0,0,7,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254635 : Forces 13 101 13 [1,2,0,10,12,6,8,0,0,7,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step349761 : Forces 13 101 14 [1,2,0,10,0,6,8,12,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349762 : Forces 13 101 14 [1,2,13,10,0,6,8,12,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432330 : Forces 13 101 16 [1,2,0,10,13,6,8,12,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432331 : Forces 13 101 16 [1,2,15,10,13,6,8,12,0,7,4,5] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step432332 : Forces 13 101 16 [1,2,0,10,13,6,8,12,15,7,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step404276 : Forces 13 101 15 [1,2,0,10,13,6,8,12,0,7,4,5] [] Required := by
  refine splitGap ?_ step432330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349763 : Forces 13 101 14 [1,2,0,10,13,6,8,12,0,7,4,5] [] Required := by
  refine advance 5 7 ?_ step404276
  decide +kernel

theorem step349764 : Forces 13 101 14 [1,2,0,10,0,6,8,12,13,7,4,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step254636 : Forces 13 101 13 [1,2,0,10,0,6,8,12,0,7,4,5] [] Required := by
  refine splitGap ?_ step349761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349762⟩, True.intro⟩, step349763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254637 : Forces 13 101 13 [1,2,0,10,0,6,8,0,12,7,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step167430 : Forces 13 101 12 [1,2,0,10,0,6,8,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step254633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254634⟩, True.intro⟩, step254635⟩, True.intro⟩, True.intro⟩, step254636⟩, step254637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101812 : Forces 13 101 11 [1,2,0,10,0,6,8,0,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167430
  decide +kernel

theorem step101813 : Forces 13 101 11 [1,2,0,0,10,6,8,0,0,7,4,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step101814 : Forces 13 101 11 [1,2,0,0,0,6,8,10,0,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x52523491c318818c2),(3334,p 0x2529162108)] ?_
  decide +kernel

theorem step101815 : Forces 13 101 11 [1,2,0,0,0,6,8,0,10,7,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step51300 : Forces 13 101 10 [1,2,0,0,0,6,8,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101811⟩, step101812⟩, step101813⟩, True.intro⟩, True.intro⟩, step101814⟩, step101815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22883 : Forces 13 101 9 [1,2,0,0,0,6,8,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51300
  decide +kernel

theorem step101816 : Forces 13 101 11 [1,2,0,0,0,6,0,8,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step101817 : Forces 13 101 11 [1,2,10,0,0,6,0,8,0,7,4,5] [] Required := by
  refine priced 10001 [(870,p 0xc96941120e61a68841842082102),(434,p 0xa9294111ce61a58841842082102),(2609,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step254638 : Forces 13 101 13 [1,2,0,10,0,6,0,8,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step254639 : Forces 13 101 13 [1,2,12,10,0,6,0,8,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step349765 : Forces 13 101 14 [1,2,0,10,12,6,0,8,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349766 : Forces 13 101 14 [1,2,13,10,12,6,0,8,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404277 : Forces 13 101 15 [1,2,0,10,12,6,13,8,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404278 : Forces 13 101 15 [1,2,14,10,12,6,13,8,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404279 : Forces 13 101 15 [1,2,0,10,12,6,13,8,14,7,4,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step349767 : Forces 13 101 14 [1,2,0,10,12,6,13,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step404277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349768 : Forces 13 101 14 [1,2,0,10,12,6,0,8,13,7,4,5] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step254640 : Forces 13 101 13 [1,2,0,10,12,6,0,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step349765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349767⟩, True.intro⟩, step349768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349769 : Forces 13 101 14 [1,2,0,10,0,6,12,8,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349770 : Forces 13 101 14 [1,2,13,10,0,6,12,8,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404280 : Forces 13 101 15 [1,2,0,10,13,6,12,8,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404281 : Forces 13 101 15 [1,2,14,10,13,6,12,8,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404282 : Forces 13 101 15 [1,2,0,10,13,6,12,8,14,7,4,5] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step349771 : Forces 13 101 14 [1,2,0,10,13,6,12,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step404280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349772 : Forces 13 101 14 [1,2,0,10,0,6,12,8,13,7,4,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step254641 : Forces 13 101 13 [1,2,0,10,0,6,12,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step349769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349770⟩, True.intro⟩, step349771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254642 : Forces 13 101 13 [1,2,0,10,0,6,0,8,12,7,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step167431 : Forces 13 101 12 [1,2,0,10,0,6,0,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step254638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254639⟩, True.intro⟩, step254640⟩, True.intro⟩, step254641⟩, True.intro⟩, step254642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101818 : Forces 13 101 11 [1,2,0,10,0,6,0,8,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167431
  decide +kernel

theorem step101819 : Forces 13 101 11 [1,2,0,0,10,6,0,8,0,7,4,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step101820 : Forces 13 101 11 [1,2,0,0,0,6,10,8,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101821 : Forces 13 101 11 [1,2,0,0,0,6,0,8,10,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51301 : Forces 13 101 10 [1,2,0,0,0,6,0,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step101816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101817⟩, step101818⟩, step101819⟩, True.intro⟩, step101820⟩, True.intro⟩, step101821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22884 : Forces 13 101 9 [1,2,0,0,0,6,0,8,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51301
  decide +kernel

theorem step22885 : Forces 13 101 9 [1,2,0,0,0,6,0,0,8,7,4,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10644 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step22879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22880⟩, step22881⟩, step22882⟩, True.intro⟩, step22883⟩, step22884⟩, step22885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10645 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10646 : Forces 13 101 8 [1,2,7,0,0,0,6,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
