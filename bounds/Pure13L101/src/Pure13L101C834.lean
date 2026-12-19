import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step68522 : Forces 13 101 10 [1,3,0,0,5,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step68523 : Forces 13 101 10 [1,3,9,0,5,7,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step125094 : Forces 13 101 11 [1,3,0,9,5,7,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step125095 : Forces 13 101 11 [1,3,10,9,5,7,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step198940 : Forces 13 101 12 [1,3,0,9,5,7,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step198941 : Forces 13 101 12 [1,3,11,9,5,7,10,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step198942 : Forces 13 101 12 [1,3,0,9,5,7,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step368531 : Forces 13 101 14 [1,3,0,9,5,7,10,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368532 : Forces 13 101 14 [1,3,13,9,5,7,10,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step436318 : Forces 13 101 16 [1,3,0,9,5,7,10,13,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436319 : Forces 13 101 16 [1,3,15,9,5,7,10,13,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step436320 : Forces 13 101 16 [1,3,0,9,5,7,10,13,11,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step413940 : Forces 13 101 15 [1,3,0,9,5,7,10,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step436318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368533 : Forces 13 101 14 [1,3,0,9,5,7,10,13,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step413940
  decide +kernel

theorem step368534 : Forces 13 101 14 [1,3,0,9,5,7,10,0,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step288733 : Forces 13 101 13 [1,3,0,9,5,7,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step368531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368533⟩, True.intro⟩, step368534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198943 : Forces 13 101 12 [1,3,0,9,5,7,10,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288733
  decide +kernel

theorem step198944 : Forces 13 101 12 [1,3,0,9,5,7,10,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step125096 : Forces 13 101 11 [1,3,0,9,5,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step198940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198942⟩, step198943⟩, step198944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198945 : Forces 13 101 12 [1,3,0,9,5,7,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198946 : Forces 13 101 12 [1,3,11,9,5,7,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step198947 : Forces 13 101 12 [1,3,0,9,5,7,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step198948 : Forces 13 101 12 [1,3,0,9,5,7,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step368535 : Forces 13 101 14 [1,3,0,9,5,7,0,10,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368536 : Forces 13 101 14 [1,3,13,9,5,7,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step436321 : Forces 13 101 16 [1,3,0,9,5,7,13,10,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436322 : Forces 13 101 16 [1,3,15,9,5,7,13,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436323 : Forces 13 101 16 [1,3,0,9,5,7,13,10,15,11,6,2] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step413941 : Forces 13 101 15 [1,3,0,9,5,7,13,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step436321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368537 : Forces 13 101 14 [1,3,0,9,5,7,13,10,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step413941
  decide +kernel

theorem step436324 : Forces 13 101 16 [1,3,0,9,5,7,0,10,13,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436325 : Forces 13 101 16 [1,3,15,9,5,7,0,10,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436326 : Forces 13 101 16 [1,3,0,9,5,7,15,10,13,11,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step413942 : Forces 13 101 15 [1,3,0,9,5,7,0,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step436324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368538 : Forces 13 101 14 [1,3,0,9,5,7,0,10,13,11,6,2] [] Required := by
  refine advance 3 5 ?_ step413942
  decide +kernel

theorem step288734 : Forces 13 101 13 [1,3,0,9,5,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step368535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368537⟩, True.intro⟩, step368538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198949 : Forces 13 101 12 [1,3,0,9,5,7,0,10,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step288734
  decide +kernel

theorem step125097 : Forces 13 101 11 [1,3,0,9,5,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step198945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198947⟩, True.intro⟩, step198948⟩, step198949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198950 : Forces 13 101 12 [1,3,0,9,5,7,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198951 : Forces 13 101 12 [1,3,11,9,5,7,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step368539 : Forces 13 101 14 [1,3,0,9,5,7,11,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368540 : Forces 13 101 14 [1,3,13,9,5,7,11,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step368541 : Forces 13 101 14 [1,3,0,9,5,7,11,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step368542 : Forces 13 101 14 [1,3,0,9,5,7,11,0,10,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step288735 : Forces 13 101 13 [1,3,0,9,5,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step368539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368541⟩, True.intro⟩, step368542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198952 : Forces 13 101 12 [1,3,0,9,5,7,11,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288735
  decide +kernel

theorem step198953 : Forces 13 101 12 [1,3,0,9,5,7,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step198954 : Forces 13 101 12 [1,3,0,9,5,7,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step125098 : Forces 13 101 11 [1,3,0,9,5,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step198950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198952⟩, step198953⟩, True.intro⟩, step198954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198955 : Forces 13 101 12 [1,3,0,9,5,7,0,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step198956 : Forces 13 101 12 [1,3,11,9,5,7,0,0,0,10,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step198957 : Forces 13 101 12 [1,3,0,9,5,7,11,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step368543 : Forces 13 101 14 [1,3,0,9,5,7,0,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368544 : Forces 13 101 14 [1,3,13,9,5,7,0,11,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step436327 : Forces 13 101 16 [1,3,0,9,5,7,13,11,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436328 : Forces 13 101 16 [1,3,15,9,5,7,13,11,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436329 : Forces 13 101 16 [1,3,0,9,5,7,13,11,15,10,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step413943 : Forces 13 101 15 [1,3,0,9,5,7,13,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step436327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368545 : Forces 13 101 14 [1,3,0,9,5,7,13,11,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step413943
  decide +kernel

theorem step436330 : Forces 13 101 16 [1,3,0,9,5,7,0,11,13,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436331 : Forces 13 101 16 [1,3,15,9,5,7,0,11,13,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step449630 : Forces 13 101 18 [1,3,0,9,5,7,15,11,13,10,6,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449631 : Forces 13 101 18 [1,3,17,9,5,7,15,11,13,10,6,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step445895 : Forces 13 101 17 [1,3,0,9,5,7,15,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step449630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436332 : Forces 13 101 16 [1,3,0,9,5,7,15,11,13,10,6,2] [] Required := by
  refine advance 9 11 ?_ step445895
  decide +kernel

theorem step413944 : Forces 13 101 15 [1,3,0,9,5,7,0,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step436330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368546 : Forces 13 101 14 [1,3,0,9,5,7,0,11,13,10,6,2] [] Required := by
  refine advance 3 5 ?_ step413944
  decide +kernel

theorem step288736 : Forces 13 101 13 [1,3,0,9,5,7,0,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step368543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368545⟩, True.intro⟩, step368546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198958 : Forces 13 101 12 [1,3,0,9,5,7,0,11,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step288736
  decide +kernel

theorem step198959 : Forces 13 101 12 [1,3,0,9,5,7,0,0,11,10,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step125099 : Forces 13 101 11 [1,3,0,9,5,7,0,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step198955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198957⟩, step198958⟩, step198959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68524 : Forces 13 101 10 [1,3,0,9,5,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step125094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125096⟩, step125097⟩, step125098⟩, step125099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125100 : Forces 13 101 11 [1,3,0,0,5,7,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step125101 : Forces 13 101 11 [1,3,10,0,5,7,9,0,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x154c84202908),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step198960 : Forces 13 101 12 [1,3,0,10,5,7,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step198961 : Forces 13 101 12 [1,3,11,10,5,7,9,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step368547 : Forces 13 101 14 [1,3,0,10,5,7,9,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step368548 : Forces 13 101 14 [1,3,13,10,5,7,9,11,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step413945 : Forces 13 101 15 [1,3,0,10,5,7,9,11,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413946 : Forces 13 101 15 [1,3,14,10,5,7,9,11,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step413947 : Forces 13 101 15 [1,3,0,10,5,7,9,11,13,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step368549 : Forces 13 101 14 [1,3,0,10,5,7,9,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step413945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368550 : Forces 13 101 14 [1,3,0,10,5,7,9,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step288737 : Forces 13 101 13 [1,3,0,10,5,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step368547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368549⟩, step368550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198962 : Forces 13 101 12 [1,3,0,10,5,7,9,11,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288737
  decide +kernel

theorem step368551 : Forces 13 101 14 [1,3,0,10,5,7,9,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368552 : Forces 13 101 14 [1,3,13,10,5,7,9,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step368553 : Forces 13 101 14 [1,3,0,10,5,7,9,13,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step368554 : Forces 13 101 14 [1,3,0,10,5,7,9,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step288738 : Forces 13 101 13 [1,3,0,10,5,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step368551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368553⟩, True.intro⟩, step368554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198963 : Forces 13 101 12 [1,3,0,10,5,7,9,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288738
  decide +kernel

theorem step368555 : Forces 13 101 14 [1,3,0,10,5,7,9,0,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step368556 : Forces 13 101 14 [1,3,13,10,5,7,9,0,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368557 : Forces 13 101 14 [1,3,0,10,5,7,9,13,0,11,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step413948 : Forces 13 101 15 [1,3,0,10,5,7,9,0,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413949 : Forces 13 101 15 [1,3,14,10,5,7,9,0,13,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413950 : Forces 13 101 15 [1,3,0,10,5,7,9,14,13,11,6,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step368558 : Forces 13 101 14 [1,3,0,10,5,7,9,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step413948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288739 : Forces 13 101 13 [1,3,0,10,5,7,9,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step368555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368557⟩, step368558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198964 : Forces 13 101 12 [1,3,0,10,5,7,9,0,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step288739
  decide +kernel

theorem step125102 : Forces 13 101 11 [1,3,0,10,5,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step198960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198962⟩, step198963⟩, step198964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198965 : Forces 13 101 12 [1,3,0,0,5,7,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198966 : Forces 13 101 12 [1,3,11,0,5,7,9,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step198967 : Forces 13 101 12 [1,3,0,11,5,7,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step198968 : Forces 13 101 12 [1,3,0,0,5,7,9,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step198969 : Forces 13 101 12 [1,3,0,0,5,7,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step125103 : Forces 13 101 11 [1,3,0,0,5,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step198965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198966⟩, step198967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198968⟩, step198969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198970 : Forces 13 101 12 [1,3,0,0,5,7,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step198971 : Forces 13 101 12 [1,3,11,0,5,7,9,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step198972 : Forces 13 101 12 [1,3,0,11,5,7,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step198973 : Forces 13 101 12 [1,3,0,0,5,7,9,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step198974 : Forces 13 101 12 [1,3,0,0,5,7,9,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step125104 : Forces 13 101 11 [1,3,0,0,5,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step198970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198971⟩, step198972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198973⟩, True.intro⟩, step198974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125105 : Forces 13 101 11 [1,3,0,0,5,7,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step68525 : Forces 13 101 10 [1,3,0,0,5,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step125100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125101⟩, step125102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125103⟩, step125104⟩, step125105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125106 : Forces 13 101 11 [1,3,0,0,5,7,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125107 : Forces 13 101 11 [1,3,10,0,5,7,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step198975 : Forces 13 101 12 [1,3,0,10,5,7,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step198976 : Forces 13 101 12 [1,3,11,10,5,7,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step368559 : Forces 13 101 14 [1,3,0,10,5,7,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step368560 : Forces 13 101 14 [1,3,13,10,5,7,11,9,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step368561 : Forces 13 101 14 [1,3,0,10,5,7,11,9,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step413951 : Forces 13 101 15 [1,3,0,10,5,7,11,9,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413952 : Forces 13 101 15 [1,3,14,10,5,7,11,9,0,13,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step413953 : Forces 13 101 15 [1,3,0,10,5,7,11,9,14,13,6,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step368562 : Forces 13 101 14 [1,3,0,10,5,7,11,9,0,13,6,2] [] Required := by
  refine splitGap ?_ step413951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288740 : Forces 13 101 13 [1,3,0,10,5,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step368559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368561⟩, step368562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198977 : Forces 13 101 12 [1,3,0,10,5,7,11,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288740
  decide +kernel

theorem step368563 : Forces 13 101 14 [1,3,0,10,5,7,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368564 : Forces 13 101 14 [1,3,13,10,5,7,0,9,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step368565 : Forces 13 101 14 [1,3,0,10,5,7,13,9,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step413954 : Forces 13 101 15 [1,3,0,10,5,7,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413955 : Forces 13 101 15 [1,3,14,10,5,7,0,9,11,13,6,2] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step413956 : Forces 13 101 15 [1,3,0,10,5,7,14,9,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step368566 : Forces 13 101 14 [1,3,0,10,5,7,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step413954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288741 : Forces 13 101 13 [1,3,0,10,5,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step368563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368565⟩, True.intro⟩, True.intro⟩, step368566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198978 : Forces 13 101 12 [1,3,0,10,5,7,0,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288741
  decide +kernel

theorem step368567 : Forces 13 101 14 [1,3,0,10,5,7,0,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368568 : Forces 13 101 14 [1,3,13,10,5,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368569 : Forces 13 101 14 [1,3,0,10,5,7,13,9,0,11,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step368570 : Forces 13 101 14 [1,3,0,10,5,7,0,9,13,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step288742 : Forces 13 101 13 [1,3,0,10,5,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step368567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368569⟩, True.intro⟩, step368570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198979 : Forces 13 101 12 [1,3,0,10,5,7,0,9,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step288742
  decide +kernel

theorem step125108 : Forces 13 101 11 [1,3,0,10,5,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step198975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198977⟩, True.intro⟩, step198978⟩, step198979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198980 : Forces 13 101 12 [1,3,0,0,5,7,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198981 : Forces 13 101 12 [1,3,11,0,5,7,10,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step368571 : Forces 13 101 14 [1,3,0,11,5,7,10,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step368572 : Forces 13 101 14 [1,3,13,11,5,7,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step368573 : Forces 13 101 14 [1,3,0,11,5,7,10,9,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step368574 : Forces 13 101 14 [1,3,0,11,5,7,10,9,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288743 : Forces 13 101 13 [1,3,0,11,5,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step368571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368573⟩, step368574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198982 : Forces 13 101 12 [1,3,0,11,5,7,10,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288743
  decide +kernel

theorem step368575 : Forces 13 101 14 [1,3,0,0,5,7,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368576 : Forces 13 101 14 [1,3,13,0,5,7,10,9,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step413957 : Forces 13 101 15 [1,3,0,13,5,7,10,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413958 : Forces 13 101 15 [1,3,14,13,5,7,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step413959 : Forces 13 101 15 [1,3,0,13,5,7,10,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step368577 : Forces 13 101 14 [1,3,0,13,5,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step413957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368578 : Forces 13 101 14 [1,3,0,0,5,7,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288744 : Forces 13 101 13 [1,3,0,0,5,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step368575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368576⟩, step368577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198983 : Forces 13 101 12 [1,3,0,0,5,7,10,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288744
  decide +kernel

theorem step198984 : Forces 13 101 12 [1,3,0,0,5,7,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step125109 : Forces 13 101 11 [1,3,0,0,5,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step198980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198981⟩, step198982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198983⟩, step198984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198985 : Forces 13 101 12 [1,3,0,0,5,7,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step368579 : Forces 13 101 14 [1,3,11,0,5,7,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step368580 : Forces 13 101 14 [1,3,11,13,5,7,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step445896 : Forces 13 101 17 [1,3,11,0,5,7,13,9,10,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445897 : Forces 13 101 17 [1,3,11,16,5,7,13,9,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step445898 : Forces 13 101 17 [1,3,11,0,5,7,13,9,10,16,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step436333 : Forces 13 101 16 [1,3,11,0,5,7,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step445896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413960 : Forces 13 101 15 [1,3,11,0,5,7,13,9,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step436333
  decide +kernel

theorem step368581 : Forces 13 101 14 [1,3,11,0,5,7,13,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step413960
  decide +kernel

theorem step368582 : Forces 13 101 14 [1,3,11,0,5,7,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288745 : Forces 13 101 13 [1,3,11,0,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step368579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368580⟩, True.intro⟩, True.intro⟩, step368581⟩, True.intro⟩, True.intro⟩, step368582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198986 : Forces 13 101 12 [1,3,11,0,5,7,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288745
  decide +kernel

theorem step368583 : Forces 13 101 14 [1,3,0,11,5,7,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368584 : Forces 13 101 14 [1,3,13,11,5,7,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step413961 : Forces 13 101 15 [1,3,0,11,5,7,13,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413962 : Forces 13 101 15 [1,3,14,11,5,7,13,9,10,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step413963 : Forces 13 101 15 [1,3,0,11,5,7,13,9,10,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step368585 : Forces 13 101 14 [1,3,0,11,5,7,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step413961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368586 : Forces 13 101 14 [1,3,0,11,5,7,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288746 : Forces 13 101 13 [1,3,0,11,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step368583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368585⟩, True.intro⟩, True.intro⟩, step368586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198987 : Forces 13 101 12 [1,3,0,11,5,7,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288746
  decide +kernel

theorem step368587 : Forces 13 101 14 [1,3,0,0,5,7,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step413964 : Forces 13 101 15 [1,3,13,0,5,7,11,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step413965 : Forces 13 101 15 [1,3,13,14,5,7,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step413966 : Forces 13 101 15 [1,3,13,0,5,7,11,9,10,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step368588 : Forces 13 101 14 [1,3,13,0,5,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step413964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368589 : Forces 13 101 14 [1,3,0,13,5,7,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step368590 : Forces 13 101 14 [1,3,0,0,5,7,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288747 : Forces 13 101 13 [1,3,0,0,5,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step368587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368588⟩, step368589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198988 : Forces 13 101 12 [1,3,0,0,5,7,11,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288747
  decide +kernel

theorem step198989 : Forces 13 101 12 [1,3,0,0,5,7,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125110 : Forces 13 101 11 [1,3,0,0,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step198985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198986⟩, step198987⟩, True.intro⟩, True.intro⟩, step198988⟩, True.intro⟩, True.intro⟩, step198989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198990 : Forces 13 101 12 [1,3,0,0,5,7,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step198991 : Forces 13 101 12 [1,3,11,0,5,7,0,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step198992 : Forces 13 101 12 [1,3,0,11,5,7,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step198993 : Forces 13 101 12 [1,3,0,0,5,7,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step368591 : Forces 13 101 14 [1,3,0,0,5,7,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368592 : Forces 13 101 14 [1,3,13,0,5,7,0,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368593 : Forces 13 101 14 [1,3,0,13,5,7,0,9,11,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step368594 : Forces 13 101 14 [1,3,0,0,5,7,13,9,11,10,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step288748 : Forces 13 101 13 [1,3,0,0,5,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step368591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368592⟩, step368593⟩, True.intro⟩, True.intro⟩, step368594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198994 : Forces 13 101 12 [1,3,0,0,5,7,0,9,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step288748
  decide +kernel

theorem step125111 : Forces 13 101 11 [1,3,0,0,5,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step198990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198991⟩, step198992⟩, True.intro⟩, True.intro⟩, step198993⟩, True.intro⟩, step198994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68526 : Forces 13 101 10 [1,3,0,0,5,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step125106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125107⟩, step125108⟩, True.intro⟩, True.intro⟩, step125109⟩, True.intro⟩, step125110⟩, step125111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125112 : Forces 13 101 11 [1,3,0,0,5,7,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step125113 : Forces 13 101 11 [1,3,10,0,5,7,0,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step198995 : Forces 13 101 12 [1,3,0,10,5,7,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198996 : Forces 13 101 12 [1,3,11,10,5,7,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step368595 : Forces 13 101 14 [1,3,0,10,5,7,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368596 : Forces 13 101 14 [1,3,13,10,5,7,11,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step368597 : Forces 13 101 14 [1,3,0,10,5,7,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step368598 : Forces 13 101 14 [1,3,0,10,5,7,11,0,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step288749 : Forces 13 101 13 [1,3,0,10,5,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step368595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368597⟩, True.intro⟩, step368598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198997 : Forces 13 101 12 [1,3,0,10,5,7,11,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288749
  decide +kernel

theorem step368599 : Forces 13 101 14 [1,3,0,10,5,7,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368600 : Forces 13 101 14 [1,3,13,10,5,7,0,11,9,0,6,2] [] Required := by
  refine priced 10000 [(294,p 0xc98a48c520a92730939439c8),(294,p 0xc98a48b520990730839439c8),(294,p 0x64c5245a904c839841ca),(589,p 0x32529244739839ca)] ?_
  decide +kernel

theorem step368601 : Forces 13 101 14 [1,3,0,10,5,7,13,11,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step368602 : Forces 13 101 14 [1,3,0,10,5,7,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step288750 : Forces 13 101 13 [1,3,0,10,5,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step368599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368601⟩, True.intro⟩, True.intro⟩, step368602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198998 : Forces 13 101 12 [1,3,0,10,5,7,0,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288750
  decide +kernel

theorem step368603 : Forces 13 101 14 [1,3,0,10,5,7,0,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step368604 : Forces 13 101 14 [1,3,13,10,5,7,0,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368605 : Forces 13 101 14 [1,3,0,10,5,7,13,0,9,11,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step368606 : Forces 13 101 14 [1,3,0,10,5,7,0,13,9,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step288751 : Forces 13 101 13 [1,3,0,10,5,7,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step368603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368605⟩, step368606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198999 : Forces 13 101 12 [1,3,0,10,5,7,0,0,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step288751
  decide +kernel

theorem step125114 : Forces 13 101 11 [1,3,0,10,5,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step198995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198997⟩, step198998⟩, True.intro⟩, step198999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199000 : Forces 13 101 12 [1,3,0,0,5,7,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step199001 : Forces 13 101 12 [1,3,11,0,5,7,10,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step368607 : Forces 13 101 14 [1,3,0,11,5,7,10,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368608 : Forces 13 101 14 [1,3,13,11,5,7,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step368609 : Forces 13 101 14 [1,3,0,11,5,7,10,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step368610 : Forces 13 101 14 [1,3,0,11,5,7,10,0,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step288752 : Forces 13 101 13 [1,3,0,11,5,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step368607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368609⟩, True.intro⟩, step368610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199002 : Forces 13 101 12 [1,3,0,11,5,7,10,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288752
  decide +kernel

theorem step368611 : Forces 13 101 14 [1,3,0,0,5,7,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368612 : Forces 13 101 14 [1,3,13,0,5,7,10,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step413967 : Forces 13 101 15 [1,3,0,13,5,7,10,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413968 : Forces 13 101 15 [1,3,14,13,5,7,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step413969 : Forces 13 101 15 [1,3,0,13,5,7,10,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step368613 : Forces 13 101 14 [1,3,0,13,5,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step413967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368614 : Forces 13 101 14 [1,3,0,0,5,7,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step288753 : Forces 13 101 13 [1,3,0,0,5,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step368611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368612⟩, step368613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199003 : Forces 13 101 12 [1,3,0,0,5,7,10,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288753
  decide +kernel

theorem step199004 : Forces 13 101 12 [1,3,0,0,5,7,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step125115 : Forces 13 101 11 [1,3,0,0,5,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step199000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199001⟩, step199002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199003⟩, True.intro⟩, step199004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199005 : Forces 13 101 12 [1,3,0,0,5,7,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step368615 : Forces 13 101 14 [1,3,11,0,5,7,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step368616 : Forces 13 101 14 [1,3,11,13,5,7,0,10,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step445899 : Forces 13 101 17 [1,3,11,0,5,7,13,10,9,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445900 : Forces 13 101 17 [1,3,11,16,5,7,13,10,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step445901 : Forces 13 101 17 [1,3,11,0,5,7,13,10,9,16,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step436334 : Forces 13 101 16 [1,3,11,0,5,7,13,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step445899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413970 : Forces 13 101 15 [1,3,11,0,5,7,13,10,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step436334
  decide +kernel

theorem step368617 : Forces 13 101 14 [1,3,11,0,5,7,13,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step413970
  decide +kernel

theorem step368618 : Forces 13 101 14 [1,3,11,0,5,7,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288754 : Forces 13 101 13 [1,3,11,0,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step368615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368616⟩, True.intro⟩, True.intro⟩, step368617⟩, True.intro⟩, True.intro⟩, step368618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199006 : Forces 13 101 12 [1,3,11,0,5,7,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288754
  decide +kernel

theorem step368619 : Forces 13 101 14 [1,3,0,11,5,7,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368620 : Forces 13 101 14 [1,3,13,11,5,7,0,10,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step368621 : Forces 13 101 14 [1,3,0,11,5,7,13,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step368622 : Forces 13 101 14 [1,3,0,11,5,7,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288755 : Forces 13 101 13 [1,3,0,11,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step368619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368621⟩, True.intro⟩, True.intro⟩, step368622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199007 : Forces 13 101 12 [1,3,0,11,5,7,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288755
  decide +kernel

theorem step368623 : Forces 13 101 14 [1,3,0,0,5,7,11,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step413971 : Forces 13 101 15 [1,3,13,0,5,7,11,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step413972 : Forces 13 101 15 [1,3,13,14,5,7,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step413973 : Forces 13 101 15 [1,3,13,0,5,7,11,10,9,14,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step368624 : Forces 13 101 14 [1,3,13,0,5,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step413971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368625 : Forces 13 101 14 [1,3,0,13,5,7,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step368626 : Forces 13 101 14 [1,3,0,0,5,7,11,10,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step288756 : Forces 13 101 13 [1,3,0,0,5,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step368623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368624⟩, step368625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199008 : Forces 13 101 12 [1,3,0,0,5,7,11,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step288756
  decide +kernel

theorem step199009 : Forces 13 101 12 [1,3,0,0,5,7,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125116 : Forces 13 101 11 [1,3,0,0,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step199005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199006⟩, step199007⟩, True.intro⟩, True.intro⟩, step199008⟩, True.intro⟩, True.intro⟩, step199009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199010 : Forces 13 101 12 [1,3,0,0,5,7,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step199011 : Forces 13 101 12 [1,3,11,0,5,7,0,0,9,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x134473982908),(1,p 0x44739c2908)] ?_
  decide +kernel

theorem step199012 : Forces 13 101 12 [1,3,0,11,5,7,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step199013 : Forces 13 101 12 [1,3,0,0,5,7,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step368627 : Forces 13 101 14 [1,3,0,0,5,7,0,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368628 : Forces 13 101 14 [1,3,13,0,5,7,0,11,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368629 : Forces 13 101 14 [1,3,0,13,5,7,0,11,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step368630 : Forces 13 101 14 [1,3,0,0,5,7,13,11,9,10,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step288757 : Forces 13 101 13 [1,3,0,0,5,7,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step368627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368628⟩, step368629⟩, True.intro⟩, True.intro⟩, step368630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199014 : Forces 13 101 12 [1,3,0,0,5,7,0,11,9,10,6,2] [] Required := by
  refine advance 4 6 ?_ step288757
  decide +kernel

theorem step125117 : Forces 13 101 11 [1,3,0,0,5,7,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step199010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199011⟩, step199012⟩, True.intro⟩, True.intro⟩, step199013⟩, step199014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68527 : Forces 13 101 10 [1,3,0,0,5,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step125112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125113⟩, step125114⟩, True.intro⟩, True.intro⟩, step125115⟩, step125116⟩, True.intro⟩, step125117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125118 : Forces 13 101 11 [1,3,0,0,5,7,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step125119 : Forces 13 101 11 [1,3,10,0,5,7,0,0,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73982908)] ?_
  decide +kernel

theorem step125120 : Forces 13 101 11 [1,3,0,10,5,7,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step125121 : Forces 13 101 11 [1,3,0,0,5,7,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step199015 : Forces 13 101 12 [1,3,0,0,5,7,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step199016 : Forces 13 101 12 [1,3,11,0,5,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step368631 : Forces 13 101 14 [1,3,0,11,5,7,0,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368632 : Forces 13 101 14 [1,3,13,11,5,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368633 : Forces 13 101 14 [1,3,0,11,5,7,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step368634 : Forces 13 101 14 [1,3,0,11,5,7,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step288758 : Forces 13 101 13 [1,3,0,11,5,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step368631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368633⟩, True.intro⟩, step368634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199017 : Forces 13 101 12 [1,3,0,11,5,7,0,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step288758
  decide +kernel

theorem step368635 : Forces 13 101 14 [1,3,0,0,5,7,11,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step368636 : Forces 13 101 14 [1,3,13,0,5,7,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368637 : Forces 13 101 14 [1,3,0,13,5,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step368638 : Forces 13 101 14 [1,3,0,0,5,7,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step288759 : Forces 13 101 13 [1,3,0,0,5,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step368635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368636⟩, step368637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199018 : Forces 13 101 12 [1,3,0,0,5,7,11,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step288759
  decide +kernel

theorem step368639 : Forces 13 101 14 [1,3,0,0,5,7,0,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368640 : Forces 13 101 14 [1,3,13,0,5,7,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413974 : Forces 13 101 15 [1,3,0,13,5,7,0,10,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413975 : Forces 13 101 15 [1,3,14,13,5,7,0,10,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413976 : Forces 13 101 15 [1,3,0,13,5,7,14,10,11,9,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step368641 : Forces 13 101 14 [1,3,0,13,5,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step413974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368642 : Forces 13 101 14 [1,3,0,0,5,7,13,10,11,9,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step288760 : Forces 13 101 13 [1,3,0,0,5,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step368639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368640⟩, step368641⟩, True.intro⟩, True.intro⟩, step368642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199019 : Forces 13 101 12 [1,3,0,0,5,7,0,10,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step288760
  decide +kernel

theorem step125122 : Forces 13 101 11 [1,3,0,0,5,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step199015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199016⟩, step199017⟩, True.intro⟩, True.intro⟩, step199018⟩, True.intro⟩, step199019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199020 : Forces 13 101 12 [1,3,0,0,5,7,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step199021 : Forces 13 101 12 [1,3,11,0,5,7,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step368643 : Forces 13 101 14 [1,3,0,11,5,7,0,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step368644 : Forces 13 101 14 [1,3,13,11,5,7,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368645 : Forces 13 101 14 [1,3,0,11,5,7,13,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step368646 : Forces 13 101 14 [1,3,0,11,5,7,0,13,10,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step288761 : Forces 13 101 13 [1,3,0,11,5,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step368643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368645⟩, step368646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199022 : Forces 13 101 12 [1,3,0,11,5,7,0,0,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step288761
  decide +kernel

theorem step199023 : Forces 13 101 12 [1,3,0,0,5,7,11,0,10,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step368647 : Forces 13 101 14 [1,3,0,0,5,7,0,11,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368648 : Forces 13 101 14 [1,3,13,0,5,7,0,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368649 : Forces 13 101 14 [1,3,0,13,5,7,0,11,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step368650 : Forces 13 101 14 [1,3,0,0,5,7,13,11,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step288762 : Forces 13 101 13 [1,3,0,0,5,7,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step368647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368648⟩, step368649⟩, True.intro⟩, True.intro⟩, step368650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199024 : Forces 13 101 12 [1,3,0,0,5,7,0,11,10,9,6,2] [] Required := by
  refine advance 4 6 ?_ step288762
  decide +kernel

theorem step125123 : Forces 13 101 11 [1,3,0,0,5,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step199020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199021⟩, step199022⟩, True.intro⟩, True.intro⟩, step199023⟩, step199024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68528 : Forces 13 101 10 [1,3,0,0,5,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step125118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125119⟩, step125120⟩, True.intro⟩, True.intro⟩, step125121⟩, step125122⟩, step125123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32178 : Forces 13 101 9 [1,3,0,0,5,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step68522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68523⟩, step68524⟩, True.intro⟩, True.intro⟩, step68525⟩, step68526⟩, step68527⟩, step68528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14438 : Forces 13 101 8 [1,3,0,0,5,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32178
  decide +kernel

theorem step68529 : Forces 13 101 10 [1,3,0,0,5,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
