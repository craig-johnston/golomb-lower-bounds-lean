import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step116044 : Forces 13 101 11 [1,3,0,9,6,0,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step116045 : Forces 13 101 11 [1,3,10,9,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step184613 : Forces 13 101 12 [1,3,0,9,6,10,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184614 : Forces 13 101 12 [1,3,11,9,6,10,8,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step272476 : Forces 13 101 13 [1,3,0,9,6,10,8,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272477 : Forces 13 101 13 [1,3,12,9,6,10,8,11,0,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step359865 : Forces 13 101 14 [1,3,0,9,6,10,8,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359866 : Forces 13 101 14 [1,3,13,9,6,10,8,11,12,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step359867 : Forces 13 101 14 [1,3,0,9,6,10,8,11,12,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272478 : Forces 13 101 13 [1,3,0,9,6,10,8,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step359865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272479 : Forces 13 101 13 [1,3,0,9,6,10,8,11,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184615 : Forces 13 101 12 [1,3,0,9,6,10,8,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272478⟩, step272479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272480 : Forces 13 101 13 [1,3,0,9,6,10,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272481 : Forces 13 101 13 [1,3,12,9,6,10,8,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step359868 : Forces 13 101 14 [1,3,0,9,6,10,8,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359869 : Forces 13 101 14 [1,3,13,9,6,10,8,12,11,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step359870 : Forces 13 101 14 [1,3,0,9,6,10,8,12,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272482 : Forces 13 101 13 [1,3,0,9,6,10,8,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step359868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272483 : Forces 13 101 13 [1,3,0,9,6,10,8,0,11,12,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184616 : Forces 13 101 12 [1,3,0,9,6,10,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272482⟩, True.intro⟩, step272483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184617 : Forces 13 101 12 [1,3,0,9,6,10,8,0,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116046 : Forces 13 101 11 [1,3,0,9,6,10,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184615⟩, step184616⟩, step184617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184618 : Forces 13 101 12 [1,3,0,9,6,0,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184619 : Forces 13 101 12 [1,3,11,9,6,0,8,10,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272484 : Forces 13 101 13 [1,3,0,9,6,11,8,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272485 : Forces 13 101 13 [1,3,12,9,6,11,8,10,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step359871 : Forces 13 101 14 [1,3,0,9,6,11,8,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359872 : Forces 13 101 14 [1,3,13,9,6,11,8,10,12,0,2,5] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step359873 : Forces 13 101 14 [1,3,0,9,6,11,8,10,12,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272486 : Forces 13 101 13 [1,3,0,9,6,11,8,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step359871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272487 : Forces 13 101 13 [1,3,0,9,6,11,8,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184620 : Forces 13 101 12 [1,3,0,9,6,11,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step272484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272486⟩, step272487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272488 : Forces 13 101 13 [1,3,0,9,6,0,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272489 : Forces 13 101 13 [1,3,12,9,6,0,8,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step272490 : Forces 13 101 13 [1,3,0,9,6,12,8,10,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step359874 : Forces 13 101 14 [1,3,0,9,6,0,8,10,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step359875 : Forces 13 101 14 [1,3,13,9,6,0,8,10,11,12,2,5] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step359876 : Forces 13 101 14 [1,3,0,9,6,13,8,10,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step272491 : Forces 13 101 13 [1,3,0,9,6,0,8,10,11,12,2,5] [] Required := by
  refine splitGap ?_ step359874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359875⟩, True.intro⟩, True.intro⟩, step359876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184621 : Forces 13 101 12 [1,3,0,9,6,0,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272489⟩, True.intro⟩, True.intro⟩, step272490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184622 : Forces 13 101 12 [1,3,0,9,6,0,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116047 : Forces 13 101 11 [1,3,0,9,6,0,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184619⟩, True.intro⟩, True.intro⟩, step184620⟩, True.intro⟩, True.intro⟩, step184621⟩, step184622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184623 : Forces 13 101 12 [1,3,0,9,6,0,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184624 : Forces 13 101 12 [1,3,11,9,6,0,8,0,10,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272492 : Forces 13 101 13 [1,3,0,9,6,11,8,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272493 : Forces 13 101 13 [1,3,12,9,6,11,8,0,10,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step359877 : Forces 13 101 14 [1,3,0,9,6,11,8,12,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359878 : Forces 13 101 14 [1,3,13,9,6,11,8,12,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step359879 : Forces 13 101 14 [1,3,0,9,6,11,8,12,10,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272494 : Forces 13 101 13 [1,3,0,9,6,11,8,12,10,0,2,5] [] Required := by
  refine splitGap ?_ step359877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272495 : Forces 13 101 13 [1,3,0,9,6,11,8,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184625 : Forces 13 101 12 [1,3,0,9,6,11,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step272492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272494⟩, True.intro⟩, step272495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272496 : Forces 13 101 13 [1,3,0,9,6,0,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272497 : Forces 13 101 13 [1,3,12,9,6,0,8,11,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step359880 : Forces 13 101 14 [1,3,0,9,6,12,8,11,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359881 : Forces 13 101 14 [1,3,13,9,6,12,8,11,10,0,2,5] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step359882 : Forces 13 101 14 [1,3,0,9,6,12,8,11,10,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272498 : Forces 13 101 13 [1,3,0,9,6,12,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step359880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272499 : Forces 13 101 13 [1,3,0,9,6,0,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184626 : Forces 13 101 12 [1,3,0,9,6,0,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272497⟩, True.intro⟩, True.intro⟩, step272498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272500 : Forces 13 101 13 [1,3,0,9,6,0,8,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272501 : Forces 13 101 13 [1,3,12,9,6,0,8,0,10,11,2,5] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step272502 : Forces 13 101 13 [1,3,0,9,6,12,8,0,10,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step409465 : Forces 13 101 15 [1,3,0,9,6,0,8,12,10,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409466 : Forces 13 101 15 [1,3,14,9,6,0,8,12,10,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409467 : Forces 13 101 15 [1,3,0,9,6,14,8,12,10,11,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step359883 : Forces 13 101 14 [1,3,0,9,6,0,8,12,10,11,2,5] [] Required := by
  refine splitGap ?_ step409465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409466⟩, True.intro⟩, True.intro⟩, step409467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272503 : Forces 13 101 13 [1,3,0,9,6,0,8,12,10,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359883
  decide +kernel

theorem step184627 : Forces 13 101 12 [1,3,0,9,6,0,8,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step272500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272501⟩, True.intro⟩, True.intro⟩, step272502⟩, True.intro⟩, step272503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116048 : Forces 13 101 11 [1,3,0,9,6,0,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184624⟩, True.intro⟩, True.intro⟩, step184625⟩, True.intro⟩, step184626⟩, True.intro⟩, step184627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184628 : Forces 13 101 12 [1,3,0,9,6,0,8,0,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184629 : Forces 13 101 12 [1,3,11,9,6,0,8,0,0,10,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step184630 : Forces 13 101 12 [1,3,0,9,6,11,8,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step359884 : Forces 13 101 14 [1,3,0,9,6,0,8,11,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359885 : Forces 13 101 14 [1,3,13,9,6,0,8,11,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359886 : Forces 13 101 14 [1,3,0,9,6,13,8,11,0,10,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step409468 : Forces 13 101 15 [1,3,0,9,6,0,8,11,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409469 : Forces 13 101 15 [1,3,14,9,6,0,8,11,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445328 : Forces 13 101 17 [1,3,0,9,6,14,8,11,13,10,2,5] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445329 : Forces 13 101 17 [1,3,16,9,6,14,8,11,13,10,2,5] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step434567 : Forces 13 101 16 [1,3,0,9,6,14,8,11,13,10,2,5] [] Required := by
  refine splitGap ?_ step445328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409470 : Forces 13 101 15 [1,3,0,9,6,14,8,11,13,10,2,5] [] Required := by
  refine advance 3 5 ?_ step434567
  decide +kernel

theorem step359887 : Forces 13 101 14 [1,3,0,9,6,0,8,11,13,10,2,5] [] Required := by
  refine splitGap ?_ step409468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409469⟩, True.intro⟩, True.intro⟩, step409470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272504 : Forces 13 101 13 [1,3,0,9,6,0,8,11,0,10,2,5] [] Required := by
  refine splitGap ?_ step359884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359885⟩, True.intro⟩, True.intro⟩, step359886⟩, True.intro⟩, True.intro⟩, step359887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184631 : Forces 13 101 12 [1,3,0,9,6,0,8,11,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272504
  decide +kernel

theorem step359888 : Forces 13 101 14 [1,3,0,9,6,0,8,0,11,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step359889 : Forces 13 101 14 [1,3,13,9,6,0,8,0,11,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359890 : Forces 13 101 14 [1,3,0,9,6,13,8,0,11,10,2,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step359891 : Forces 13 101 14 [1,3,0,9,6,0,8,13,11,10,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step272505 : Forces 13 101 13 [1,3,0,9,6,0,8,0,11,10,2,5] [] Required := by
  refine splitGap ?_ step359888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359889⟩, True.intro⟩, True.intro⟩, step359890⟩, True.intro⟩, step359891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184632 : Forces 13 101 12 [1,3,0,9,6,0,8,0,11,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272505
  decide +kernel

theorem step116049 : Forces 13 101 11 [1,3,0,9,6,0,8,0,0,10,2,5] [] Required := by
  refine splitGap ?_ step184628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184629⟩, True.intro⟩, True.intro⟩, step184630⟩, True.intro⟩, step184631⟩, step184632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62784 : Forces 13 101 10 [1,3,0,9,6,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116045⟩, True.intro⟩, True.intro⟩, step116046⟩, True.intro⟩, step116047⟩, step116048⟩, step116049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116050 : Forces 13 101 11 [1,3,0,0,6,9,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step116051 : Forces 13 101 11 [1,3,10,0,6,9,8,0,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step184633 : Forces 13 101 12 [1,3,0,10,6,9,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184634 : Forces 13 101 12 [1,3,11,10,6,9,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272506 : Forces 13 101 13 [1,3,0,10,6,9,8,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272507 : Forces 13 101 13 [1,3,12,10,6,9,8,11,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step272508 : Forces 13 101 13 [1,3,0,10,6,9,8,11,12,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step272509 : Forces 13 101 13 [1,3,0,10,6,9,8,11,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184635 : Forces 13 101 12 [1,3,0,10,6,9,8,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step272506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272508⟩, step272509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272510 : Forces 13 101 13 [1,3,0,10,6,9,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272511 : Forces 13 101 13 [1,3,12,10,6,9,8,0,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272512 : Forces 13 101 13 [1,3,0,10,6,9,8,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step272513 : Forces 13 101 13 [1,3,0,10,6,9,8,0,11,12,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184636 : Forces 13 101 12 [1,3,0,10,6,9,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step272510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272512⟩, True.intro⟩, step272513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272514 : Forces 13 101 13 [1,3,0,10,6,9,8,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step272515 : Forces 13 101 13 [1,3,12,10,6,9,8,0,0,11,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step409471 : Forces 13 101 15 [1,3,0,10,6,9,8,12,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409472 : Forces 13 101 15 [1,3,14,10,6,9,8,12,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409473 : Forces 13 101 15 [1,3,0,10,6,9,8,12,14,11,2,5] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step359892 : Forces 13 101 14 [1,3,0,10,6,9,8,12,0,11,2,5] [] Required := by
  refine splitGap ?_ step409471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272516 : Forces 13 101 13 [1,3,0,10,6,9,8,12,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359892
  decide +kernel

theorem step272517 : Forces 13 101 13 [1,3,0,10,6,9,8,0,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184637 : Forces 13 101 12 [1,3,0,10,6,9,8,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step272514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272516⟩, step272517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116052 : Forces 13 101 11 [1,3,0,10,6,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184635⟩, step184636⟩, step184637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184638 : Forces 13 101 12 [1,3,0,0,6,9,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step184639 : Forces 13 101 12 [1,3,11,0,6,9,8,10,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step184640 : Forces 13 101 12 [1,3,0,11,6,9,8,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272518 : Forces 13 101 13 [1,3,0,0,6,9,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272519 : Forces 13 101 13 [1,3,12,0,6,9,8,10,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272520 : Forces 13 101 13 [1,3,0,12,6,9,8,10,11,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step272521 : Forces 13 101 13 [1,3,0,0,6,9,8,10,11,12,2,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step184641 : Forces 13 101 12 [1,3,0,0,6,9,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step272518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272519⟩, step272520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184642 : Forces 13 101 12 [1,3,0,0,6,9,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116053 : Forces 13 101 11 [1,3,0,0,6,9,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184639⟩, step184640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184641⟩, step184642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184643 : Forces 13 101 12 [1,3,0,0,6,9,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step184644 : Forces 13 101 12 [1,3,11,0,6,9,8,0,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step184645 : Forces 13 101 12 [1,3,0,11,6,9,8,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step272522 : Forces 13 101 13 [1,3,0,0,6,9,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272523 : Forces 13 101 13 [1,3,12,0,6,9,8,11,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step359893 : Forces 13 101 14 [1,3,0,12,6,9,8,11,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359894 : Forces 13 101 14 [1,3,13,12,6,9,8,11,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step359895 : Forces 13 101 14 [1,3,0,12,6,9,8,11,10,13,2,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step272524 : Forces 13 101 13 [1,3,0,12,6,9,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step359893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272525 : Forces 13 101 13 [1,3,0,0,6,9,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184646 : Forces 13 101 12 [1,3,0,0,6,9,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step272522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272523⟩, step272524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184647 : Forces 13 101 12 [1,3,0,0,6,9,8,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step116054 : Forces 13 101 11 [1,3,0,0,6,9,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184644⟩, step184645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184646⟩, True.intro⟩, step184647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116055 : Forces 13 101 11 [1,3,0,0,6,9,8,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62785 : Forces 13 101 10 [1,3,0,0,6,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116051⟩, step116052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116053⟩, step116054⟩, step116055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116056 : Forces 13 101 11 [1,3,0,0,6,0,8,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step184648 : Forces 13 101 12 [1,3,10,0,6,0,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step184649 : Forces 13 101 12 [1,3,10,11,6,0,8,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step184650 : Forces 13 101 12 [1,3,10,0,6,11,8,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step272526 : Forces 13 101 13 [1,3,10,0,6,0,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272527 : Forces 13 101 13 [1,3,10,12,6,0,8,9,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272528 : Forces 13 101 13 [1,3,10,0,6,12,8,9,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272529 : Forces 13 101 13 [1,3,10,0,6,0,8,9,11,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step184651 : Forces 13 101 12 [1,3,10,0,6,0,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272527⟩, True.intro⟩, step272528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184652 : Forces 13 101 12 [1,3,10,0,6,0,8,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116057 : Forces 13 101 11 [1,3,10,0,6,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184649⟩, True.intro⟩, step184650⟩, True.intro⟩, True.intro⟩, step184651⟩, step184652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184653 : Forces 13 101 12 [1,3,0,10,6,0,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184654 : Forces 13 101 12 [1,3,11,10,6,0,8,9,0,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step184655 : Forces 13 101 12 [1,3,0,10,6,11,8,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step272530 : Forces 13 101 13 [1,3,0,10,6,0,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272531 : Forces 13 101 13 [1,3,12,10,6,0,8,9,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272532 : Forces 13 101 13 [1,3,0,10,6,12,8,9,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272533 : Forces 13 101 13 [1,3,0,10,6,0,8,9,11,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step184656 : Forces 13 101 12 [1,3,0,10,6,0,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272531⟩, True.intro⟩, True.intro⟩, step272532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272534 : Forces 13 101 13 [1,3,0,10,6,0,8,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step272535 : Forces 13 101 13 [1,3,12,10,6,0,8,9,0,11,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step272536 : Forces 13 101 13 [1,3,0,10,6,12,8,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step409474 : Forces 13 101 15 [1,3,0,10,6,0,8,9,12,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409475 : Forces 13 101 15 [1,3,14,10,6,0,8,9,12,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409476 : Forces 13 101 15 [1,3,0,10,6,14,8,9,12,11,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step359896 : Forces 13 101 14 [1,3,0,10,6,0,8,9,12,11,2,5] [] Required := by
  refine splitGap ?_ step409474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409475⟩, True.intro⟩, True.intro⟩, step409476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272537 : Forces 13 101 13 [1,3,0,10,6,0,8,9,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359896
  decide +kernel

theorem step184657 : Forces 13 101 12 [1,3,0,10,6,0,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step272534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272535⟩, True.intro⟩, True.intro⟩, step272536⟩, True.intro⟩, True.intro⟩, step272537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116058 : Forces 13 101 11 [1,3,0,10,6,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184654⟩, True.intro⟩, True.intro⟩, step184655⟩, True.intro⟩, True.intro⟩, step184656⟩, step184657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184658 : Forces 13 101 12 [1,3,0,0,6,10,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step272538 : Forces 13 101 13 [1,3,11,0,6,10,8,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step272539 : Forces 13 101 13 [1,3,11,12,6,10,8,9,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step359897 : Forces 13 101 14 [1,3,11,0,6,10,8,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359898 : Forces 13 101 14 [1,3,11,13,6,10,8,9,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step359899 : Forces 13 101 14 [1,3,11,0,6,10,8,9,12,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step272540 : Forces 13 101 13 [1,3,11,0,6,10,8,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step359897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272541 : Forces 13 101 13 [1,3,11,0,6,10,8,9,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184659 : Forces 13 101 12 [1,3,11,0,6,10,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step272538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272540⟩, step272541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184660 : Forces 13 101 12 [1,3,0,11,6,10,8,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step272542 : Forces 13 101 13 [1,3,0,0,6,10,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272543 : Forces 13 101 13 [1,3,12,0,6,10,8,9,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272544 : Forces 13 101 13 [1,3,0,12,6,10,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step359900 : Forces 13 101 14 [1,3,0,0,6,10,8,9,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step359901 : Forces 13 101 14 [1,3,13,0,6,10,8,9,11,12,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step359902 : Forces 13 101 14 [1,3,0,13,6,10,8,9,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step272545 : Forces 13 101 13 [1,3,0,0,6,10,8,9,11,12,2,5] [] Required := by
  refine splitGap ?_ step359900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359901⟩, step359902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184661 : Forces 13 101 12 [1,3,0,0,6,10,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step272542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272543⟩, step272544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184662 : Forces 13 101 12 [1,3,0,0,6,10,8,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116059 : Forces 13 101 11 [1,3,0,0,6,10,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184659⟩, step184660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184661⟩, step184662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184663 : Forces 13 101 12 [1,3,0,0,6,0,8,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step272546 : Forces 13 101 13 [1,3,11,0,6,0,8,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272547 : Forces 13 101 13 [1,3,11,12,6,0,8,9,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step359903 : Forces 13 101 14 [1,3,11,0,6,12,8,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359904 : Forces 13 101 14 [1,3,11,13,6,12,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step359905 : Forces 13 101 14 [1,3,11,0,6,12,8,9,10,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step272548 : Forces 13 101 13 [1,3,11,0,6,12,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step359903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272549 : Forces 13 101 13 [1,3,11,0,6,0,8,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184664 : Forces 13 101 12 [1,3,11,0,6,0,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step272546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272547⟩, True.intro⟩, step272548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184665 : Forces 13 101 12 [1,3,0,11,6,0,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step184666 : Forces 13 101 12 [1,3,0,0,6,11,8,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184667 : Forces 13 101 12 [1,3,0,0,6,0,8,9,10,11,2,5] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116060 : Forces 13 101 11 [1,3,0,0,6,0,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184664⟩, step184665⟩, True.intro⟩, step184666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116061 : Forces 13 101 11 [1,3,0,0,6,0,8,9,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62786 : Forces 13 101 10 [1,3,0,0,6,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116057⟩, step116058⟩, True.intro⟩, step116059⟩, True.intro⟩, True.intro⟩, step116060⟩, step116061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116062 : Forces 13 101 11 [1,3,0,0,6,0,8,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step184668 : Forces 13 101 12 [1,3,10,0,6,0,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step184669 : Forces 13 101 12 [1,3,10,11,6,0,8,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step272550 : Forces 13 101 13 [1,3,10,0,6,11,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step272551 : Forces 13 101 13 [1,3,10,12,6,11,8,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step434568 : Forces 13 101 16 [1,3,10,0,6,11,8,12,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434569 : Forces 13 101 16 [1,3,10,15,6,11,8,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step434570 : Forces 13 101 16 [1,3,10,0,6,11,8,12,9,15,2,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409477 : Forces 13 101 15 [1,3,10,0,6,11,8,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step434568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359906 : Forces 13 101 14 [1,3,10,0,6,11,8,12,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409477
  decide +kernel

theorem step272552 : Forces 13 101 13 [1,3,10,0,6,11,8,12,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step359906
  decide +kernel

theorem step272553 : Forces 13 101 13 [1,3,10,0,6,11,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184670 : Forces 13 101 12 [1,3,10,0,6,11,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272552⟩, True.intro⟩, step272553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272554 : Forces 13 101 13 [1,3,10,0,6,0,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272555 : Forces 13 101 13 [1,3,10,12,6,0,8,11,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272556 : Forces 13 101 13 [1,3,10,0,6,12,8,11,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272557 : Forces 13 101 13 [1,3,10,0,6,0,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184671 : Forces 13 101 12 [1,3,10,0,6,0,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272555⟩, True.intro⟩, step272556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184672 : Forces 13 101 12 [1,3,10,0,6,0,8,0,9,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116063 : Forces 13 101 11 [1,3,10,0,6,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184669⟩, True.intro⟩, step184670⟩, True.intro⟩, step184671⟩, True.intro⟩, step184672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184673 : Forces 13 101 12 [1,3,0,10,6,0,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184674 : Forces 13 101 12 [1,3,11,10,6,0,8,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step272558 : Forces 13 101 13 [1,3,0,10,6,11,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272559 : Forces 13 101 13 [1,3,12,10,6,11,8,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step359907 : Forces 13 101 14 [1,3,0,10,6,11,8,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359908 : Forces 13 101 14 [1,3,13,10,6,11,8,12,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step359909 : Forces 13 101 14 [1,3,0,10,6,11,8,12,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272560 : Forces 13 101 13 [1,3,0,10,6,11,8,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step359907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272561 : Forces 13 101 13 [1,3,0,10,6,11,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184675 : Forces 13 101 12 [1,3,0,10,6,11,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272560⟩, True.intro⟩, step272561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272562 : Forces 13 101 13 [1,3,0,10,6,0,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272563 : Forces 13 101 13 [1,3,12,10,6,0,8,11,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272564 : Forces 13 101 13 [1,3,0,10,6,12,8,11,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272565 : Forces 13 101 13 [1,3,0,10,6,0,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184676 : Forces 13 101 12 [1,3,0,10,6,0,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272563⟩, True.intro⟩, True.intro⟩, step272564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272566 : Forces 13 101 13 [1,3,0,10,6,0,8,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272567 : Forces 13 101 13 [1,3,12,10,6,0,8,0,9,11,2,5] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step272568 : Forces 13 101 13 [1,3,0,10,6,12,8,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272569 : Forces 13 101 13 [1,3,0,10,6,0,8,12,9,11,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step184677 : Forces 13 101 12 [1,3,0,10,6,0,8,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step272566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272567⟩, True.intro⟩, True.intro⟩, step272568⟩, True.intro⟩, step272569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116064 : Forces 13 101 11 [1,3,0,10,6,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184674⟩, True.intro⟩, True.intro⟩, step184675⟩, True.intro⟩, step184676⟩, True.intro⟩, step184677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184678 : Forces 13 101 12 [1,3,0,0,6,10,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step272570 : Forces 13 101 13 [1,3,11,0,6,10,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step272571 : Forces 13 101 13 [1,3,11,12,6,10,8,0,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step359910 : Forces 13 101 14 [1,3,11,0,6,10,8,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359911 : Forces 13 101 14 [1,3,11,13,6,10,8,12,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step359912 : Forces 13 101 14 [1,3,11,0,6,10,8,12,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272572 : Forces 13 101 13 [1,3,11,0,6,10,8,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step359910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272573 : Forces 13 101 13 [1,3,11,0,6,10,8,0,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184679 : Forces 13 101 12 [1,3,11,0,6,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272572⟩, True.intro⟩, step272573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272574 : Forces 13 101 13 [1,3,0,11,6,10,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272575 : Forces 13 101 13 [1,3,12,11,6,10,8,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step359913 : Forces 13 101 14 [1,3,0,11,6,10,8,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359914 : Forces 13 101 14 [1,3,13,11,6,10,8,12,9,0,2,5] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step359915 : Forces 13 101 14 [1,3,0,11,6,10,8,12,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272576 : Forces 13 101 13 [1,3,0,11,6,10,8,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step359913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359916 : Forces 13 101 14 [1,3,0,11,6,10,8,0,9,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step359917 : Forces 13 101 14 [1,3,13,11,6,10,8,0,9,12,2,5] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step359918 : Forces 13 101 14 [1,3,0,11,6,10,8,13,9,12,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step272577 : Forces 13 101 13 [1,3,0,11,6,10,8,0,9,12,2,5] [] Required := by
  refine splitGap ?_ step359916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184680 : Forces 13 101 12 [1,3,0,11,6,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step272574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272576⟩, True.intro⟩, step272577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272578 : Forces 13 101 13 [1,3,0,0,6,10,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272579 : Forces 13 101 13 [1,3,12,0,6,10,8,11,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272580 : Forces 13 101 13 [1,3,0,12,6,10,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272581 : Forces 13 101 13 [1,3,0,0,6,10,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184681 : Forces 13 101 12 [1,3,0,0,6,10,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step272578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272579⟩, step272580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184682 : Forces 13 101 12 [1,3,0,0,6,10,8,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116065 : Forces 13 101 11 [1,3,0,0,6,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184679⟩, step184680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184681⟩, True.intro⟩, step184682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184683 : Forces 13 101 12 [1,3,0,0,6,0,8,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step272582 : Forces 13 101 13 [1,3,11,0,6,0,8,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272583 : Forces 13 101 13 [1,3,11,12,6,0,8,10,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step272584 : Forces 13 101 13 [1,3,11,0,6,12,8,10,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step272585 : Forces 13 101 13 [1,3,11,0,6,0,8,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184684 : Forces 13 101 12 [1,3,11,0,6,0,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step272582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272583⟩, True.intro⟩, step272584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272586 : Forces 13 101 13 [1,3,0,11,6,0,8,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272587 : Forces 13 101 13 [1,3,12,11,6,0,8,10,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step272588 : Forces 13 101 13 [1,3,0,11,6,12,8,10,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step272589 : Forces 13 101 13 [1,3,0,11,6,0,8,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184685 : Forces 13 101 12 [1,3,0,11,6,0,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step272586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272587⟩, True.intro⟩, True.intro⟩, step272588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184686 : Forces 13 101 12 [1,3,0,0,6,11,8,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184687 : Forces 13 101 12 [1,3,0,0,6,0,8,10,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116066 : Forces 13 101 11 [1,3,0,0,6,0,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step184683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184684⟩, step184685⟩, True.intro⟩, step184686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184688 : Forces 13 101 12 [1,3,0,0,6,0,8,0,9,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step184689 : Forces 13 101 12 [1,3,11,0,6,0,8,0,9,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step184690 : Forces 13 101 12 [1,3,0,11,6,0,8,0,9,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step184691 : Forces 13 101 12 [1,3,0,0,6,11,8,0,9,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step184692 : Forces 13 101 12 [1,3,0,0,6,0,8,11,9,10,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116067 : Forces 13 101 11 [1,3,0,0,6,0,8,0,9,10,2,5] [] Required := by
  refine splitGap ?_ step184688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184689⟩, step184690⟩, True.intro⟩, step184691⟩, True.intro⟩, step184692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62787 : Forces 13 101 10 [1,3,0,0,6,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116063⟩, step116064⟩, True.intro⟩, step116065⟩, True.intro⟩, step116066⟩, True.intro⟩, step116067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116068 : Forces 13 101 11 [1,3,0,0,6,0,8,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step116069 : Forces 13 101 11 [1,3,10,0,6,0,8,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step116070 : Forces 13 101 11 [1,3,0,10,6,0,8,0,0,9,2,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step116071 : Forces 13 101 11 [1,3,0,0,6,10,8,0,0,9,2,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step272590 : Forces 13 101 13 [1,3,0,0,6,0,8,10,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step272591 : Forces 13 101 13 [1,3,12,0,6,0,8,10,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step272592 : Forces 13 101 13 [1,3,0,12,6,0,8,10,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step272593 : Forces 13 101 13 [1,3,0,0,6,12,8,10,0,9,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step272594 : Forces 13 101 13 [1,3,0,0,6,0,8,10,12,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step184693 : Forces 13 101 12 [1,3,0,0,6,0,8,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step272590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272591⟩, step272592⟩, True.intro⟩, step272593⟩, True.intro⟩, True.intro⟩, step272594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116072 : Forces 13 101 11 [1,3,0,0,6,0,8,10,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184693
  decide +kernel

theorem step116073 : Forces 13 101 11 [1,3,0,0,6,0,8,0,10,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62788 : Forces 13 101 10 [1,3,0,0,6,0,8,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step116068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116069⟩, step116070⟩, True.intro⟩, step116071⟩, True.intro⟩, step116072⟩, step116073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62789 : Forces 13 101 10 [1,3,0,0,6,0,0,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
