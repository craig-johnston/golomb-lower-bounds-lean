import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96913 : Forces 13 101 10 [3,1,0,0,6,0,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96914 : Forces 13 101 10 [3,1,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step162108 : Forces 13 101 11 [3,1,0,9,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step162109 : Forces 13 101 11 [3,1,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step247476 : Forces 13 101 12 [3,1,0,9,6,10,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247477 : Forces 13 101 12 [3,1,11,9,6,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step343937 : Forces 13 101 13 [3,1,0,9,6,10,8,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343938 : Forces 13 101 13 [3,1,12,9,6,10,8,11,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401439 : Forces 13 101 14 [3,1,0,9,6,10,8,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401440 : Forces 13 101 14 [3,1,13,9,6,10,8,11,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step401441 : Forces 13 101 14 [3,1,0,9,6,10,8,11,12,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step343939 : Forces 13 101 13 [3,1,0,9,6,10,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step401439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343940 : Forces 13 101 13 [3,1,0,9,6,10,8,11,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247478 : Forces 13 101 12 [3,1,0,9,6,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343939⟩, step343940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343941 : Forces 13 101 13 [3,1,0,9,6,10,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343942 : Forces 13 101 13 [3,1,12,9,6,10,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401442 : Forces 13 101 14 [3,1,0,9,6,10,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401443 : Forces 13 101 14 [3,1,13,9,6,10,8,12,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step401444 : Forces 13 101 14 [3,1,0,9,6,10,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343943 : Forces 13 101 13 [3,1,0,9,6,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401445 : Forces 13 101 14 [3,1,0,9,6,10,8,0,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401446 : Forces 13 101 14 [3,1,13,9,6,10,8,0,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401447 : Forces 13 101 14 [3,1,0,9,6,10,8,13,11,12,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step343944 : Forces 13 101 13 [3,1,0,9,6,10,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step401445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247479 : Forces 13 101 12 [3,1,0,9,6,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343943⟩, True.intro⟩, step343944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247480 : Forces 13 101 12 [3,1,0,9,6,10,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162110 : Forces 13 101 11 [3,1,0,9,6,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247478⟩, step247479⟩, step247480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247481 : Forces 13 101 12 [3,1,0,9,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247482 : Forces 13 101 12 [3,1,11,9,6,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step343945 : Forces 13 101 13 [3,1,0,9,6,11,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343946 : Forces 13 101 13 [3,1,12,9,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step401448 : Forces 13 101 14 [3,1,0,9,6,11,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401449 : Forces 13 101 14 [3,1,13,9,6,11,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step401450 : Forces 13 101 14 [3,1,0,9,6,11,8,10,12,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step343947 : Forces 13 101 13 [3,1,0,9,6,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343948 : Forces 13 101 13 [3,1,0,9,6,11,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247483 : Forces 13 101 12 [3,1,0,9,6,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step343945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343947⟩, step343948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343949 : Forces 13 101 13 [3,1,0,9,6,0,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343950 : Forces 13 101 13 [3,1,12,9,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step343951 : Forces 13 101 13 [3,1,0,9,6,12,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step401451 : Forces 13 101 14 [3,1,0,9,6,0,8,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401452 : Forces 13 101 14 [3,1,13,9,6,0,8,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401453 : Forces 13 101 14 [3,1,0,9,6,13,8,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step343952 : Forces 13 101 13 [3,1,0,9,6,0,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step401451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401452⟩, True.intro⟩, True.intro⟩, step401453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247484 : Forces 13 101 12 [3,1,0,9,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343950⟩, True.intro⟩, True.intro⟩, step343951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247485 : Forces 13 101 12 [3,1,0,9,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162111 : Forces 13 101 11 [3,1,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247482⟩, True.intro⟩, True.intro⟩, step247483⟩, True.intro⟩, True.intro⟩, step247484⟩, step247485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247486 : Forces 13 101 12 [3,1,0,9,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247487 : Forces 13 101 12 [3,1,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step343953 : Forces 13 101 13 [3,1,0,9,6,11,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343954 : Forces 13 101 13 [3,1,12,9,6,11,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step401454 : Forces 13 101 14 [3,1,0,9,6,11,8,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401455 : Forces 13 101 14 [3,1,13,9,6,11,8,12,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step401456 : Forces 13 101 14 [3,1,0,9,6,11,8,12,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343955 : Forces 13 101 13 [3,1,0,9,6,11,8,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step401454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343956 : Forces 13 101 13 [3,1,0,9,6,11,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247488 : Forces 13 101 12 [3,1,0,9,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343955⟩, True.intro⟩, step343956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343957 : Forces 13 101 13 [3,1,0,9,6,0,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343958 : Forces 13 101 13 [3,1,12,9,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401457 : Forces 13 101 14 [3,1,0,9,6,12,8,11,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401458 : Forces 13 101 14 [3,1,13,9,6,12,8,11,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step401459 : Forces 13 101 14 [3,1,0,9,6,12,8,11,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343959 : Forces 13 101 13 [3,1,0,9,6,12,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step401457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343960 : Forces 13 101 13 [3,1,0,9,6,0,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247489 : Forces 13 101 12 [3,1,0,9,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343958⟩, True.intro⟩, True.intro⟩, step343959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343961 : Forces 13 101 13 [3,1,0,9,6,0,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343962 : Forces 13 101 13 [3,1,12,9,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343963 : Forces 13 101 13 [3,1,0,9,6,12,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401460 : Forces 13 101 14 [3,1,0,9,6,0,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401461 : Forces 13 101 14 [3,1,13,9,6,0,8,12,10,11,5,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step401462 : Forces 13 101 14 [3,1,0,9,6,13,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step343964 : Forces 13 101 13 [3,1,0,9,6,0,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401461⟩, True.intro⟩, True.intro⟩, step401462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247490 : Forces 13 101 12 [3,1,0,9,6,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343962⟩, True.intro⟩, True.intro⟩, step343963⟩, True.intro⟩, step343964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162112 : Forces 13 101 11 [3,1,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247487⟩, True.intro⟩, True.intro⟩, step247488⟩, True.intro⟩, step247489⟩, True.intro⟩, step247490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162113 : Forces 13 101 11 [3,1,0,9,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step96915 : Forces 13 101 10 [3,1,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162109⟩, True.intro⟩, True.intro⟩, step162110⟩, True.intro⟩, step162111⟩, step162112⟩, step162113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162114 : Forces 13 101 11 [3,1,0,0,6,9,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step162115 : Forces 13 101 11 [3,1,10,0,6,9,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x19653250710830841478a41852082902),(1818,p 0x5d344841c2108),(1818,p 0x174c84202108),(1818,p 0x4c84202108),(1818,p 0x4a52)] ?_
  decide +kernel

theorem step247491 : Forces 13 101 12 [3,1,0,10,6,9,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247492 : Forces 13 101 12 [3,1,11,10,6,9,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step343965 : Forces 13 101 13 [3,1,0,10,6,9,8,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343966 : Forces 13 101 13 [3,1,12,10,6,9,8,11,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step343967 : Forces 13 101 13 [3,1,0,10,6,9,8,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step343968 : Forces 13 101 13 [3,1,0,10,6,9,8,11,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247493 : Forces 13 101 12 [3,1,0,10,6,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343967⟩, step343968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343969 : Forces 13 101 13 [3,1,0,10,6,9,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343970 : Forces 13 101 13 [3,1,12,10,6,9,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step343971 : Forces 13 101 13 [3,1,0,10,6,9,8,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step343972 : Forces 13 101 13 [3,1,0,10,6,9,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247494 : Forces 13 101 12 [3,1,0,10,6,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343971⟩, True.intro⟩, step343972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247495 : Forces 13 101 12 [3,1,0,10,6,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162116 : Forces 13 101 11 [3,1,0,10,6,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247493⟩, step247494⟩, step247495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247496 : Forces 13 101 12 [3,1,0,0,6,9,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247497 : Forces 13 101 12 [3,1,11,0,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step247498 : Forces 13 101 12 [3,1,0,11,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step343973 : Forces 13 101 13 [3,1,0,0,6,9,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431046 : Forces 13 101 15 [3,1,12,0,6,9,8,10,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431047 : Forces 13 101 15 [3,1,12,14,6,9,8,10,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431048 : Forces 13 101 15 [3,1,12,0,6,9,8,10,11,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step401463 : Forces 13 101 14 [3,1,12,0,6,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step431046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343974 : Forces 13 101 13 [3,1,12,0,6,9,8,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401463
  decide +kernel

theorem step343975 : Forces 13 101 13 [3,1,0,12,6,9,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step343976 : Forces 13 101 13 [3,1,0,0,6,9,8,10,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247499 : Forces 13 101 12 [3,1,0,0,6,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343974⟩, step343975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247500 : Forces 13 101 12 [3,1,0,0,6,9,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162117 : Forces 13 101 11 [3,1,0,0,6,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247497⟩, step247498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247499⟩, step247500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247501 : Forces 13 101 12 [3,1,0,0,6,9,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247502 : Forces 13 101 12 [3,1,11,0,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step247503 : Forces 13 101 12 [3,1,0,11,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step343977 : Forces 13 101 13 [3,1,0,0,6,9,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431049 : Forces 13 101 15 [3,1,12,0,6,9,8,11,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431050 : Forces 13 101 15 [3,1,12,14,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431051 : Forces 13 101 15 [3,1,12,0,6,9,8,11,10,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step401464 : Forces 13 101 14 [3,1,12,0,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step431049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343978 : Forces 13 101 13 [3,1,12,0,6,9,8,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401464
  decide +kernel

theorem step401465 : Forces 13 101 14 [3,1,0,12,6,9,8,11,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401466 : Forces 13 101 14 [3,1,13,12,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step401467 : Forces 13 101 14 [3,1,0,12,6,9,8,11,10,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step343979 : Forces 13 101 13 [3,1,0,12,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step401465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343980 : Forces 13 101 13 [3,1,0,0,6,9,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247504 : Forces 13 101 12 [3,1,0,0,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343978⟩, step343979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343981 : Forces 13 101 13 [3,1,0,0,6,9,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step343982 : Forces 13 101 13 [3,1,12,0,6,9,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343983 : Forces 13 101 13 [3,1,0,12,6,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step401468 : Forces 13 101 14 [3,1,0,0,6,9,8,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step401469 : Forces 13 101 14 [3,1,13,0,6,9,8,12,10,11,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step401470 : Forces 13 101 14 [3,1,0,13,6,9,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step343984 : Forces 13 101 13 [3,1,0,0,6,9,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401469⟩, step401470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247505 : Forces 13 101 12 [3,1,0,0,6,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343982⟩, step343983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162118 : Forces 13 101 11 [3,1,0,0,6,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247502⟩, step247503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247504⟩, True.intro⟩, step247505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162119 : Forces 13 101 11 [3,1,0,0,6,9,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96916 : Forces 13 101 10 [3,1,0,0,6,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162115⟩, step162116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162117⟩, step162118⟩, step162119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162120 : Forces 13 101 11 [3,1,0,0,6,0,8,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step343985 : Forces 13 101 13 [3,1,10,0,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step343986 : Forces 13 101 13 [3,1,10,12,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step401471 : Forces 13 101 14 [3,1,10,0,6,12,8,9,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step401472 : Forces 13 101 14 [3,1,10,13,6,12,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step444021 : Forces 13 101 16 [3,1,10,0,6,12,8,9,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444022 : Forces 13 101 16 [3,1,10,15,6,12,8,9,13,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step444023 : Forces 13 101 16 [3,1,10,0,6,12,8,9,13,15,5,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step431052 : Forces 13 101 15 [3,1,10,0,6,12,8,9,13,0,5,2] [] Required := by
  refine splitGap ?_ step444021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401473 : Forces 13 101 14 [3,1,10,0,6,12,8,9,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431052
  decide +kernel

theorem step401474 : Forces 13 101 14 [3,1,10,0,6,12,8,9,0,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343987 : Forces 13 101 13 [3,1,10,0,6,12,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step401471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401473⟩, step401474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401475 : Forces 13 101 14 [3,1,10,0,6,0,8,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401476 : Forces 13 101 14 [3,1,10,13,6,0,8,9,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step401477 : Forces 13 101 14 [3,1,10,0,6,13,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step444024 : Forces 13 101 16 [3,1,10,0,6,0,8,9,12,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444025 : Forces 13 101 16 [3,1,10,15,6,0,8,9,12,13,5,2] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step444026 : Forces 13 101 16 [3,1,10,0,6,15,8,9,12,13,5,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step431053 : Forces 13 101 15 [3,1,10,0,6,0,8,9,12,13,5,2] [] Required := by
  refine splitGap ?_ step444024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444025⟩, True.intro⟩, step444026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401478 : Forces 13 101 14 [3,1,10,0,6,0,8,9,12,13,5,2] [] Required := by
  refine advance 0 3 ?_ step431053
  decide +kernel

theorem step343988 : Forces 13 101 13 [3,1,10,0,6,0,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401476⟩, True.intro⟩, step401477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343989 : Forces 13 101 13 [3,1,10,0,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247506 : Forces 13 101 12 [3,1,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step343986⟩, True.intro⟩, step343987⟩, True.intro⟩, True.intro⟩, step343988⟩, step343989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162121 : Forces 13 101 11 [3,1,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step247506
  decide +kernel

theorem step247507 : Forces 13 101 12 [3,1,0,10,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247508 : Forces 13 101 12 [3,1,11,10,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e4473143188)] ?_
  decide +kernel

theorem step247509 : Forces 13 101 12 [3,1,0,10,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step343990 : Forces 13 101 13 [3,1,0,10,6,0,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343991 : Forces 13 101 13 [3,1,12,10,6,0,8,9,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step343992 : Forces 13 101 13 [3,1,0,10,6,12,8,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step343993 : Forces 13 101 13 [3,1,0,10,6,0,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247510 : Forces 13 101 12 [3,1,0,10,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343991⟩, True.intro⟩, True.intro⟩, step343992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247511 : Forces 13 101 12 [3,1,0,10,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162122 : Forces 13 101 11 [3,1,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247508⟩, True.intro⟩, True.intro⟩, step247509⟩, True.intro⟩, True.intro⟩, step247510⟩, step247511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247512 : Forces 13 101 12 [3,1,0,0,6,10,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247513 : Forces 13 101 12 [3,1,11,0,6,10,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step247514 : Forces 13 101 12 [3,1,0,11,6,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step343994 : Forces 13 101 13 [3,1,0,0,6,10,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step343995 : Forces 13 101 13 [3,1,12,0,6,10,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step343996 : Forces 13 101 13 [3,1,0,12,6,10,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343997 : Forces 13 101 13 [3,1,0,0,6,10,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247515 : Forces 13 101 12 [3,1,0,0,6,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343995⟩, step343996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247516 : Forces 13 101 12 [3,1,0,0,6,10,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162123 : Forces 13 101 11 [3,1,0,0,6,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247513⟩, step247514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247515⟩, step247516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247517 : Forces 13 101 12 [3,1,0,0,6,0,8,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step401479 : Forces 13 101 14 [3,1,11,0,6,0,8,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401480 : Forces 13 101 14 [3,1,11,13,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step401481 : Forces 13 101 14 [3,1,11,0,6,13,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step431054 : Forces 13 101 15 [3,1,11,0,6,0,8,9,10,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431055 : Forces 13 101 15 [3,1,11,14,6,0,8,9,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step431056 : Forces 13 101 15 [3,1,11,0,6,14,8,9,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step401482 : Forces 13 101 14 [3,1,11,0,6,0,8,9,10,13,5,2] [] Required := by
  refine splitGap ?_ step431054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431055⟩, True.intro⟩, step431056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343998 : Forces 13 101 13 [3,1,11,0,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step401479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401480⟩, True.intro⟩, step401481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247518 : Forces 13 101 12 [3,1,11,0,6,0,8,9,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step343998
  decide +kernel

theorem step247519 : Forces 13 101 12 [3,1,0,11,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step247520 : Forces 13 101 12 [3,1,0,0,6,11,8,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step343999 : Forces 13 101 13 [3,1,0,0,6,0,8,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step344000 : Forces 13 101 13 [3,1,12,0,6,0,8,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344001 : Forces 13 101 13 [3,1,0,12,6,0,8,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step344002 : Forces 13 101 13 [3,1,0,0,6,12,8,9,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step247521 : Forces 13 101 12 [3,1,0,0,6,0,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step343999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344000⟩, step344001⟩, True.intro⟩, step344002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162124 : Forces 13 101 11 [3,1,0,0,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247518⟩, step247519⟩, True.intro⟩, step247520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162125 : Forces 13 101 11 [3,1,0,0,6,0,8,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96917 : Forces 13 101 10 [3,1,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162121⟩, step162122⟩, True.intro⟩, step162123⟩, True.intro⟩, True.intro⟩, step162124⟩, step162125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162126 : Forces 13 101 11 [3,1,0,0,6,0,8,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step344003 : Forces 13 101 13 [3,1,10,0,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step344004 : Forces 13 101 13 [3,1,10,12,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step401483 : Forces 13 101 14 [3,1,10,0,6,12,8,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step401484 : Forces 13 101 14 [3,1,10,13,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x19314926420e),(5000,p 0x4210)] ?_
  decide +kernel

theorem step444027 : Forces 13 101 16 [3,1,10,0,6,12,8,13,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444028 : Forces 13 101 16 [3,1,10,15,6,12,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444029 : Forces 13 101 16 [3,1,10,0,6,12,8,13,9,15,5,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step431057 : Forces 13 101 15 [3,1,10,0,6,12,8,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step444027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401485 : Forces 13 101 14 [3,1,10,0,6,12,8,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431057
  decide +kernel

theorem step401486 : Forces 13 101 14 [3,1,10,0,6,12,8,0,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step344005 : Forces 13 101 13 [3,1,10,0,6,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step401483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401485⟩, True.intro⟩, step401486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401487 : Forces 13 101 14 [3,1,10,0,6,0,8,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401488 : Forces 13 101 14 [3,1,10,13,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step401489 : Forces 13 101 14 [3,1,10,0,6,13,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401490 : Forces 13 101 14 [3,1,10,0,6,0,8,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344006 : Forces 13 101 13 [3,1,10,0,6,0,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401488⟩, True.intro⟩, step401489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401491 : Forces 13 101 14 [3,1,10,0,6,0,8,0,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step401492 : Forces 13 101 14 [3,1,10,13,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step401493 : Forces 13 101 14 [3,1,10,0,6,13,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step401494 : Forces 13 101 14 [3,1,10,0,6,0,8,13,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step344007 : Forces 13 101 13 [3,1,10,0,6,0,8,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step401491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401492⟩, True.intro⟩, step401493⟩, True.intro⟩, step401494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247522 : Forces 13 101 12 [3,1,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step344004⟩, True.intro⟩, step344005⟩, True.intro⟩, step344006⟩, True.intro⟩, step344007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162127 : Forces 13 101 11 [3,1,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step247522
  decide +kernel

theorem step247523 : Forces 13 101 12 [3,1,0,10,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247524 : Forces 13 101 12 [3,1,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step344008 : Forces 13 101 13 [3,1,0,10,6,11,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344009 : Forces 13 101 13 [3,1,12,10,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step401495 : Forces 13 101 14 [3,1,0,10,6,11,8,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401496 : Forces 13 101 14 [3,1,13,10,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step401497 : Forces 13 101 14 [3,1,0,10,6,11,8,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344010 : Forces 13 101 13 [3,1,0,10,6,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344011 : Forces 13 101 13 [3,1,0,10,6,11,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247525 : Forces 13 101 12 [3,1,0,10,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344010⟩, True.intro⟩, step344011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344012 : Forces 13 101 13 [3,1,0,10,6,0,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344013 : Forces 13 101 13 [3,1,12,10,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step344014 : Forces 13 101 13 [3,1,0,10,6,12,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step344015 : Forces 13 101 13 [3,1,0,10,6,0,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247526 : Forces 13 101 12 [3,1,0,10,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344013⟩, True.intro⟩, True.intro⟩, step344014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247527 : Forces 13 101 12 [3,1,0,10,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162128 : Forces 13 101 11 [3,1,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247524⟩, True.intro⟩, True.intro⟩, step247525⟩, True.intro⟩, step247526⟩, True.intro⟩, step247527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247528 : Forces 13 101 12 [3,1,0,0,6,10,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step401498 : Forces 13 101 14 [3,1,11,0,6,10,8,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step401499 : Forces 13 101 14 [3,1,11,13,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step431058 : Forces 13 101 15 [3,1,11,0,6,10,8,13,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431059 : Forces 13 101 15 [3,1,11,14,6,10,8,13,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431060 : Forces 13 101 15 [3,1,11,0,6,10,8,13,9,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step401500 : Forces 13 101 14 [3,1,11,0,6,10,8,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step431058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401501 : Forces 13 101 14 [3,1,11,0,6,10,8,0,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step344016 : Forces 13 101 13 [3,1,11,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step401498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401500⟩, True.intro⟩, step401501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247529 : Forces 13 101 12 [3,1,11,0,6,10,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344016
  decide +kernel

theorem step344017 : Forces 13 101 13 [3,1,0,11,6,10,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344018 : Forces 13 101 13 [3,1,12,11,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step401502 : Forces 13 101 14 [3,1,0,11,6,10,8,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401503 : Forces 13 101 14 [3,1,13,11,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step401504 : Forces 13 101 14 [3,1,0,11,6,10,8,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344019 : Forces 13 101 13 [3,1,0,11,6,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344020 : Forces 13 101 13 [3,1,0,11,6,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247530 : Forces 13 101 12 [3,1,0,11,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344019⟩, True.intro⟩, step344020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344021 : Forces 13 101 13 [3,1,0,0,6,10,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344022 : Forces 13 101 13 [3,1,12,0,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344023 : Forces 13 101 13 [3,1,0,12,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344024 : Forces 13 101 13 [3,1,0,0,6,10,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247531 : Forces 13 101 12 [3,1,0,0,6,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344022⟩, step344023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247532 : Forces 13 101 12 [3,1,0,0,6,10,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162129 : Forces 13 101 11 [3,1,0,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247529⟩, step247530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247531⟩, True.intro⟩, step247532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247533 : Forces 13 101 12 [3,1,0,0,6,0,8,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step401505 : Forces 13 101 14 [3,1,11,0,6,0,8,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401506 : Forces 13 101 14 [3,1,11,13,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step401507 : Forces 13 101 14 [3,1,11,0,6,13,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step401508 : Forces 13 101 14 [3,1,11,0,6,0,8,10,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step344025 : Forces 13 101 13 [3,1,11,0,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401506⟩, True.intro⟩, step401507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247534 : Forces 13 101 12 [3,1,11,0,6,0,8,10,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344025
  decide +kernel

theorem step344026 : Forces 13 101 13 [3,1,0,11,6,0,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344027 : Forces 13 101 13 [3,1,12,11,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step344028 : Forces 13 101 13 [3,1,0,11,6,12,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step344029 : Forces 13 101 13 [3,1,0,11,6,0,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247535 : Forces 13 101 12 [3,1,0,11,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step344026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344027⟩, True.intro⟩, True.intro⟩, step344028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247536 : Forces 13 101 12 [3,1,0,0,6,11,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247537 : Forces 13 101 12 [3,1,0,0,6,0,8,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162130 : Forces 13 101 11 [3,1,0,0,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247534⟩, step247535⟩, True.intro⟩, step247536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247538 : Forces 13 101 12 [3,1,0,0,6,0,8,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step247539 : Forces 13 101 12 [3,1,11,0,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247540 : Forces 13 101 12 [3,1,0,11,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step247541 : Forces 13 101 12 [3,1,0,0,6,11,8,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step247542 : Forces 13 101 12 [3,1,0,0,6,0,8,11,9,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162131 : Forces 13 101 11 [3,1,0,0,6,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247539⟩, step247540⟩, True.intro⟩, step247541⟩, True.intro⟩, step247542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96918 : Forces 13 101 10 [3,1,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162127⟩, step162128⟩, True.intro⟩, step162129⟩, True.intro⟩, step162130⟩, True.intro⟩, step162131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162132 : Forces 13 101 11 [3,1,0,0,6,0,8,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step162133 : Forces 13 101 11 [3,1,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step162134 : Forces 13 101 11 [3,1,0,10,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step162135 : Forces 13 101 11 [3,1,0,0,6,10,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step247543 : Forces 13 101 12 [3,1,0,0,6,0,8,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step247544 : Forces 13 101 12 [3,1,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a503c63142908),(1,p 0x99294063182908),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step344030 : Forces 13 101 13 [3,1,0,11,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step344031 : Forces 13 101 13 [3,1,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344032 : Forces 13 101 13 [3,1,0,11,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step401509 : Forces 13 101 14 [3,1,0,11,6,0,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401510 : Forces 13 101 14 [3,1,13,11,6,0,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401511 : Forces 13 101 14 [3,1,0,11,6,13,8,10,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step344033 : Forces 13 101 13 [3,1,0,11,6,0,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step401509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401510⟩, True.intro⟩, True.intro⟩, step401511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247545 : Forces 13 101 12 [3,1,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step344030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344031⟩, True.intro⟩, True.intro⟩, step344032⟩, True.intro⟩, True.intro⟩, step344033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344034 : Forces 13 101 13 [3,1,0,0,6,11,8,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344035 : Forces 13 101 13 [3,1,12,0,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344036 : Forces 13 101 13 [3,1,0,12,6,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step401512 : Forces 13 101 14 [3,1,0,0,6,11,8,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step401513 : Forces 13 101 14 [3,1,13,0,6,11,8,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401514 : Forces 13 101 14 [3,1,0,13,6,11,8,10,12,9,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step344037 : Forces 13 101 13 [3,1,0,0,6,11,8,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step401512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401513⟩, step401514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247546 : Forces 13 101 12 [3,1,0,0,6,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step344034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344035⟩, step344036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344038 : Forces 13 101 13 [3,1,0,0,6,0,8,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step344039 : Forces 13 101 13 [3,1,12,0,6,0,8,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344040 : Forces 13 101 13 [3,1,0,12,6,0,8,10,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step344041 : Forces 13 101 13 [3,1,0,0,6,12,8,10,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247547 : Forces 13 101 12 [3,1,0,0,6,0,8,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step344038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344039⟩, step344040⟩, True.intro⟩, step344041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162136 : Forces 13 101 11 [3,1,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step247543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247544⟩, step247545⟩, True.intro⟩, step247546⟩, True.intro⟩, True.intro⟩, step247547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247548 : Forces 13 101 12 [3,1,0,0,6,0,8,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step247549 : Forces 13 101 12 [3,1,11,0,6,0,8,0,10,9,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step344042 : Forces 13 101 13 [3,1,0,11,6,0,8,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step344043 : Forces 13 101 13 [3,1,12,11,6,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344044 : Forces 13 101 13 [3,1,0,11,6,12,8,0,10,9,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step401515 : Forces 13 101 14 [3,1,0,11,6,0,8,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401516 : Forces 13 101 14 [3,1,13,11,6,0,8,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401517 : Forces 13 101 14 [3,1,0,11,6,13,8,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step344045 : Forces 13 101 13 [3,1,0,11,6,0,8,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step401515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401516⟩, True.intro⟩, True.intro⟩, step401517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247550 : Forces 13 101 12 [3,1,0,11,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step344042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344043⟩, True.intro⟩, True.intro⟩, step344044⟩, True.intro⟩, step344045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247551 : Forces 13 101 12 [3,1,0,0,6,11,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step247552 : Forces 13 101 12 [3,1,0,0,6,0,8,11,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162137 : Forces 13 101 11 [3,1,0,0,6,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step247548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247549⟩, step247550⟩, True.intro⟩, step247551⟩, True.intro⟩, step247552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96919 : Forces 13 101 10 [3,1,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step162132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162133⟩, step162134⟩, True.intro⟩, step162135⟩, True.intro⟩, step162136⟩, step162137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47203 : Forces 13 101 9 [3,1,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96914⟩, step96915⟩, True.intro⟩, step96916⟩, True.intro⟩, step96917⟩, step96918⟩, step96919⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
