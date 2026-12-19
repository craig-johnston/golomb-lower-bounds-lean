import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29043 : Forces 13 101 9 [1,4,0,6,0,0,0,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step29044 : Forces 13 101 9 [1,4,8,6,0,0,0,7,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0xc98b51529282289a2948)] ?_
  decide +kernel

theorem step29045 : Forces 13 101 9 [1,4,0,6,8,0,0,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step61733 : Forces 13 101 10 [1,4,0,6,0,8,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61734 : Forces 13 101 10 [1,4,9,6,0,8,0,7,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step61735 : Forces 13 101 10 [1,4,0,6,9,8,0,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step114503 : Forces 13 101 11 [1,4,0,6,0,8,9,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114504 : Forces 13 101 11 [1,4,10,6,0,8,9,7,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step114505 : Forces 13 101 11 [1,4,0,6,10,8,9,7,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step114506 : Forces 13 101 11 [1,4,0,6,0,8,9,7,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step182695 : Forces 13 101 12 [1,4,0,6,0,8,9,7,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step182696 : Forces 13 101 12 [1,4,11,6,0,8,9,7,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step182697 : Forces 13 101 12 [1,4,0,6,11,8,9,7,0,2,10,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step182698 : Forces 13 101 12 [1,4,0,6,0,8,9,7,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114507 : Forces 13 101 11 [1,4,0,6,0,8,9,7,0,2,10,3] [] Required := by
  refine splitGap ?_ step182695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182696⟩, True.intro⟩, step182697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61736 : Forces 13 101 10 [1,4,0,6,0,8,9,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114504⟩, True.intro⟩, step114505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114506⟩, True.intro⟩, step114507⟩, True.intro⟩
  decide +kernel

theorem step61737 : Forces 13 101 10 [1,4,0,6,0,8,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step114508 : Forces 13 101 11 [1,4,0,6,0,8,0,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114509 : Forces 13 101 11 [1,4,10,6,0,8,0,7,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step358976 : Forces 13 101 14 [1,4,0,6,10,8,0,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358977 : Forces 13 101 14 [1,4,13,6,10,8,0,7,0,2,9,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step434225 : Forces 13 101 16 [1,4,0,6,10,8,13,7,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434226 : Forces 13 101 16 [1,4,15,6,10,8,13,7,0,2,9,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step434227 : Forces 13 101 16 [1,4,0,6,10,8,13,7,15,2,9,3] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step408986 : Forces 13 101 15 [1,4,0,6,10,8,13,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step434225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358978 : Forces 13 101 14 [1,4,0,6,10,8,13,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408986
  decide +kernel

theorem step358979 : Forces 13 101 14 [1,4,0,6,10,8,0,7,13,2,9,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step270445 : Forces 13 101 13 [1,4,0,6,10,8,0,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step358976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358978⟩, True.intro⟩, step358979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182699 : Forces 13 101 12 [1,4,0,6,10,8,0,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270445
  decide +kernel

theorem step114510 : Forces 13 101 11 [1,4,0,6,10,8,0,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182699
  decide +kernel

theorem step358980 : Forces 13 101 14 [1,4,0,6,0,8,10,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358981 : Forces 13 101 14 [1,4,13,6,0,8,10,7,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step434228 : Forces 13 101 16 [1,4,0,6,13,8,10,7,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434229 : Forces 13 101 16 [1,4,15,6,13,8,10,7,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step434230 : Forces 13 101 16 [1,4,0,6,13,8,10,7,15,2,9,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step408987 : Forces 13 101 15 [1,4,0,6,13,8,10,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step434228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358982 : Forces 13 101 14 [1,4,0,6,13,8,10,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408987
  decide +kernel

theorem step358983 : Forces 13 101 14 [1,4,0,6,0,8,10,7,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step270446 : Forces 13 101 13 [1,4,0,6,0,8,10,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step358980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358981⟩, True.intro⟩, step358982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182700 : Forces 13 101 12 [1,4,0,6,0,8,10,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270446
  decide +kernel

theorem step114511 : Forces 13 101 11 [1,4,0,6,0,8,10,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182700
  decide +kernel

theorem step114512 : Forces 13 101 11 [1,4,0,6,0,8,0,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61738 : Forces 13 101 10 [1,4,0,6,0,8,0,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114509⟩, True.intro⟩, step114510⟩, True.intro⟩, step114511⟩, True.intro⟩, step114512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29046 : Forces 13 101 9 [1,4,0,6,0,8,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61734⟩, True.intro⟩, step61735⟩, True.intro⟩, step61736⟩, True.intro⟩, step61737⟩, True.intro⟩, step61738⟩, True.intro⟩
  decide +kernel

theorem step61739 : Forces 13 101 10 [1,4,0,6,0,0,8,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step61740 : Forces 13 101 10 [1,4,9,6,0,0,8,7,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step61741 : Forces 13 101 10 [1,4,0,6,9,0,8,7,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step114513 : Forces 13 101 11 [1,4,0,6,0,9,8,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114514 : Forces 13 101 11 [1,4,10,6,0,9,8,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114515 : Forces 13 101 11 [1,4,0,6,10,9,8,7,0,2,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step114516 : Forces 13 101 11 [1,4,0,6,0,9,8,7,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step114517 : Forces 13 101 11 [1,4,0,6,0,9,8,7,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step61742 : Forces 13 101 10 [1,4,0,6,0,9,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114514⟩, True.intro⟩, step114515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114516⟩, True.intro⟩, step114517⟩, True.intro⟩
  decide +kernel

theorem step61743 : Forces 13 101 10 [1,4,0,6,0,0,8,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114518 : Forces 13 101 11 [1,4,0,6,0,0,8,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114519 : Forces 13 101 11 [1,4,10,6,0,0,8,7,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step358984 : Forces 13 101 14 [1,4,0,6,10,0,8,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358985 : Forces 13 101 14 [1,4,13,6,10,0,8,7,0,2,9,3] [] Required := by
  refine priced 9999 [(588,p 0x64c4a0524e4483143988),(588,p 0x2e52504473143188),(589,p 0x29291e318a)] ?_
  decide +kernel

theorem step449419 : Forces 13 101 18 [1,4,0,6,10,13,8,7,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449420 : Forces 13 101 18 [1,4,17,6,10,13,8,7,0,2,9,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step449421 : Forces 13 101 18 [1,4,0,6,10,13,8,7,17,2,9,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step445223 : Forces 13 101 17 [1,4,0,6,10,13,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step449419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434231 : Forces 13 101 16 [1,4,0,6,10,13,8,7,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step445223
  decide +kernel

theorem step408988 : Forces 13 101 15 [1,4,0,6,10,13,8,7,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434231
  decide +kernel

theorem step358986 : Forces 13 101 14 [1,4,0,6,10,13,8,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408988
  decide +kernel

theorem step358987 : Forces 13 101 14 [1,4,0,6,10,0,8,7,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270447 : Forces 13 101 13 [1,4,0,6,10,0,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step358984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358985⟩, True.intro⟩, True.intro⟩, step358986⟩, True.intro⟩, True.intro⟩, step358987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182701 : Forces 13 101 12 [1,4,0,6,10,0,8,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270447
  decide +kernel

theorem step114520 : Forces 13 101 11 [1,4,0,6,10,0,8,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182701
  decide +kernel

theorem step358988 : Forces 13 101 14 [1,4,0,6,0,10,8,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358989 : Forces 13 101 14 [1,4,13,6,0,10,8,7,0,2,9,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step445224 : Forces 13 101 17 [1,4,0,6,13,10,8,7,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449422 : Forces 13 101 18 [1,4,16,6,13,10,8,7,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449423 : Forces 13 101 18 [1,4,16,6,13,10,8,7,17,2,9,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step445225 : Forces 13 101 17 [1,4,16,6,13,10,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step449422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445226 : Forces 13 101 17 [1,4,0,6,13,10,8,7,16,2,9,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step434232 : Forces 13 101 16 [1,4,0,6,13,10,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step445224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408989 : Forces 13 101 15 [1,4,0,6,13,10,8,7,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434232
  decide +kernel

theorem step358990 : Forces 13 101 14 [1,4,0,6,13,10,8,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408989
  decide +kernel

theorem step358991 : Forces 13 101 14 [1,4,0,6,0,10,8,7,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270448 : Forces 13 101 13 [1,4,0,6,0,10,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step358988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358989⟩, True.intro⟩, step358990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182702 : Forces 13 101 12 [1,4,0,6,0,10,8,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270448
  decide +kernel

theorem step114521 : Forces 13 101 11 [1,4,0,6,0,10,8,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182702
  decide +kernel

theorem step114522 : Forces 13 101 11 [1,4,0,6,0,0,8,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61744 : Forces 13 101 10 [1,4,0,6,0,0,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114519⟩, True.intro⟩, step114520⟩, step114521⟩, True.intro⟩, True.intro⟩, step114522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29047 : Forces 13 101 9 [1,4,0,6,0,0,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61740⟩, True.intro⟩, step61741⟩, step61742⟩, True.intro⟩, True.intro⟩, step61743⟩, True.intro⟩, step61744⟩, True.intro⟩
  decide +kernel

theorem step29048 : Forces 13 101 9 [1,4,0,6,0,0,0,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step61745 : Forces 13 101 10 [1,4,0,6,0,0,0,7,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step61746 : Forces 13 101 10 [1,4,9,6,0,0,0,7,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step61747 : Forces 13 101 10 [1,4,0,6,9,0,0,7,0,2,8,3] [] Required := by
  refine priced 10001 [(741,p 0xc98941544831439882c518828c2),(370,p 0xc96941144731431882c518828c2),(1482,p 0x1e318c),(370,p 0x318c)] ?_
  decide +kernel

theorem step61748 : Forces 13 101 10 [1,4,0,6,0,9,0,7,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step270449 : Forces 13 101 13 [1,4,0,6,0,0,9,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step270450 : Forces 13 101 13 [1,4,12,6,0,0,9,7,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step408990 : Forces 13 101 15 [1,4,0,6,12,0,9,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408991 : Forces 13 101 15 [1,4,14,6,12,0,9,7,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step434233 : Forces 13 101 16 [1,4,0,6,12,14,9,7,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434234 : Forces 13 101 16 [1,4,15,6,12,14,9,7,0,2,8,3] [] Required := by
  refine collision 0 4 4 6 26 ?_
  decide +kernel

theorem step434235 : Forces 13 101 16 [1,4,0,6,12,14,9,7,15,2,8,3] [] Required := by
  refine collision 4 7 7 12 35 ?_
  decide +kernel

theorem step408992 : Forces 13 101 15 [1,4,0,6,12,14,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step434233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408993 : Forces 13 101 15 [1,4,0,6,12,0,9,7,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step358992 : Forces 13 101 14 [1,4,0,6,12,0,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step408990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408991⟩, True.intro⟩, True.intro⟩, step408992⟩, True.intro⟩, True.intro⟩, step408993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270451 : Forces 13 101 13 [1,4,0,6,12,0,9,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358992
  decide +kernel

theorem step408994 : Forces 13 101 15 [1,4,0,6,0,12,9,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408995 : Forces 13 101 15 [1,4,14,6,0,12,9,7,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0x1529281a2948)] ?_
  decide +kernel

theorem step434236 : Forces 13 101 16 [1,4,0,6,14,12,9,7,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434237 : Forces 13 101 16 [1,4,15,6,14,12,9,7,0,2,8,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step434238 : Forces 13 101 16 [1,4,0,6,14,12,9,7,15,2,8,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step408996 : Forces 13 101 15 [1,4,0,6,14,12,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step434236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408997 : Forces 13 101 15 [1,4,0,6,0,12,9,7,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step358993 : Forces 13 101 14 [1,4,0,6,0,12,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step408994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408995⟩, True.intro⟩, step408996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270452 : Forces 13 101 13 [1,4,0,6,0,12,9,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358993
  decide +kernel

theorem step270453 : Forces 13 101 13 [1,4,0,6,0,0,9,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step182703 : Forces 13 101 12 [1,4,0,6,0,0,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270450⟩, True.intro⟩, step270451⟩, step270452⟩, True.intro⟩, True.intro⟩, step270453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114523 : Forces 13 101 11 [1,4,0,6,0,0,9,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182703
  decide +kernel

theorem step61749 : Forces 13 101 10 [1,4,0,6,0,0,9,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114523
  decide +kernel

theorem step61750 : Forces 13 101 10 [1,4,0,6,0,0,0,7,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29049 : Forces 13 101 9 [1,4,0,6,0,0,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step61745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61746⟩, True.intro⟩, step61747⟩, step61748⟩, step61749⟩, True.intro⟩, step61750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13342 : Forces 13 101 8 [1,4,0,6,0,0,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29044⟩, True.intro⟩, step29045⟩, step29046⟩, step29047⟩, True.intro⟩, step29048⟩, True.intro⟩, step29049⟩, True.intro⟩
  decide +kernel

theorem step13343 : Forces 13 101 8 [1,4,0,6,0,0,0,0,7,2,0,3] [] Required := by
  refine priced 40 [(1,p 0xc98b50c5a4caa9a239482c518828c2),(1,p 0xc98b50c5a4ca699e39482c418820c2),(4,p 0xc98b50c5a4aa679e314824418820c2)] ?_
  decide +kernel

theorem step13344 : Forces 13 101 8 [1,4,0,6,0,0,0,0,0,2,7,3] [] Required := by
  refine priced 10002 [(833,p 0x32aa279e314824418820c2),(834,p 0x32aa279a294824418820c2),(3333,p 0x2279a294a)] ?_
  decide +kernel

theorem step13345 : Forces 13 101 8 [1,4,0,0,6,0,0,0,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13346 : Forces 13 101 8 [1,4,7,0,6,0,0,0,0,2,0,3] [] Required := by
  refine priced 11 [(1,p 0xc98b5195d544831468c41852082902),(1,p 0xc98b5154513c63142108)] ?_
  decide +kernel

theorem step29050 : Forces 13 101 9 [1,4,0,7,6,0,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step29051 : Forces 13 101 9 [1,4,8,7,6,0,0,0,0,2,0,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step29052 : Forces 13 101 9 [1,4,0,7,6,8,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(645,p 0x64c5a8cb2a90730839441c834518828c2),(484,p 0x64c5a8caa890730739439c82c418820c2),(161,p 0x3262d45513c739818c6),(162,p 0x64c5a8aa239ce),(161,p 0x19316a2239ce)] ?_
  decide +kernel

theorem step29053 : Forces 13 101 9 [1,4,0,7,6,0,8,0,0,2,0,3] [] Required := by
  refine priced 10002 [(874,p 0x64c5a8cae520e44831439882c518828c2),(194,p 0x64c5a8caa4a0e44831439882c518828c2),(97,p 0x64c5a8aa2420e3c631418c6),(291,p 0x19316a2a42103c631418c6),(292,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step29054 : Forces 13 101 9 [1,4,0,7,6,0,0,8,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step29055 : Forces 13 101 9 [1,4,0,7,6,0,0,0,8,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x64c5a862d26554c8314398834518828c2),(527,p 0x64c5a862d265344731439882c518828c2),(394,p 0x64c5a879a318a)] ?_
  decide +kernel

theorem step29056 : Forces 13 101 9 [1,4,0,7,6,0,0,0,0,2,8,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step13347 : Forces 13 101 8 [1,4,0,7,6,0,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29051⟩, True.intro⟩, True.intro⟩, step29052⟩, step29053⟩, step29054⟩, step29055⟩, True.intro⟩, step29056⟩, True.intro⟩
  decide +kernel

theorem step29057 : Forces 13 101 9 [1,4,0,0,6,7,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step29058 : Forces 13 101 9 [1,4,8,0,6,7,0,0,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step29059 : Forces 13 101 9 [1,4,0,8,6,7,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step61751 : Forces 13 101 10 [1,4,0,0,6,7,8,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step61752 : Forces 13 101 10 [1,4,9,0,6,7,8,0,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61753 : Forces 13 101 10 [1,4,0,9,6,7,8,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61754 : Forces 13 101 10 [1,4,0,0,6,7,8,9,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61755 : Forces 13 101 10 [1,4,0,0,6,7,8,0,9,2,0,3] [] Required := by
  refine priced 10000 [(476,p 0x3262d4316932620e29061482913c618830c2),(238,p 0xc98b50c5a4a90838d24318818c2),(953,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step61756 : Forces 13 101 10 [1,4,0,0,6,7,8,0,0,2,9,3] [] Required := by
  refine priced 9997 [(270,p 0xcb2620e310614829134618830c2),(271,p 0x653210710830d24318818c2),(1891,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step29060 : Forces 13 101 9 [1,4,0,0,6,7,8,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61752⟩, step61753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61754⟩, step61755⟩, True.intro⟩, step61756⟩, True.intro⟩
  decide +kernel

theorem step61757 : Forces 13 101 10 [1,4,0,0,6,7,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step61758 : Forces 13 101 10 [1,4,9,0,6,7,0,8,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61759 : Forces 13 101 10 [1,4,0,9,6,7,0,8,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step61760 : Forces 13 101 10 [1,4,0,0,6,7,9,8,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61761 : Forces 13 101 10 [1,4,0,0,6,7,0,8,9,2,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step114524 : Forces 13 101 11 [1,4,0,0,6,7,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114525 : Forces 13 101 11 [1,4,10,0,6,7,0,8,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step434239 : Forces 13 101 16 [1,4,0,10,6,7,0,8,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434240 : Forces 13 101 16 [1,4,15,10,6,7,0,8,0,2,9,3] [] Required := by
  refine priced 10002 [(1667,p 0x32525044839839ca),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step434241 : Forces 13 101 16 [1,4,0,10,6,7,15,8,0,2,9,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step434242 : Forces 13 101 16 [1,4,0,10,6,7,0,8,15,2,9,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step408998 : Forces 13 101 15 [1,4,0,10,6,7,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step434239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434241⟩, True.intro⟩, step434242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358994 : Forces 13 101 14 [1,4,0,10,6,7,0,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408998
  decide +kernel

theorem step270454 : Forces 13 101 13 [1,4,0,10,6,7,0,8,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step358994
  decide +kernel

theorem step182704 : Forces 13 101 12 [1,4,0,10,6,7,0,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270454
  decide +kernel

theorem step114526 : Forces 13 101 11 [1,4,0,10,6,7,0,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182704
  decide +kernel

theorem step114527 : Forces 13 101 11 [1,4,0,0,6,7,10,8,0,2,9,3] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step114528 : Forces 13 101 11 [1,4,0,0,6,7,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61762 : Forces 13 101 10 [1,4,0,0,6,7,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114525⟩, step114526⟩, True.intro⟩, True.intro⟩, step114527⟩, True.intro⟩, step114528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29061 : Forces 13 101 9 [1,4,0,0,6,7,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61758⟩, step61759⟩, True.intro⟩, True.intro⟩, step61760⟩, True.intro⟩, step61761⟩, True.intro⟩, step61762⟩, True.intro⟩
  decide +kernel

theorem step29062 : Forces 13 101 9 [1,4,0,0,6,7,0,0,8,2,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step29063 : Forces 13 101 9 [1,4,0,0,6,7,0,0,0,2,8,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step13348 : Forces 13 101 8 [1,4,0,0,6,7,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29058⟩, step29059⟩, True.intro⟩, True.intro⟩, step29060⟩, step29061⟩, step29062⟩, True.intro⟩, step29063⟩, True.intro⟩
  decide +kernel

theorem step29064 : Forces 13 101 9 [1,4,0,0,6,0,7,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step29065 : Forces 13 101 9 [1,4,8,0,6,0,7,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step61763 : Forces 13 101 10 [1,4,0,8,6,0,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61764 : Forces 13 101 10 [1,4,9,8,6,0,7,0,0,2,0,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step61765 : Forces 13 101 10 [1,4,0,8,6,9,7,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a32a948388418420a2c518828c2),(1,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step61766 : Forces 13 101 10 [1,4,0,8,6,0,7,9,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step61767 : Forces 13 101 10 [1,4,0,8,6,0,7,0,9,2,0,3] [] Required := by
  refine priced 9999 [(317,p 0x3262d4316932520e4c831439882c518828c2),(477,p 0x3262d431692e520e44731439882c518828c2),(317,p 0x3262d431692e4a0e44731439882c518828c2),(476,p 0x3262d421081e318a)] ?_
  decide +kernel

theorem step61768 : Forces 13 101 10 [1,4,0,8,6,0,7,0,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step29066 : Forces 13 101 9 [1,4,0,8,6,0,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61764⟩, True.intro⟩, True.intro⟩, step61765⟩, True.intro⟩, step61766⟩, step61767⟩, True.intro⟩, step61768⟩, True.intro⟩
  decide +kernel

theorem step61769 : Forces 13 101 10 [1,4,0,0,6,8,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step61770 : Forces 13 101 10 [1,4,9,0,6,8,7,0,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step61771 : Forces 13 101 10 [1,4,0,9,6,8,7,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61772 : Forces 13 101 10 [1,4,0,0,6,8,7,9,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61773 : Forces 13 101 10 [1,4,0,0,6,8,7,0,9,2,0,3] [] Required := by
  refine priced 10000 [(476,p 0x3262d4316932620e29061482913c618830c2),(238,p 0xc98b50c5a4a90838d24318818c2),(953,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step61774 : Forces 13 101 10 [1,4,0,0,6,8,7,0,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step29067 : Forces 13 101 9 [1,4,0,0,6,8,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61770⟩, step61771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61772⟩, step61773⟩, True.intro⟩, step61774⟩, True.intro⟩
  decide +kernel

theorem step61775 : Forces 13 101 10 [1,4,0,0,6,0,7,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step61776 : Forces 13 101 10 [1,4,9,0,6,0,7,8,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step61777 : Forces 13 101 10 [1,4,0,9,6,0,7,8,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step61778 : Forces 13 101 10 [1,4,0,0,6,9,7,8,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step61779 : Forces 13 101 10 [1,4,0,0,6,0,7,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step114529 : Forces 13 101 11 [1,4,0,0,6,0,7,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step114530 : Forces 13 101 11 [1,4,10,0,6,0,7,8,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step358995 : Forces 13 101 14 [1,4,0,10,6,0,7,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358996 : Forces 13 101 14 [1,4,13,10,6,0,7,8,0,2,9,3] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e4483143988),(1,p 0x318c)] ?_
  decide +kernel

theorem step449424 : Forces 13 101 18 [1,4,0,10,6,13,7,8,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450539 : Forces 13 101 19 [1,4,17,10,6,13,7,8,0,2,9,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450540 : Forces 13 101 19 [1,4,17,10,6,13,7,8,18,2,9,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step449425 : Forces 13 101 18 [1,4,17,10,6,13,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step450539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449426 : Forces 13 101 18 [1,4,0,10,6,13,7,8,17,2,9,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step445227 : Forces 13 101 17 [1,4,0,10,6,13,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step449424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434243 : Forces 13 101 16 [1,4,0,10,6,13,7,8,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step445227
  decide +kernel

theorem step408999 : Forces 13 101 15 [1,4,0,10,6,13,7,8,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434243
  decide +kernel

theorem step358997 : Forces 13 101 14 [1,4,0,10,6,13,7,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step408999
  decide +kernel

theorem step358998 : Forces 13 101 14 [1,4,0,10,6,0,7,8,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270455 : Forces 13 101 13 [1,4,0,10,6,0,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step358995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358996⟩, True.intro⟩, True.intro⟩, step358997⟩, True.intro⟩, True.intro⟩, step358998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182705 : Forces 13 101 12 [1,4,0,10,6,0,7,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270455
  decide +kernel

theorem step114531 : Forces 13 101 11 [1,4,0,10,6,0,7,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182705
  decide +kernel

theorem step114532 : Forces 13 101 11 [1,4,0,0,6,10,7,8,0,2,9,3] [] Required := by
  refine priced 4 [(1,p 0x14948b1c318818c2),(1,p 0x29291618c6)] ?_
  decide +kernel

theorem step114533 : Forces 13 101 11 [1,4,0,0,6,0,7,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61780 : Forces 13 101 10 [1,4,0,0,6,0,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114530⟩, step114531⟩, True.intro⟩, step114532⟩, True.intro⟩, True.intro⟩, step114533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29068 : Forces 13 101 9 [1,4,0,0,6,0,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61776⟩, step61777⟩, True.intro⟩, step61778⟩, True.intro⟩, True.intro⟩, step61779⟩, True.intro⟩, step61780⟩, True.intro⟩
  decide +kernel

theorem step29069 : Forces 13 101 9 [1,4,0,0,6,0,7,0,8,2,0,3] [] Required := by
  refine priced 10004 [(60,p 0x64c5a862d264b41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f2c518828c2),(539,p 0x64c5a862d254a41c890628f2c518828c2),(179,p 0x64c5a862d254841c78e628d24318818c2),(539,p 0x64c5a862d254841c78e628b24318818c2),(180,p 0x64c5a862d254841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step61781 : Forces 13 101 10 [1,4,0,0,6,0,7,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61782 : Forces 13 101 10 [1,4,9,0,6,0,7,0,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step270456 : Forces 13 101 13 [1,4,0,9,6,0,7,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270457 : Forces 13 101 13 [1,4,12,9,6,0,7,0,0,2,8,3] [] Required := by
  refine priced 20 [(2,p 0xcae520e4483143988),(1,p 0x55121071e398a)] ?_
  decide +kernel

theorem step270458 : Forces 13 101 13 [1,4,0,9,6,12,7,0,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step409000 : Forces 13 101 15 [1,4,0,9,6,0,7,12,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409001 : Forces 13 101 15 [1,4,14,9,6,0,7,12,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step445228 : Forces 13 101 17 [1,4,0,9,6,14,7,12,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445229 : Forces 13 101 17 [1,4,16,9,6,14,7,12,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step445230 : Forces 13 101 17 [1,4,0,9,6,14,7,12,16,2,8,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step434244 : Forces 13 101 16 [1,4,0,9,6,14,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step445228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409002 : Forces 13 101 15 [1,4,0,9,6,14,7,12,0,2,8,3] [] Required := by
  refine advance 3 5 ?_ step434244
  decide +kernel

theorem step409003 : Forces 13 101 15 [1,4,0,9,6,0,7,12,14,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step358999 : Forces 13 101 14 [1,4,0,9,6,0,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step409000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409001⟩, True.intro⟩, True.intro⟩, step409002⟩, True.intro⟩, True.intro⟩, step409003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270459 : Forces 13 101 13 [1,4,0,9,6,0,7,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step358999
  decide +kernel

theorem step270460 : Forces 13 101 13 [1,4,0,9,6,0,7,0,12,2,8,3] [] Required := by
  refine priced 10002 [(476,p 0x32520e44731439882c518828c2),(953,p 0x2a420e3c7314318824418820c2),(1904,p 0x8420318c)] ?_
  decide +kernel

theorem step182706 : Forces 13 101 12 [1,4,0,9,6,0,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270457⟩, True.intro⟩, True.intro⟩, step270458⟩, True.intro⟩, step270459⟩, step270460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114534 : Forces 13 101 11 [1,4,0,9,6,0,7,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182706
  decide +kernel

theorem step61783 : Forces 13 101 10 [1,4,0,9,6,0,7,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114534
  decide +kernel

theorem step61784 : Forces 13 101 10 [1,4,0,0,6,9,7,0,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x1544841c58e18c4)] ?_
  decide +kernel

theorem step270461 : Forces 13 101 13 [1,4,0,0,6,0,7,9,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step270462 : Forces 13 101 13 [1,4,12,0,6,0,7,9,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step409004 : Forces 13 101 15 [1,4,0,12,6,0,7,9,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409005 : Forces 13 101 15 [1,4,14,12,6,0,7,9,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step434245 : Forces 13 101 16 [1,4,0,12,6,14,7,9,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434246 : Forces 13 101 16 [1,4,15,12,6,14,7,9,0,2,8,3] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step434247 : Forces 13 101 16 [1,4,0,12,6,14,7,9,15,2,8,3] [] Required := by
  refine priced 7 [(1,p 0x2c418820c2)] ?_
  decide +kernel

theorem step409006 : Forces 13 101 15 [1,4,0,12,6,14,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step434245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409007 : Forces 13 101 15 [1,4,0,12,6,0,7,9,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359000 : Forces 13 101 14 [1,4,0,12,6,0,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step409004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409005⟩, True.intro⟩, True.intro⟩, step409006⟩, True.intro⟩, True.intro⟩, step409007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270463 : Forces 13 101 13 [1,4,0,12,6,0,7,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359000
  decide +kernel

theorem step270464 : Forces 13 101 13 [1,4,0,0,6,12,7,9,0,2,8,3] [] Required := by
  refine priced 10001 [(667,p 0x19292812938b1c318818c2),(2666,p 0x14948b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step270465 : Forces 13 101 13 [1,4,0,0,6,0,7,9,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step182707 : Forces 13 101 12 [1,4,0,0,6,0,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step270461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270462⟩, step270463⟩, True.intro⟩, step270464⟩, True.intro⟩, True.intro⟩, step270465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114535 : Forces 13 101 11 [1,4,0,0,6,0,7,9,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182707
  decide +kernel

theorem step61785 : Forces 13 101 10 [1,4,0,0,6,0,7,9,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114535
  decide +kernel

theorem step61786 : Forces 13 101 10 [1,4,0,0,6,0,7,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29070 : Forces 13 101 9 [1,4,0,0,6,0,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step61781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61782⟩, step61783⟩, True.intro⟩, step61784⟩, True.intro⟩, step61785⟩, step61786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13349 : Forces 13 101 8 [1,4,0,0,6,0,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29065⟩, step29066⟩, True.intro⟩, step29067⟩, True.intro⟩, step29068⟩, step29069⟩, True.intro⟩, step29070⟩, True.intro⟩
  decide +kernel

end Pure13L101
