import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97673 : Forces 13 101 10 [4,1,0,0,0,0,7,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step97674 : Forces 13 101 10 [4,1,9,0,0,0,7,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step250643 : Forces 13 101 12 [4,1,0,9,0,0,7,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250644 : Forces 13 101 12 [4,1,11,9,0,0,7,3,0,0,6,2] [] Required := by
  refine priced 8 [(2,p 0x32992940949c89a2948),(1,p 0x154c94a0294a)] ?_
  decide +kernel

theorem step347486 : Forces 13 101 13 [4,1,0,9,11,0,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347487 : Forces 13 101 13 [4,1,12,9,11,0,7,3,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xca64a50252722318a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step403035 : Forces 13 101 14 [4,1,0,9,11,12,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step403036 : Forces 13 101 14 [4,1,13,9,11,12,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step403037 : Forces 13 101 14 [4,1,0,9,11,12,7,3,13,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step403038 : Forces 13 101 14 [4,1,0,9,11,12,7,3,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step347488 : Forces 13 101 13 [4,1,0,9,11,12,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step403035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403037⟩, step403038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347489 : Forces 13 101 13 [4,1,0,9,11,0,7,3,12,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c831441882c518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step347490 : Forces 13 101 13 [4,1,0,9,11,0,7,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250645 : Forces 13 101 12 [4,1,0,9,11,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347487⟩, True.intro⟩, True.intro⟩, step347488⟩, True.intro⟩, True.intro⟩, step347489⟩, step347490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347491 : Forces 13 101 13 [4,1,0,9,0,11,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step347492 : Forces 13 101 13 [4,1,12,9,0,11,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step347493 : Forces 13 101 13 [4,1,0,9,12,11,7,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step347494 : Forces 13 101 13 [4,1,0,9,0,11,7,3,12,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x64c52462902d472241482c518828c2),(715,p 0x314a1a294824418818c2)] ?_
  decide +kernel

theorem step347495 : Forces 13 101 13 [4,1,0,9,0,11,7,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step250646 : Forces 13 101 12 [4,1,0,9,0,11,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347492⟩, True.intro⟩, step347493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347494⟩, step347495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250647 : Forces 13 101 12 [4,1,0,9,0,0,7,3,11,0,6,2] [] Required := by
  refine priced 9999 [(247,p 0x19314918a40c51c9a641482c518828c2),(123,p 0x19314918a40b51c9a641482c518828c2),(247,p 0x19314918a40b51c9a239482c518828c2),(741,p 0x64a52489e294824418820c2)] ?_
  decide +kernel

theorem step347496 : Forces 13 101 13 [4,1,0,9,0,0,7,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step347497 : Forces 13 101 13 [4,1,12,9,0,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step403039 : Forces 13 101 14 [4,1,0,9,12,0,7,3,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step403040 : Forces 13 101 14 [4,1,13,9,12,0,7,3,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step431680 : Forces 13 101 15 [4,1,0,9,12,13,7,3,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431681 : Forces 13 101 15 [4,1,14,9,12,13,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431682 : Forces 13 101 15 [4,1,0,9,12,13,7,3,14,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step403041 : Forces 13 101 14 [4,1,0,9,12,13,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step431680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403042 : Forces 13 101 14 [4,1,0,9,12,0,7,3,13,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step347498 : Forces 13 101 13 [4,1,0,9,12,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step403039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403040⟩, True.intro⟩, True.intro⟩, step403041⟩, True.intro⟩, True.intro⟩, step403042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347499 : Forces 13 101 13 [4,1,0,9,0,12,7,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step347500 : Forces 13 101 13 [4,1,0,9,0,0,7,3,12,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step250648 : Forces 13 101 12 [4,1,0,9,0,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step347496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347497⟩, True.intro⟩, step347498⟩, step347499⟩, True.intro⟩, True.intro⟩, step347500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163621 : Forces 13 101 11 [4,1,0,9,0,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250644⟩, True.intro⟩, step250645⟩, step250646⟩, True.intro⟩, True.intro⟩, step250647⟩, step250648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97675 : Forces 13 101 10 [4,1,0,9,0,0,7,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step163621
  decide +kernel

theorem step250649 : Forces 13 101 12 [4,1,0,0,9,0,7,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250650 : Forces 13 101 12 [4,1,11,0,9,0,7,3,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step347501 : Forces 13 101 13 [4,1,0,11,9,0,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step431683 : Forces 13 101 15 [4,1,12,11,9,0,7,3,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step431684 : Forces 13 101 15 [4,1,12,11,9,14,7,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step431685 : Forces 13 101 15 [4,1,12,11,9,0,7,3,14,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step431686 : Forces 13 101 15 [4,1,12,11,9,0,7,3,0,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step403043 : Forces 13 101 14 [4,1,12,11,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step431683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431684⟩, True.intro⟩, True.intro⟩, step431685⟩, step431686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347502 : Forces 13 101 13 [4,1,12,11,9,0,7,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step403043
  decide +kernel

theorem step403044 : Forces 13 101 14 [4,1,0,11,9,12,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step403045 : Forces 13 101 14 [4,1,13,11,9,12,7,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a04a4e)] ?_
  decide +kernel

theorem step403046 : Forces 13 101 14 [4,1,0,11,9,12,7,3,13,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403047 : Forces 13 101 14 [4,1,0,11,9,12,7,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step347503 : Forces 13 101 13 [4,1,0,11,9,12,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step403044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403046⟩, step403047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347504 : Forces 13 101 13 [4,1,0,11,9,0,7,3,12,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c831441882c518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step347505 : Forces 13 101 13 [4,1,0,11,9,0,7,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250651 : Forces 13 101 12 [4,1,0,11,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347502⟩, True.intro⟩, True.intro⟩, step347503⟩, True.intro⟩, True.intro⟩, step347504⟩, step347505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347506 : Forces 13 101 13 [4,1,0,0,9,11,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step347507 : Forces 13 101 13 [4,1,12,0,9,11,7,3,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xca64a502c420c2104),(1,p 0x194c94a02908),(2,p 0x154c94a02108)] ?_
  decide +kernel

theorem step347508 : Forces 13 101 13 [4,1,0,12,9,11,7,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step347509 : Forces 13 101 13 [4,1,0,0,9,11,7,3,12,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x326292314814a3912c518828c2),(1000,p 0x18a50b1c318818c2),(333,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step347510 : Forces 13 101 13 [4,1,0,0,9,11,7,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step250652 : Forces 13 101 12 [4,1,0,0,9,11,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347507⟩, step347508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347509⟩, step347510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250653 : Forces 13 101 12 [4,1,0,0,9,0,7,3,11,0,6,2] [] Required := by
  refine priced 9998 [(612,p 0x19314918a40c51c99262912c518828c2),(204,p 0x19314918a40c51c990628f2c518828c2),(204,p 0x294a0e63091c318818c2),(1021,p 0x631848e18c4)] ?_
  decide +kernel

theorem step347511 : Forces 13 101 13 [4,1,0,0,9,0,7,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347512 : Forces 13 101 13 [4,1,12,0,9,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step403048 : Forces 13 101 14 [4,1,0,12,9,0,7,3,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step444323 : Forces 13 101 16 [4,1,13,12,9,0,7,3,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step444324 : Forces 13 101 16 [4,1,13,12,9,15,7,3,0,11,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step444325 : Forces 13 101 16 [4,1,13,12,9,0,7,3,15,11,6,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step431687 : Forces 13 101 15 [4,1,13,12,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step444323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444324⟩, True.intro⟩, True.intro⟩, step444325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403049 : Forces 13 101 14 [4,1,13,12,9,0,7,3,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step431687
  decide +kernel

theorem step431688 : Forces 13 101 15 [4,1,0,12,9,13,7,3,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431689 : Forces 13 101 15 [4,1,14,12,9,13,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431690 : Forces 13 101 15 [4,1,0,12,9,13,7,3,14,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step403050 : Forces 13 101 14 [4,1,0,12,9,13,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step431688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403051 : Forces 13 101 14 [4,1,0,12,9,0,7,3,13,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step347513 : Forces 13 101 13 [4,1,0,12,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step403048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403049⟩, True.intro⟩, True.intro⟩, step403050⟩, True.intro⟩, True.intro⟩, step403051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347514 : Forces 13 101 13 [4,1,0,0,9,12,7,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step347515 : Forces 13 101 13 [4,1,0,0,9,0,7,3,12,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step250654 : Forces 13 101 12 [4,1,0,0,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step347511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347512⟩, step347513⟩, True.intro⟩, step347514⟩, True.intro⟩, True.intro⟩, step347515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163622 : Forces 13 101 11 [4,1,0,0,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250650⟩, step250651⟩, True.intro⟩, step250652⟩, True.intro⟩, True.intro⟩, step250653⟩, step250654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97676 : Forces 13 101 10 [4,1,0,0,9,0,7,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step163622
  decide +kernel

theorem step250655 : Forces 13 101 12 [4,1,0,0,0,9,7,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step250656 : Forces 13 101 12 [4,1,11,0,0,9,7,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step347516 : Forces 13 101 13 [4,1,0,11,0,9,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step347517 : Forces 13 101 13 [4,1,12,11,0,9,7,3,0,0,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5025271e2948),(1666,p 0x32992940949c314a)] ?_
  decide +kernel

theorem step403052 : Forces 13 101 14 [4,1,0,11,12,9,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step403053 : Forces 13 101 14 [4,1,13,11,12,9,7,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xca64a50)] ?_
  decide +kernel

theorem step403054 : Forces 13 101 14 [4,1,0,11,12,9,7,3,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step403055 : Forces 13 101 14 [4,1,0,11,12,9,7,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step347518 : Forces 13 101 13 [4,1,0,11,12,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step403052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403054⟩, step403055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347519 : Forces 13 101 13 [4,1,0,11,0,9,7,3,12,0,6,2] [] Required := by
  refine priced 10004 [(345,p 0xc98a48c520628e294626414834618828c2),(345,p 0xc98a48c520628e29462641482c518828c2),(1034,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step347520 : Forces 13 101 13 [4,1,0,11,0,9,7,3,0,12,6,2] [] Required := by
  refine priced 9999 [(476,p 0x64c4a0524e252622314824418820c2),(2381,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step250657 : Forces 13 101 12 [4,1,0,11,0,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347517⟩, True.intro⟩, step347518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347519⟩, step347520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250658 : Forces 13 101 12 [4,1,0,0,11,9,7,3,0,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250659 : Forces 13 101 12 [4,1,0,0,0,9,7,3,11,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step250660 : Forces 13 101 12 [4,1,0,0,0,9,7,3,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step163623 : Forces 13 101 11 [4,1,0,0,0,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250656⟩, step250657⟩, step250658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250659⟩, step250660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97677 : Forces 13 101 10 [4,1,0,0,0,9,7,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step163623
  decide +kernel

theorem step97678 : Forces 13 101 10 [4,1,0,0,0,0,7,3,9,0,6,2] [] Required := by
  refine priced 9999 [(333,p 0x326292314818a3934d12c518828c2),(167,p 0x326292314816a3934cf2c518828c2),(167,p 0x326292314816a39344f2c518828c2),(166,p 0x3262922d4814a39344f2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step97679 : Forces 13 101 10 [4,1,0,0,0,0,7,3,0,9,6,2] [] Required := by
  refine priced 10005 [(556,p 0x1931281893934512c518828c2),(555,p 0x992940f2c91c318818c2),(1667,p 0x94a469648e18c4),(1666,p 0x6962108)] ?_
  decide +kernel

theorem step47697 : Forces 13 101 9 [4,1,0,0,0,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step97673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97674⟩, step97675⟩, step97676⟩, step97677⟩, True.intro⟩, True.intro⟩, step97678⟩, step97679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20806 : Forces 13 101 8 [4,1,0,0,0,0,7,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47697
  decide +kernel

theorem step20807 : Forces 13 101 8 [4,1,0,0,0,0,0,3,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x64c52462905534cf2c518828c2),(271,p 0x64c52462904d344f2c518828c2),(270,p 0x64c52462904d344d2c518820c2),(270,p 0x64c52462904d33cd2c518820c2),(270,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step97680 : Forces 13 101 10 [4,1,0,0,0,0,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step97681 : Forces 13 101 10 [4,1,9,0,0,0,0,3,0,7,6,2] [] Required := by
  refine priced 20 [(3,p 0x1529282289a58841842082102),(1,p 0x1529282279a2908),(1,p 0x1325282279a2908),(1,p 0x132528226962108)] ?_
  decide +kernel

theorem step163624 : Forces 13 101 11 [4,1,0,9,0,0,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step163625 : Forces 13 101 11 [4,1,10,9,0,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250661 : Forces 13 101 12 [4,1,0,9,10,0,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step250662 : Forces 13 101 12 [4,1,11,9,10,0,0,3,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0xc9894113c63143188),(4,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step347521 : Forces 13 101 13 [4,1,0,9,10,11,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347522 : Forces 13 101 13 [4,1,12,9,10,11,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347523 : Forces 13 101 13 [4,1,0,9,10,11,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347524 : Forces 13 101 13 [4,1,0,9,10,11,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250663 : Forces 13 101 12 [4,1,0,9,10,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347523⟩, True.intro⟩, step347524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347525 : Forces 13 101 13 [4,1,0,9,10,0,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347526 : Forces 13 101 13 [4,1,12,9,10,0,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449150 : Forces 13 101 17 [4,1,0,9,10,12,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449151 : Forces 13 101 17 [4,1,16,9,10,12,11,3,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step449152 : Forces 13 101 17 [4,1,0,9,10,12,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step444326 : Forces 13 101 16 [4,1,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step449150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431691 : Forces 13 101 15 [4,1,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step444326
  decide +kernel

theorem step403056 : Forces 13 101 14 [4,1,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step431691
  decide +kernel

theorem step347527 : Forces 13 101 13 [4,1,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step403056
  decide +kernel

theorem step347528 : Forces 13 101 13 [4,1,0,9,10,0,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250664 : Forces 13 101 12 [4,1,0,9,10,0,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347526⟩, True.intro⟩, True.intro⟩, step347527⟩, True.intro⟩, True.intro⟩, step347528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250665 : Forces 13 101 12 [4,1,0,9,10,0,0,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step163626 : Forces 13 101 11 [4,1,0,9,10,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step250661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250662⟩, True.intro⟩, True.intro⟩, step250663⟩, step250664⟩, True.intro⟩, step250665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250666 : Forces 13 101 12 [4,1,0,9,0,10,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250667 : Forces 13 101 12 [4,1,11,9,0,10,0,3,0,7,6,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step347529 : Forces 13 101 13 [4,1,0,9,11,10,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347530 : Forces 13 101 13 [4,1,12,9,11,10,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347531 : Forces 13 101 13 [4,1,0,9,11,10,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347532 : Forces 13 101 13 [4,1,0,9,11,10,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250668 : Forces 13 101 12 [4,1,0,9,11,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347531⟩, True.intro⟩, step347532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347533 : Forces 13 101 13 [4,1,0,9,0,10,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347534 : Forces 13 101 13 [4,1,12,9,0,10,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347535 : Forces 13 101 13 [4,1,0,9,12,10,11,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step347536 : Forces 13 101 13 [4,1,0,9,0,10,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250669 : Forces 13 101 12 [4,1,0,9,0,10,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347534⟩, True.intro⟩, step347535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250670 : Forces 13 101 12 [4,1,0,9,0,10,0,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163627 : Forces 13 101 11 [4,1,0,9,0,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step250666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250667⟩, True.intro⟩, step250668⟩, True.intro⟩, step250669⟩, True.intro⟩, step250670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163628 : Forces 13 101 11 [4,1,0,9,0,0,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163629 : Forces 13 101 11 [4,1,0,9,0,0,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step97682 : Forces 13 101 10 [4,1,0,9,0,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step163624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163625⟩, True.intro⟩, step163626⟩, step163627⟩, step163628⟩, True.intro⟩, step163629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163630 : Forces 13 101 11 [4,1,0,0,9,0,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step163631 : Forces 13 101 11 [4,1,10,0,9,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250671 : Forces 13 101 12 [4,1,0,10,9,0,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step250672 : Forces 13 101 12 [4,1,11,10,9,0,0,3,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0xc9894113c63143188),(4,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step347537 : Forces 13 101 13 [4,1,0,10,9,11,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347538 : Forces 13 101 13 [4,1,12,10,9,11,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347539 : Forces 13 101 13 [4,1,0,10,9,11,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347540 : Forces 13 101 13 [4,1,0,10,9,11,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250673 : Forces 13 101 12 [4,1,0,10,9,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347539⟩, True.intro⟩, step347540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347541 : Forces 13 101 13 [4,1,0,10,9,0,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347542 : Forces 13 101 13 [4,1,12,10,9,0,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449153 : Forces 13 101 17 [4,1,0,10,9,12,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449154 : Forces 13 101 17 [4,1,16,10,9,12,11,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step449155 : Forces 13 101 17 [4,1,0,10,9,12,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step444327 : Forces 13 101 16 [4,1,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step449153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431692 : Forces 13 101 15 [4,1,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step444327
  decide +kernel

theorem step403057 : Forces 13 101 14 [4,1,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step431692
  decide +kernel

theorem step347543 : Forces 13 101 13 [4,1,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step403057
  decide +kernel

theorem step347544 : Forces 13 101 13 [4,1,0,10,9,0,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250674 : Forces 13 101 12 [4,1,0,10,9,0,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347542⟩, True.intro⟩, True.intro⟩, step347543⟩, True.intro⟩, True.intro⟩, step347544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250675 : Forces 13 101 12 [4,1,0,10,9,0,0,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step163632 : Forces 13 101 11 [4,1,0,10,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step250671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250672⟩, True.intro⟩, True.intro⟩, step250673⟩, step250674⟩, True.intro⟩, step250675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250676 : Forces 13 101 12 [4,1,0,0,9,10,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250677 : Forces 13 101 12 [4,1,11,0,9,10,0,3,0,7,6,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992730839468c41862082902),(65,p 0x325a504c839858841842082102),(850,p 0x2a4a5044839858841842082102),(1830,p 0x992940839c2108)] ?_
  decide +kernel

theorem step347545 : Forces 13 101 13 [4,1,0,11,9,10,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347546 : Forces 13 101 13 [4,1,12,11,9,10,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347547 : Forces 13 101 13 [4,1,0,11,9,10,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347548 : Forces 13 101 13 [4,1,0,11,9,10,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250678 : Forces 13 101 12 [4,1,0,11,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347547⟩, True.intro⟩, step347548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347549 : Forces 13 101 13 [4,1,0,0,9,10,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347550 : Forces 13 101 13 [4,1,12,0,9,10,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347551 : Forces 13 101 13 [4,1,0,12,9,10,11,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step347552 : Forces 13 101 13 [4,1,0,0,9,10,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250679 : Forces 13 101 12 [4,1,0,0,9,10,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347550⟩, step347551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250680 : Forces 13 101 12 [4,1,0,0,9,10,0,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step163633 : Forces 13 101 11 [4,1,0,0,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step250676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250677⟩, step250678⟩, True.intro⟩, True.intro⟩, step250679⟩, True.intro⟩, step250680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163634 : Forces 13 101 11 [4,1,0,0,9,0,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163635 : Forces 13 101 11 [4,1,0,0,9,0,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step97683 : Forces 13 101 10 [4,1,0,0,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step163630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163631⟩, step163632⟩, True.intro⟩, step163633⟩, step163634⟩, True.intro⟩, step163635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163636 : Forces 13 101 11 [4,1,0,0,0,9,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163637 : Forces 13 101 11 [4,1,10,0,0,9,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250681 : Forces 13 101 12 [4,1,0,10,0,9,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250682 : Forces 13 101 12 [4,1,11,10,0,9,0,3,0,7,6,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step347553 : Forces 13 101 13 [4,1,0,10,11,9,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347554 : Forces 13 101 13 [4,1,12,10,11,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347555 : Forces 13 101 13 [4,1,0,10,11,9,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347556 : Forces 13 101 13 [4,1,0,10,11,9,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250683 : Forces 13 101 12 [4,1,0,10,11,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347555⟩, True.intro⟩, step347556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347557 : Forces 13 101 13 [4,1,0,10,0,9,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347558 : Forces 13 101 13 [4,1,12,10,0,9,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449156 : Forces 13 101 17 [4,1,0,10,12,9,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449157 : Forces 13 101 17 [4,1,16,10,12,9,11,3,0,7,6,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step449158 : Forces 13 101 17 [4,1,0,10,12,9,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step444328 : Forces 13 101 16 [4,1,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step449156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431693 : Forces 13 101 15 [4,1,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step444328
  decide +kernel

theorem step403058 : Forces 13 101 14 [4,1,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step431693
  decide +kernel

theorem step347559 : Forces 13 101 13 [4,1,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step403058
  decide +kernel

theorem step347560 : Forces 13 101 13 [4,1,0,10,0,9,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250684 : Forces 13 101 12 [4,1,0,10,0,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347558⟩, True.intro⟩, step347559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250685 : Forces 13 101 12 [4,1,0,10,0,9,0,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163638 : Forces 13 101 11 [4,1,0,10,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step250681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250682⟩, True.intro⟩, step250683⟩, True.intro⟩, step250684⟩, True.intro⟩, step250685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250686 : Forces 13 101 12 [4,1,0,0,10,9,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250687 : Forces 13 101 12 [4,1,11,0,10,9,0,3,0,7,6,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992730839468c41862082902),(65,p 0x325a504c839858841842082102),(850,p 0x2a4a5044839858841842082102),(1830,p 0x992940839c2108)] ?_
  decide +kernel

theorem step347561 : Forces 13 101 13 [4,1,0,11,10,9,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347562 : Forces 13 101 13 [4,1,12,11,10,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347563 : Forces 13 101 13 [4,1,0,11,10,9,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347564 : Forces 13 101 13 [4,1,0,11,10,9,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250688 : Forces 13 101 12 [4,1,0,11,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347563⟩, True.intro⟩, step347564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347565 : Forces 13 101 13 [4,1,0,0,10,9,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347566 : Forces 13 101 13 [4,1,12,0,10,9,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449159 : Forces 13 101 17 [4,1,0,12,10,9,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449160 : Forces 13 101 17 [4,1,16,12,10,9,11,3,0,7,6,2] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step449161 : Forces 13 101 17 [4,1,0,12,10,9,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step444329 : Forces 13 101 16 [4,1,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step449159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431694 : Forces 13 101 15 [4,1,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step444329
  decide +kernel

theorem step403059 : Forces 13 101 14 [4,1,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step431694
  decide +kernel

theorem step347567 : Forces 13 101 13 [4,1,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step403059
  decide +kernel

theorem step347568 : Forces 13 101 13 [4,1,0,0,10,9,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step250689 : Forces 13 101 12 [4,1,0,0,10,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step347565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347566⟩, step347567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250690 : Forces 13 101 12 [4,1,0,0,10,9,0,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step163639 : Forces 13 101 11 [4,1,0,0,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step250686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250687⟩, step250688⟩, True.intro⟩, True.intro⟩, step250689⟩, True.intro⟩, step250690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163640 : Forces 13 101 11 [4,1,0,0,0,9,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163641 : Forces 13 101 11 [4,1,0,0,0,9,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step97684 : Forces 13 101 10 [4,1,0,0,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step163636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163637⟩, step163638⟩, step163639⟩, True.intro⟩, step163640⟩, True.intro⟩, step163641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97685 : Forces 13 101 10 [4,1,0,0,0,0,9,3,0,7,6,2] [] Required := by
  refine priced 10005 [(556,p 0x1931281893934512c518828c2),(555,p 0x992940f2c91c318818c2),(1667,p 0x94a469648e18c4),(1666,p 0x6962108)] ?_
  decide +kernel

theorem step97686 : Forces 13 101 10 [4,1,0,0,0,0,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step47698 : Forces 13 101 9 [4,1,0,0,0,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step97680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97681⟩, step97682⟩, step97683⟩, step97684⟩, step97685⟩, True.intro⟩, step97686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20808 : Forces 13 101 8 [4,1,0,0,0,0,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step47698
  decide +kernel

theorem step1104 : Forces 13 101 5 [0,1,4,0,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 101 [(2,p 0x32cb2625055344d18830c410b),(3,p 0x32cb2625055344d18830a4109),(2,p 0x32cb262504d344d18830a4109),(4,p 0x32ca64a504d13cb1483084107),(1,p 0x1965325282289a4884187),(6,p 0x1965325282269a4884187),(1,p 0x16b583)] ?_
  decide +kernel

theorem step1105 : Forces 13 101 5 [0,1,0,4,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(667,p 0x32cb2625055344829058a310b),(666,p 0x32caa52504513462904883109),(1000,p 0x18b585)] ?_
  decide +kernel

theorem step1106 : Forces 13 101 5 [0,1,0,0,4,0,0,3,0,0,0,2] [] Required := by
  refine priced 9998 [(263,p 0x32cb2625055324c51e68c310b),(263,p 0x32cb2625055320c51e58a310b),(263,p 0x32cb262504d120c51e58a310b),(790,p 0x32ca64a5044f18c5163863107),(526,p 0x16b585)] ?_
  decide +kernel

end Pure13L101
