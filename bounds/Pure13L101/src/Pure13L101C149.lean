import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24090 : Forces 13 101 9 [1,2,0,0,0,0,7,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step24091 : Forces 13 101 9 [1,2,8,0,0,0,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53964 : Forces 13 101 10 [1,2,0,8,0,0,7,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53965 : Forces 13 101 10 [1,2,9,8,0,0,7,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170502 : Forces 13 101 12 [1,2,0,8,9,0,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170503 : Forces 13 101 12 [1,2,11,8,9,0,7,5,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step350856 : Forces 13 101 14 [1,2,0,8,9,11,7,5,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350857 : Forces 13 101 14 [1,2,13,8,9,11,7,5,0,0,6,4] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step350858 : Forces 13 101 14 [1,2,0,8,9,11,7,5,13,0,6,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step350859 : Forces 13 101 14 [1,2,0,8,9,11,7,5,0,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step258126 : Forces 13 101 13 [1,2,0,8,9,11,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step350856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350858⟩, step350859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170504 : Forces 13 101 12 [1,2,0,8,9,11,7,5,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step258126
  decide +kernel

theorem step170505 : Forces 13 101 12 [1,2,0,8,9,0,7,5,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170506 : Forces 13 101 12 [1,2,0,8,9,0,7,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104922 : Forces 13 101 11 [1,2,0,8,9,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170503⟩, True.intro⟩, True.intro⟩, step170504⟩, True.intro⟩, True.intro⟩, step170505⟩, step170506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53966 : Forces 13 101 10 [1,2,0,8,9,0,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104922
  decide +kernel

theorem step170507 : Forces 13 101 12 [1,2,0,8,0,9,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170508 : Forces 13 101 12 [1,2,11,8,0,9,7,5,0,0,6,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step350860 : Forces 13 101 14 [1,2,0,8,11,9,7,5,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350861 : Forces 13 101 14 [1,2,13,8,11,9,7,5,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step404794 : Forces 13 101 15 [1,2,0,8,11,9,7,5,13,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404795 : Forces 13 101 15 [1,2,14,8,11,9,7,5,13,0,6,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step404796 : Forces 13 101 15 [1,2,0,8,11,9,7,5,13,14,6,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step350862 : Forces 13 101 14 [1,2,0,8,11,9,7,5,13,0,6,4] [] Required := by
  refine splitGap ?_ step404794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350863 : Forces 13 101 14 [1,2,0,8,11,9,7,5,0,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step258127 : Forces 13 101 13 [1,2,0,8,11,9,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step350860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350862⟩, step350863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170509 : Forces 13 101 12 [1,2,0,8,11,9,7,5,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step258127
  decide +kernel

theorem step170510 : Forces 13 101 12 [1,2,0,8,0,9,7,5,11,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170511 : Forces 13 101 12 [1,2,0,8,0,9,7,5,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104923 : Forces 13 101 11 [1,2,0,8,0,9,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170508⟩, True.intro⟩, step170509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170510⟩, step170511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53967 : Forces 13 101 10 [1,2,0,8,0,9,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104923
  decide +kernel

theorem step170512 : Forces 13 101 12 [1,2,0,8,0,0,7,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170513 : Forces 13 101 12 [1,2,11,8,0,0,7,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step170514 : Forces 13 101 12 [1,2,0,8,11,0,7,5,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step350864 : Forces 13 101 14 [1,2,0,8,0,11,7,5,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350865 : Forces 13 101 14 [1,2,13,8,0,11,7,5,9,0,6,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step350866 : Forces 13 101 14 [1,2,0,8,13,11,7,5,9,0,6,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step350867 : Forces 13 101 14 [1,2,0,8,0,11,7,5,9,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step258128 : Forces 13 101 13 [1,2,0,8,0,11,7,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step350864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350865⟩, True.intro⟩, step350866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170515 : Forces 13 101 12 [1,2,0,8,0,11,7,5,9,0,6,4] [] Required := by
  refine advance 6 8 ?_ step258128
  decide +kernel

theorem step170516 : Forces 13 101 12 [1,2,0,8,0,0,7,5,9,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104924 : Forces 13 101 11 [1,2,0,8,0,0,7,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step170512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170513⟩, True.intro⟩, step170514⟩, step170515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53968 : Forces 13 101 10 [1,2,0,8,0,0,7,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104924
  decide +kernel

theorem step170517 : Forces 13 101 12 [1,2,0,8,0,0,7,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step170518 : Forces 13 101 12 [1,2,11,8,0,0,7,5,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step170519 : Forces 13 101 12 [1,2,0,8,11,0,7,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step350868 : Forces 13 101 14 [1,2,0,8,0,11,7,5,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350869 : Forces 13 101 14 [1,2,13,8,0,11,7,5,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step404797 : Forces 13 101 15 [1,2,0,8,13,11,7,5,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404798 : Forces 13 101 15 [1,2,14,8,13,11,7,5,0,9,6,4] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step404799 : Forces 13 101 15 [1,2,0,8,13,11,7,5,14,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step350870 : Forces 13 101 14 [1,2,0,8,13,11,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step404797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350871 : Forces 13 101 14 [1,2,0,8,0,11,7,5,13,9,6,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step258129 : Forces 13 101 13 [1,2,0,8,0,11,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step350868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350869⟩, True.intro⟩, step350870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170520 : Forces 13 101 12 [1,2,0,8,0,11,7,5,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step258129
  decide +kernel

theorem step170521 : Forces 13 101 12 [1,2,0,8,0,0,7,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104925 : Forces 13 101 11 [1,2,0,8,0,0,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step170517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170518⟩, True.intro⟩, step170519⟩, step170520⟩, True.intro⟩, True.intro⟩, step170521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53969 : Forces 13 101 10 [1,2,0,8,0,0,7,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104925
  decide +kernel

theorem step24092 : Forces 13 101 9 [1,2,0,8,0,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53965⟩, True.intro⟩, step53966⟩, step53967⟩, True.intro⟩, True.intro⟩, step53968⟩, step53969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53970 : Forces 13 101 10 [1,2,0,0,8,0,7,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53971 : Forces 13 101 10 [1,2,9,0,8,0,7,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170522 : Forces 13 101 12 [1,2,0,9,8,0,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170523 : Forces 13 101 12 [1,2,11,9,8,0,7,5,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step350872 : Forces 13 101 14 [1,2,0,9,8,11,7,5,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350873 : Forces 13 101 14 [1,2,13,9,8,11,7,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step350874 : Forces 13 101 14 [1,2,0,9,8,11,7,5,13,0,6,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step350875 : Forces 13 101 14 [1,2,0,9,8,11,7,5,0,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step258130 : Forces 13 101 13 [1,2,0,9,8,11,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step350872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350874⟩, step350875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170524 : Forces 13 101 12 [1,2,0,9,8,11,7,5,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step258130
  decide +kernel

theorem step170525 : Forces 13 101 12 [1,2,0,9,8,0,7,5,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170526 : Forces 13 101 12 [1,2,0,9,8,0,7,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104926 : Forces 13 101 11 [1,2,0,9,8,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170523⟩, True.intro⟩, True.intro⟩, step170524⟩, True.intro⟩, True.intro⟩, step170525⟩, step170526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53972 : Forces 13 101 10 [1,2,0,9,8,0,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104926
  decide +kernel

theorem step170527 : Forces 13 101 12 [1,2,0,0,8,9,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step170528 : Forces 13 101 12 [1,2,11,0,8,9,7,5,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step350876 : Forces 13 101 14 [1,2,0,11,8,9,7,5,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350877 : Forces 13 101 14 [1,2,13,11,8,9,7,5,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step350878 : Forces 13 101 14 [1,2,0,11,8,9,7,5,13,0,6,4] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step350879 : Forces 13 101 14 [1,2,0,11,8,9,7,5,0,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step258131 : Forces 13 101 13 [1,2,0,11,8,9,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step350876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350878⟩, step350879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170529 : Forces 13 101 12 [1,2,0,11,8,9,7,5,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step258131
  decide +kernel

theorem step170530 : Forces 13 101 12 [1,2,0,0,8,9,7,5,11,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170531 : Forces 13 101 12 [1,2,0,0,8,9,7,5,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104927 : Forces 13 101 11 [1,2,0,0,8,9,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170528⟩, step170529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170530⟩, step170531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53973 : Forces 13 101 10 [1,2,0,0,8,9,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104927
  decide +kernel

theorem step53974 : Forces 13 101 10 [1,2,0,0,8,0,7,5,9,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step170532 : Forces 13 101 12 [1,2,0,0,8,0,7,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step170533 : Forces 13 101 12 [1,2,11,0,8,0,7,5,0,9,6,4] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831468a41852082902),(715,p 0x1294863182108),(2857,p 0x63182108),(714,p 0x318c)] ?_
  decide +kernel

theorem step170534 : Forces 13 101 12 [1,2,0,11,8,0,7,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step170535 : Forces 13 101 12 [1,2,0,0,8,11,7,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step170536 : Forces 13 101 12 [1,2,0,0,8,0,7,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104928 : Forces 13 101 11 [1,2,0,0,8,0,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step170532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170533⟩, step170534⟩, True.intro⟩, step170535⟩, True.intro⟩, True.intro⟩, step170536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53975 : Forces 13 101 10 [1,2,0,0,8,0,7,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104928
  decide +kernel

theorem step24093 : Forces 13 101 9 [1,2,0,0,8,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53971⟩, step53972⟩, True.intro⟩, step53973⟩, True.intro⟩, True.intro⟩, step53974⟩, step53975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53976 : Forces 13 101 10 [1,2,0,0,0,8,7,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step53977 : Forces 13 101 10 [1,2,9,0,0,8,7,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170537 : Forces 13 101 12 [1,2,0,9,0,8,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170538 : Forces 13 101 12 [1,2,11,9,0,8,7,5,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step170539 : Forces 13 101 12 [1,2,0,9,11,8,7,5,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step350880 : Forces 13 101 14 [1,2,0,9,0,8,7,5,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350881 : Forces 13 101 14 [1,2,13,9,0,8,7,5,11,0,6,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step404800 : Forces 13 101 15 [1,2,0,9,13,8,7,5,11,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404801 : Forces 13 101 15 [1,2,14,9,13,8,7,5,11,0,6,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step404802 : Forces 13 101 15 [1,2,0,9,13,8,7,5,11,14,6,4] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step350882 : Forces 13 101 14 [1,2,0,9,13,8,7,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step404800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350883 : Forces 13 101 14 [1,2,0,9,0,8,7,5,11,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258132 : Forces 13 101 13 [1,2,0,9,0,8,7,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step350880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350881⟩, True.intro⟩, step350882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170540 : Forces 13 101 12 [1,2,0,9,0,8,7,5,11,0,6,4] [] Required := by
  refine advance 6 8 ?_ step258132
  decide +kernel

theorem step350884 : Forces 13 101 14 [1,2,0,9,0,8,7,5,0,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350885 : Forces 13 101 14 [1,2,13,9,0,8,7,5,0,11,6,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step350886 : Forces 13 101 14 [1,2,0,9,13,8,7,5,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step350887 : Forces 13 101 14 [1,2,0,9,0,8,7,5,13,11,6,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258133 : Forces 13 101 13 [1,2,0,9,0,8,7,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step350884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350885⟩, True.intro⟩, step350886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170541 : Forces 13 101 12 [1,2,0,9,0,8,7,5,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step258133
  decide +kernel

theorem step104929 : Forces 13 101 11 [1,2,0,9,0,8,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170538⟩, True.intro⟩, step170539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170540⟩, step170541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53978 : Forces 13 101 10 [1,2,0,9,0,8,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104929
  decide +kernel

theorem step170542 : Forces 13 101 12 [1,2,0,0,9,8,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step170543 : Forces 13 101 12 [1,2,11,0,9,8,7,5,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step170544 : Forces 13 101 12 [1,2,0,11,9,8,7,5,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step170545 : Forces 13 101 12 [1,2,0,0,9,8,7,5,11,0,6,4] [] Required := by
  refine priced 10002 [(556,p 0x64c5246290314714a31134618830c2),(277,p 0x19314916a40d24418820c2),(556,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170546 : Forces 13 101 12 [1,2,0,0,9,8,7,5,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104930 : Forces 13 101 11 [1,2,0,0,9,8,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170543⟩, step170544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170545⟩, step170546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53979 : Forces 13 101 10 [1,2,0,0,9,8,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104930
  decide +kernel

theorem step53980 : Forces 13 101 10 [1,2,0,0,0,8,7,5,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step53981 : Forces 13 101 10 [1,2,0,0,0,8,7,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step24094 : Forces 13 101 9 [1,2,0,0,0,8,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53977⟩, step53978⟩, step53979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53980⟩, step53981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53982 : Forces 13 101 10 [1,2,0,0,0,0,7,5,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step53983 : Forces 13 101 10 [1,2,9,0,0,0,7,5,8,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170547 : Forces 13 101 12 [1,2,0,9,0,0,7,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170548 : Forces 13 101 12 [1,2,11,9,0,0,7,5,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step170549 : Forces 13 101 12 [1,2,0,9,11,0,7,5,8,0,6,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step404803 : Forces 13 101 15 [1,2,0,9,0,11,7,5,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step404804 : Forces 13 101 15 [1,2,14,9,0,11,7,5,8,0,6,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step404805 : Forces 13 101 15 [1,2,0,9,14,11,7,5,8,0,6,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step404806 : Forces 13 101 15 [1,2,0,9,0,11,7,5,8,14,6,4] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step350888 : Forces 13 101 14 [1,2,0,9,0,11,7,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step404803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404804⟩, True.intro⟩, step404805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258134 : Forces 13 101 13 [1,2,0,9,0,11,7,5,8,0,6,4] [] Required := by
  refine advance 7 9 ?_ step350888
  decide +kernel

theorem step170550 : Forces 13 101 12 [1,2,0,9,0,11,7,5,8,0,6,4] [] Required := by
  refine advance 6 8 ?_ step258134
  decide +kernel

theorem step170551 : Forces 13 101 12 [1,2,0,9,0,0,7,5,8,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104931 : Forces 13 101 11 [1,2,0,9,0,0,7,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step170547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170548⟩, True.intro⟩, step170549⟩, step170550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53984 : Forces 13 101 10 [1,2,0,9,0,0,7,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104931
  decide +kernel

theorem step53985 : Forces 13 101 10 [1,2,0,0,9,0,7,5,8,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step53986 : Forces 13 101 10 [1,2,0,0,0,9,7,5,8,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0xc98a48b520528e44d24418820c2),(1429,p 0x52942c91c318818c2),(2857,p 0x162108)] ?_
  decide +kernel

theorem step53987 : Forces 13 101 10 [1,2,0,0,0,0,7,5,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step24095 : Forces 13 101 9 [1,2,0,0,0,0,7,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step53982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53983⟩, step53984⟩, step53985⟩, step53986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53988 : Forces 13 101 10 [1,2,0,0,0,0,7,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step53989 : Forces 13 101 10 [1,2,9,0,0,0,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170552 : Forces 13 101 12 [1,2,0,9,0,0,7,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step170553 : Forces 13 101 12 [1,2,11,9,0,0,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350889 : Forces 13 101 14 [1,2,0,9,11,0,7,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350890 : Forces 13 101 14 [1,2,13,9,11,0,7,5,0,8,6,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step350891 : Forces 13 101 14 [1,2,0,9,11,13,7,5,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step350892 : Forces 13 101 14 [1,2,0,9,11,0,7,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step258135 : Forces 13 101 13 [1,2,0,9,11,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step350889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350890⟩, True.intro⟩, True.intro⟩, step350891⟩, True.intro⟩, True.intro⟩, step350892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170554 : Forces 13 101 12 [1,2,0,9,11,0,7,5,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step258135
  decide +kernel

theorem step170555 : Forces 13 101 12 [1,2,0,9,0,11,7,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step170556 : Forces 13 101 12 [1,2,0,9,0,0,7,5,11,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104932 : Forces 13 101 11 [1,2,0,9,0,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170553⟩, True.intro⟩, step170554⟩, step170555⟩, True.intro⟩, True.intro⟩, step170556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53990 : Forces 13 101 10 [1,2,0,9,0,0,7,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104932
  decide +kernel

theorem step170557 : Forces 13 101 12 [1,2,0,0,9,0,7,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step170558 : Forces 13 101 12 [1,2,11,0,9,0,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350893 : Forces 13 101 14 [1,2,0,11,9,0,7,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350894 : Forces 13 101 14 [1,2,13,11,9,0,7,5,0,8,6,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step350895 : Forces 13 101 14 [1,2,0,11,9,13,7,5,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step350896 : Forces 13 101 14 [1,2,0,11,9,0,7,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step258136 : Forces 13 101 13 [1,2,0,11,9,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step350893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350894⟩, True.intro⟩, True.intro⟩, step350895⟩, True.intro⟩, True.intro⟩, step350896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170559 : Forces 13 101 12 [1,2,0,11,9,0,7,5,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step258136
  decide +kernel

theorem step170560 : Forces 13 101 12 [1,2,0,0,9,11,7,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step170561 : Forces 13 101 12 [1,2,0,0,9,0,7,5,11,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104933 : Forces 13 101 11 [1,2,0,0,9,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170558⟩, step170559⟩, True.intro⟩, step170560⟩, True.intro⟩, True.intro⟩, step170561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53991 : Forces 13 101 10 [1,2,0,0,9,0,7,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104933
  decide +kernel

theorem step170562 : Forces 13 101 12 [1,2,0,0,0,9,7,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step170563 : Forces 13 101 12 [1,2,11,0,0,9,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350897 : Forces 13 101 14 [1,2,0,11,0,9,7,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350898 : Forces 13 101 14 [1,2,13,11,0,9,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step432602 : Forces 13 101 16 [1,2,0,11,13,9,7,5,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432603 : Forces 13 101 16 [1,2,15,11,13,9,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432604 : Forces 13 101 16 [1,2,0,11,13,9,7,5,15,8,6,4] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step404807 : Forces 13 101 15 [1,2,0,11,13,9,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step432602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350899 : Forces 13 101 14 [1,2,0,11,13,9,7,5,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404807
  decide +kernel

theorem step350900 : Forces 13 101 14 [1,2,0,11,0,9,7,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step258137 : Forces 13 101 13 [1,2,0,11,0,9,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step350897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350898⟩, True.intro⟩, step350899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170564 : Forces 13 101 12 [1,2,0,11,0,9,7,5,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step258137
  decide +kernel

theorem step170565 : Forces 13 101 12 [1,2,0,0,11,9,7,5,0,8,6,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step170566 : Forces 13 101 12 [1,2,0,0,0,9,7,5,11,8,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step104934 : Forces 13 101 11 [1,2,0,0,0,9,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170563⟩, step170564⟩, step170565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53992 : Forces 13 101 10 [1,2,0,0,0,9,7,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104934
  decide +kernel

theorem step53993 : Forces 13 101 10 [1,2,0,0,0,0,7,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step24096 : Forces 13 101 9 [1,2,0,0,0,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step53988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53989⟩, step53990⟩, step53991⟩, step53992⟩, True.intro⟩, True.intro⟩, step53993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10938 : Forces 13 101 8 [1,2,0,0,0,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step24090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24091⟩, step24092⟩, step24093⟩, step24094⟩, True.intro⟩, True.intro⟩, step24095⟩, step24096⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
