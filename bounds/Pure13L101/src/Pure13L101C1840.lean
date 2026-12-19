import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45501 : Forces 13 101 9 [2,1,0,0,0,0,6,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step45502 : Forces 13 101 9 [2,1,8,0,0,0,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157063 : Forces 13 101 11 [2,1,0,8,0,0,6,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157064 : Forces 13 101 11 [2,1,10,8,0,0,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239395 : Forces 13 101 12 [2,1,0,8,10,0,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239396 : Forces 13 101 12 [2,1,11,8,10,0,6,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step334848 : Forces 13 101 13 [2,1,0,8,10,11,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334849 : Forces 13 101 13 [2,1,12,8,10,11,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429374 : Forces 13 101 15 [2,1,0,8,10,11,6,7,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429375 : Forces 13 101 15 [2,1,14,8,10,11,6,7,12,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step429376 : Forces 13 101 15 [2,1,0,8,10,11,6,7,12,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step396738 : Forces 13 101 14 [2,1,0,8,10,11,6,7,12,0,5,4] [] Required := by
  refine splitGap ?_ step429374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334850 : Forces 13 101 13 [2,1,0,8,10,11,6,7,12,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396738
  decide +kernel

theorem step334851 : Forces 13 101 13 [2,1,0,8,10,11,6,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239397 : Forces 13 101 12 [2,1,0,8,10,11,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step334848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334850⟩, step334851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239398 : Forces 13 101 12 [2,1,0,8,10,0,6,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334852 : Forces 13 101 13 [2,1,0,8,10,0,6,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334853 : Forces 13 101 13 [2,1,12,8,10,0,6,7,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step334854 : Forces 13 101 13 [2,1,0,8,10,12,6,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step334855 : Forces 13 101 13 [2,1,0,8,10,0,6,7,12,11,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239399 : Forces 13 101 12 [2,1,0,8,10,0,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step334852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334853⟩, True.intro⟩, True.intro⟩, step334854⟩, True.intro⟩, True.intro⟩, step334855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157065 : Forces 13 101 11 [2,1,0,8,10,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239396⟩, True.intro⟩, True.intro⟩, step239397⟩, True.intro⟩, True.intro⟩, step239398⟩, step239399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239400 : Forces 13 101 12 [2,1,0,8,0,10,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239401 : Forces 13 101 12 [2,1,11,8,0,10,6,7,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step334856 : Forces 13 101 13 [2,1,0,8,11,10,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334857 : Forces 13 101 13 [2,1,12,8,11,10,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step334858 : Forces 13 101 13 [2,1,0,8,11,10,6,7,12,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334859 : Forces 13 101 13 [2,1,0,8,11,10,6,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239402 : Forces 13 101 12 [2,1,0,8,11,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step334856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334858⟩, step334859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334860 : Forces 13 101 13 [2,1,0,8,0,10,6,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334861 : Forces 13 101 13 [2,1,12,8,0,10,6,7,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429377 : Forces 13 101 15 [2,1,0,8,12,10,6,7,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429378 : Forces 13 101 15 [2,1,14,8,12,10,6,7,11,0,5,4] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step429379 : Forces 13 101 15 [2,1,0,8,12,10,6,7,11,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step396739 : Forces 13 101 14 [2,1,0,8,12,10,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step429377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334862 : Forces 13 101 13 [2,1,0,8,12,10,6,7,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396739
  decide +kernel

theorem step334863 : Forces 13 101 13 [2,1,0,8,0,10,6,7,11,12,5,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step239403 : Forces 13 101 12 [2,1,0,8,0,10,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step334860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334861⟩, True.intro⟩, step334862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239404 : Forces 13 101 12 [2,1,0,8,0,10,6,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157066 : Forces 13 101 11 [2,1,0,8,0,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239401⟩, True.intro⟩, step239402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239403⟩, step239404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239405 : Forces 13 101 12 [2,1,0,8,0,0,6,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239406 : Forces 13 101 12 [2,1,11,8,0,0,6,7,10,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step334864 : Forces 13 101 13 [2,1,0,8,11,0,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334865 : Forces 13 101 13 [2,1,12,8,11,0,6,7,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step334866 : Forces 13 101 13 [2,1,0,8,11,12,6,7,10,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step334867 : Forces 13 101 13 [2,1,0,8,11,0,6,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239407 : Forces 13 101 12 [2,1,0,8,11,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step334864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334865⟩, True.intro⟩, True.intro⟩, step334866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239408 : Forces 13 101 12 [2,1,0,8,0,11,6,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step239409 : Forces 13 101 12 [2,1,0,8,0,0,6,7,10,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157067 : Forces 13 101 11 [2,1,0,8,0,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step239405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239406⟩, True.intro⟩, step239407⟩, step239408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239410 : Forces 13 101 12 [2,1,0,8,0,0,6,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239411 : Forces 13 101 12 [2,1,11,8,0,0,6,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step239412 : Forces 13 101 12 [2,1,0,8,11,0,6,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334868 : Forces 13 101 13 [2,1,0,8,0,11,6,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334869 : Forces 13 101 13 [2,1,12,8,0,11,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step429380 : Forces 13 101 15 [2,1,0,8,12,11,6,7,0,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429381 : Forces 13 101 15 [2,1,14,8,12,11,6,7,0,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429382 : Forces 13 101 15 [2,1,0,8,12,11,6,7,14,10,5,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step396740 : Forces 13 101 14 [2,1,0,8,12,11,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step429380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334870 : Forces 13 101 13 [2,1,0,8,12,11,6,7,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step396740
  decide +kernel

theorem step334871 : Forces 13 101 13 [2,1,0,8,0,11,6,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step239413 : Forces 13 101 12 [2,1,0,8,0,11,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step334868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334869⟩, True.intro⟩, step334870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239414 : Forces 13 101 12 [2,1,0,8,0,0,6,7,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157068 : Forces 13 101 11 [2,1,0,8,0,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step239410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239411⟩, True.intro⟩, step239412⟩, step239413⟩, True.intro⟩, True.intro⟩, step239414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93693 : Forces 13 101 10 [2,1,0,8,0,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step157063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157064⟩, True.intro⟩, step157065⟩, step157066⟩, True.intro⟩, True.intro⟩, step157067⟩, step157068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45503 : Forces 13 101 9 [2,1,0,8,0,0,6,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93693
  decide +kernel

theorem step157069 : Forces 13 101 11 [2,1,0,0,8,0,6,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157070 : Forces 13 101 11 [2,1,10,0,8,0,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239415 : Forces 13 101 12 [2,1,0,10,8,0,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239416 : Forces 13 101 12 [2,1,11,10,8,0,6,7,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step334872 : Forces 13 101 13 [2,1,0,10,8,11,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334873 : Forces 13 101 13 [2,1,12,10,8,11,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step334874 : Forces 13 101 13 [2,1,0,10,8,11,6,7,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step334875 : Forces 13 101 13 [2,1,0,10,8,11,6,7,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239417 : Forces 13 101 12 [2,1,0,10,8,11,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step334872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334874⟩, step334875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239418 : Forces 13 101 12 [2,1,0,10,8,0,6,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334876 : Forces 13 101 13 [2,1,0,10,8,0,6,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334877 : Forces 13 101 13 [2,1,12,10,8,0,6,7,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step334878 : Forces 13 101 13 [2,1,0,10,8,12,6,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step334879 : Forces 13 101 13 [2,1,0,10,8,0,6,7,12,11,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239419 : Forces 13 101 12 [2,1,0,10,8,0,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step334876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334877⟩, True.intro⟩, True.intro⟩, step334878⟩, True.intro⟩, True.intro⟩, step334879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157071 : Forces 13 101 11 [2,1,0,10,8,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239416⟩, True.intro⟩, True.intro⟩, step239417⟩, True.intro⟩, True.intro⟩, step239418⟩, step239419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239420 : Forces 13 101 12 [2,1,0,0,8,10,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239421 : Forces 13 101 12 [2,1,11,0,8,10,6,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step334880 : Forces 13 101 13 [2,1,0,11,8,10,6,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334881 : Forces 13 101 13 [2,1,12,11,8,10,6,7,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step334882 : Forces 13 101 13 [2,1,0,11,8,10,6,7,12,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step429383 : Forces 13 101 15 [2,1,0,11,8,10,6,7,0,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429384 : Forces 13 101 15 [2,1,14,11,8,10,6,7,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429385 : Forces 13 101 15 [2,1,0,11,8,10,6,7,14,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step396741 : Forces 13 101 14 [2,1,0,11,8,10,6,7,0,12,5,4] [] Required := by
  refine splitGap ?_ step429383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334883 : Forces 13 101 13 [2,1,0,11,8,10,6,7,0,12,5,4] [] Required := by
  refine advance 6 8 ?_ step396741
  decide +kernel

theorem step239422 : Forces 13 101 12 [2,1,0,11,8,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step334880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334882⟩, step334883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239423 : Forces 13 101 12 [2,1,0,0,8,10,6,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239424 : Forces 13 101 12 [2,1,0,0,8,10,6,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157072 : Forces 13 101 11 [2,1,0,0,8,10,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239421⟩, step239422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239423⟩, step239424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239425 : Forces 13 101 12 [2,1,0,0,8,0,6,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step239426 : Forces 13 101 12 [2,1,11,0,8,0,6,7,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step334884 : Forces 13 101 13 [2,1,0,11,8,0,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334885 : Forces 13 101 13 [2,1,12,11,8,0,6,7,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step334886 : Forces 13 101 13 [2,1,0,11,8,12,6,7,10,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step334887 : Forces 13 101 13 [2,1,0,11,8,0,6,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239427 : Forces 13 101 12 [2,1,0,11,8,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step334884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334885⟩, True.intro⟩, True.intro⟩, step334886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239428 : Forces 13 101 12 [2,1,0,0,8,11,6,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step239429 : Forces 13 101 12 [2,1,0,0,8,0,6,7,10,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157073 : Forces 13 101 11 [2,1,0,0,8,0,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step239425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239426⟩, step239427⟩, True.intro⟩, step239428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239430 : Forces 13 101 12 [2,1,0,0,8,0,6,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239431 : Forces 13 101 12 [2,1,11,0,8,0,6,7,0,10,5,4] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step239432 : Forces 13 101 12 [2,1,0,11,8,0,6,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step239433 : Forces 13 101 12 [2,1,0,0,8,11,6,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step239434 : Forces 13 101 12 [2,1,0,0,8,0,6,7,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157074 : Forces 13 101 11 [2,1,0,0,8,0,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step239430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239431⟩, step239432⟩, True.intro⟩, step239433⟩, True.intro⟩, True.intro⟩, step239434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93694 : Forces 13 101 10 [2,1,0,0,8,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step157069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157070⟩, step157071⟩, True.intro⟩, step157072⟩, True.intro⟩, True.intro⟩, step157073⟩, step157074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45504 : Forces 13 101 9 [2,1,0,0,8,0,6,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93694
  decide +kernel

theorem step157075 : Forces 13 101 11 [2,1,0,0,0,8,6,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157076 : Forces 13 101 11 [2,1,10,0,0,8,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239435 : Forces 13 101 12 [2,1,0,10,0,8,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239436 : Forces 13 101 12 [2,1,11,10,0,8,6,7,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step239437 : Forces 13 101 12 [2,1,0,10,11,8,6,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step334888 : Forces 13 101 13 [2,1,0,10,0,8,6,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334889 : Forces 13 101 13 [2,1,12,10,0,8,6,7,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step443349 : Forces 13 101 16 [2,1,0,10,12,8,6,7,11,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443350 : Forces 13 101 16 [2,1,15,10,12,8,6,7,11,0,5,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step443351 : Forces 13 101 16 [2,1,0,10,12,8,6,7,11,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step429386 : Forces 13 101 15 [2,1,0,10,12,8,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step443349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396742 : Forces 13 101 14 [2,1,0,10,12,8,6,7,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step429386
  decide +kernel

theorem step334890 : Forces 13 101 13 [2,1,0,10,12,8,6,7,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396742
  decide +kernel

theorem step334891 : Forces 13 101 13 [2,1,0,10,0,8,6,7,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239438 : Forces 13 101 12 [2,1,0,10,0,8,6,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step334888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334889⟩, True.intro⟩, step334890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334892 : Forces 13 101 13 [2,1,0,10,0,8,6,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334893 : Forces 13 101 13 [2,1,12,10,0,8,6,7,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step334894 : Forces 13 101 13 [2,1,0,10,12,8,6,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step334895 : Forces 13 101 13 [2,1,0,10,0,8,6,7,12,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step239439 : Forces 13 101 12 [2,1,0,10,0,8,6,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step334892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334893⟩, True.intro⟩, step334894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157077 : Forces 13 101 11 [2,1,0,10,0,8,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239436⟩, True.intro⟩, step239437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239438⟩, step239439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239440 : Forces 13 101 12 [2,1,0,0,10,8,6,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239441 : Forces 13 101 12 [2,1,11,0,10,8,6,7,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step239442 : Forces 13 101 12 [2,1,0,11,10,8,6,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step239443 : Forces 13 101 12 [2,1,0,0,10,8,6,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239444 : Forces 13 101 12 [2,1,0,0,10,8,6,7,0,11,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step157078 : Forces 13 101 11 [2,1,0,0,10,8,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239441⟩, step239442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239443⟩, step239444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239445 : Forces 13 101 12 [2,1,0,0,0,8,6,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239446 : Forces 13 101 12 [2,1,11,0,0,8,6,7,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334896 : Forces 13 101 13 [2,1,0,11,0,8,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334897 : Forces 13 101 13 [2,1,12,11,0,8,6,7,10,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step334898 : Forces 13 101 13 [2,1,0,11,12,8,6,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step334899 : Forces 13 101 13 [2,1,0,11,0,8,6,7,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239447 : Forces 13 101 12 [2,1,0,11,0,8,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step334896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334897⟩, True.intro⟩, step334898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334900 : Forces 13 101 13 [2,1,0,0,11,8,6,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334901 : Forces 13 101 13 [2,1,12,0,11,8,6,7,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step334902 : Forces 13 101 13 [2,1,0,12,11,8,6,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step334903 : Forces 13 101 13 [2,1,0,0,11,8,6,7,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239448 : Forces 13 101 12 [2,1,0,0,11,8,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step334900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334901⟩, step334902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239449 : Forces 13 101 12 [2,1,0,0,0,8,6,7,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step157079 : Forces 13 101 11 [2,1,0,0,0,8,6,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step239445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239446⟩, step239447⟩, step239448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239450 : Forces 13 101 12 [2,1,0,0,0,8,6,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step239451 : Forces 13 101 12 [2,1,11,0,0,8,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334904 : Forces 13 101 13 [2,1,0,11,0,8,6,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334905 : Forces 13 101 13 [2,1,12,11,0,8,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step448933 : Forces 13 101 17 [2,1,0,11,12,8,6,7,0,10,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448934 : Forces 13 101 17 [2,1,16,11,12,8,6,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step448935 : Forces 13 101 17 [2,1,0,11,12,8,6,7,16,10,5,4] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step443352 : Forces 13 101 16 [2,1,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step448933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429387 : Forces 13 101 15 [2,1,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine advance 9 11 ?_ step443352
  decide +kernel

theorem step396743 : Forces 13 101 14 [2,1,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine advance 5 7 ?_ step429387
  decide +kernel

theorem step334906 : Forces 13 101 13 [2,1,0,11,12,8,6,7,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step396743
  decide +kernel

theorem step334907 : Forces 13 101 13 [2,1,0,11,0,8,6,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step239452 : Forces 13 101 12 [2,1,0,11,0,8,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step334904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334905⟩, True.intro⟩, step334906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239453 : Forces 13 101 12 [2,1,0,0,11,8,6,7,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step239454 : Forces 13 101 12 [2,1,0,0,0,8,6,7,11,10,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step157080 : Forces 13 101 11 [2,1,0,0,0,8,6,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step239450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239451⟩, step239452⟩, step239453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93695 : Forces 13 101 10 [2,1,0,0,0,8,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step157075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157076⟩, step157077⟩, step157078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157079⟩, step157080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45505 : Forces 13 101 9 [2,1,0,0,0,8,6,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93695
  decide +kernel

theorem step157081 : Forces 13 101 11 [2,1,0,0,0,0,6,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157082 : Forces 13 101 11 [2,1,10,0,0,0,6,7,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step239455 : Forces 13 101 12 [2,1,0,10,0,0,6,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239456 : Forces 13 101 12 [2,1,11,10,0,0,6,7,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step239457 : Forces 13 101 12 [2,1,0,10,11,0,6,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step334908 : Forces 13 101 13 [2,1,0,10,0,11,6,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334909 : Forces 13 101 13 [2,1,12,10,0,11,6,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step429388 : Forces 13 101 15 [2,1,0,10,12,11,6,7,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429389 : Forces 13 101 15 [2,1,14,10,12,11,6,7,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step429390 : Forces 13 101 15 [2,1,0,10,12,11,6,7,8,14,5,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step396744 : Forces 13 101 14 [2,1,0,10,12,11,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step429388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334910 : Forces 13 101 13 [2,1,0,10,12,11,6,7,8,0,5,4] [] Required := by
  refine advance 6 8 ?_ step396744
  decide +kernel

theorem step334911 : Forces 13 101 13 [2,1,0,10,0,11,6,7,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239458 : Forces 13 101 12 [2,1,0,10,0,11,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334909⟩, True.intro⟩, step334910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239459 : Forces 13 101 12 [2,1,0,10,0,0,6,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157083 : Forces 13 101 11 [2,1,0,10,0,0,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step239455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239456⟩, True.intro⟩, step239457⟩, step239458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239460 : Forces 13 101 12 [2,1,0,0,10,0,6,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step239461 : Forces 13 101 12 [2,1,11,0,10,0,6,7,8,0,5,4] [] Required := by
  refine priced 2 [(1,p 0x16a5063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step239462 : Forces 13 101 12 [2,1,0,11,10,0,6,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step239463 : Forces 13 101 12 [2,1,0,0,10,11,6,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step239464 : Forces 13 101 12 [2,1,0,0,10,0,6,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157084 : Forces 13 101 11 [2,1,0,0,10,0,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step239460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239461⟩, step239462⟩, True.intro⟩, step239463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239465 : Forces 13 101 12 [2,1,0,0,0,10,6,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239466 : Forces 13 101 12 [2,1,11,0,0,10,6,7,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step334912 : Forces 13 101 13 [2,1,0,11,0,10,6,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334913 : Forces 13 101 13 [2,1,12,11,0,10,6,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334914 : Forces 13 101 13 [2,1,0,11,12,10,6,7,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step334915 : Forces 13 101 13 [2,1,0,11,0,10,6,7,8,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239467 : Forces 13 101 12 [2,1,0,11,0,10,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334913⟩, True.intro⟩, step334914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239468 : Forces 13 101 12 [2,1,0,0,11,10,6,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step239469 : Forces 13 101 12 [2,1,0,0,0,10,6,7,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157085 : Forces 13 101 11 [2,1,0,0,0,10,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step239465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239466⟩, step239467⟩, step239468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157086 : Forces 13 101 11 [2,1,0,0,0,0,6,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93696 : Forces 13 101 10 [2,1,0,0,0,0,6,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step157081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157082⟩, step157083⟩, step157084⟩, step157085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45506 : Forces 13 101 9 [2,1,0,0,0,0,6,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93696
  decide +kernel

theorem step45507 : Forces 13 101 9 [2,1,0,0,0,0,6,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step20061 : Forces 13 101 8 [2,1,0,0,0,0,6,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step45501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45502⟩, step45503⟩, step45504⟩, step45505⟩, True.intro⟩, True.intro⟩, step45506⟩, step45507⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
