import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97046 : Forces 13 101 10 [3,1,0,0,0,0,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step97047 : Forces 13 101 10 [3,1,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x32a92940949c89a58841842082102),(1428,p 0x174c94a07962108),(1429,p 0x5494a46962108),(2857,p 0x294a)] ?_
  decide +kernel

theorem step162600 : Forces 13 101 11 [3,1,0,9,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162601 : Forces 13 101 11 [3,1,10,9,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248758 : Forces 13 101 12 [3,1,0,9,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248759 : Forces 13 101 12 [3,1,11,9,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4318c)] ?_
  decide +kernel

theorem step248760 : Forces 13 101 12 [3,1,0,9,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step345751 : Forces 13 101 13 [3,1,0,9,10,0,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345752 : Forces 13 101 13 [3,1,12,9,10,0,8,6,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402328 : Forces 13 101 14 [3,1,0,9,10,12,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402329 : Forces 13 101 14 [3,1,13,9,10,12,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402330 : Forces 13 101 14 [3,1,0,9,10,12,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345753 : Forces 13 101 13 [3,1,0,9,10,12,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345754 : Forces 13 101 13 [3,1,0,9,10,0,8,6,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248761 : Forces 13 101 12 [3,1,0,9,10,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345752⟩, True.intro⟩, True.intro⟩, step345753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345755 : Forces 13 101 13 [3,1,0,9,10,0,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345756 : Forces 13 101 13 [3,1,12,9,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402331 : Forces 13 101 14 [3,1,0,9,10,12,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402332 : Forces 13 101 14 [3,1,13,9,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402333 : Forces 13 101 14 [3,1,0,9,10,12,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345757 : Forces 13 101 13 [3,1,0,9,10,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step402331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345758 : Forces 13 101 13 [3,1,0,9,10,0,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248762 : Forces 13 101 12 [3,1,0,9,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345756⟩, True.intro⟩, True.intro⟩, step345757⟩, True.intro⟩, True.intro⟩, step345758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162602 : Forces 13 101 11 [3,1,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248759⟩, True.intro⟩, True.intro⟩, step248760⟩, True.intro⟩, True.intro⟩, step248761⟩, step248762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248763 : Forces 13 101 12 [3,1,0,9,0,10,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248764 : Forces 13 101 12 [3,1,11,9,0,10,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step345759 : Forces 13 101 13 [3,1,0,9,11,10,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345760 : Forces 13 101 13 [3,1,12,9,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step345761 : Forces 13 101 13 [3,1,0,9,11,10,8,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step402334 : Forces 13 101 14 [3,1,0,9,11,10,8,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402335 : Forces 13 101 14 [3,1,13,9,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402336 : Forces 13 101 14 [3,1,0,9,11,10,8,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step345762 : Forces 13 101 13 [3,1,0,9,11,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step402334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248765 : Forces 13 101 12 [3,1,0,9,11,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345761⟩, step345762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345763 : Forces 13 101 13 [3,1,0,9,0,10,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345764 : Forces 13 101 13 [3,1,12,9,0,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402337 : Forces 13 101 14 [3,1,0,9,12,10,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402338 : Forces 13 101 14 [3,1,13,9,12,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402339 : Forces 13 101 14 [3,1,0,9,12,10,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step345765 : Forces 13 101 13 [3,1,0,9,12,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345766 : Forces 13 101 13 [3,1,0,9,0,10,8,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248766 : Forces 13 101 12 [3,1,0,9,0,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345764⟩, True.intro⟩, step345765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248767 : Forces 13 101 12 [3,1,0,9,0,10,8,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162603 : Forces 13 101 11 [3,1,0,9,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248764⟩, True.intro⟩, step248765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248766⟩, step248767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248768 : Forces 13 101 12 [3,1,0,9,0,0,8,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248769 : Forces 13 101 12 [3,1,11,9,0,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step345767 : Forces 13 101 13 [3,1,0,9,11,0,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345768 : Forces 13 101 13 [3,1,12,9,11,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345769 : Forces 13 101 13 [3,1,0,9,11,12,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345770 : Forces 13 101 13 [3,1,0,9,11,0,8,6,10,12,5,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step248770 : Forces 13 101 12 [3,1,0,9,11,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345768⟩, True.intro⟩, True.intro⟩, step345769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345771 : Forces 13 101 13 [3,1,0,9,0,11,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345772 : Forces 13 101 13 [3,1,12,9,0,11,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402340 : Forces 13 101 14 [3,1,0,9,12,11,8,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402341 : Forces 13 101 14 [3,1,13,9,12,11,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402342 : Forces 13 101 14 [3,1,0,9,12,11,8,6,10,13,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step345773 : Forces 13 101 13 [3,1,0,9,12,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345774 : Forces 13 101 13 [3,1,0,9,0,11,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248771 : Forces 13 101 12 [3,1,0,9,0,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345772⟩, True.intro⟩, step345773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248772 : Forces 13 101 12 [3,1,0,9,0,0,8,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162604 : Forces 13 101 11 [3,1,0,9,0,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248769⟩, True.intro⟩, step248770⟩, step248771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248773 : Forces 13 101 12 [3,1,0,9,0,0,8,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step248774 : Forces 13 101 12 [3,1,11,9,0,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345775 : Forces 13 101 13 [3,1,0,9,11,0,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345776 : Forces 13 101 13 [3,1,12,9,11,0,8,6,0,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a0418c),(1,p 0x4c94a0318c)] ?_
  decide +kernel

theorem step345777 : Forces 13 101 13 [3,1,0,9,11,12,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345778 : Forces 13 101 13 [3,1,0,9,11,0,8,6,12,10,5,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step248775 : Forces 13 101 12 [3,1,0,9,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step345775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345776⟩, True.intro⟩, True.intro⟩, step345777⟩, True.intro⟩, True.intro⟩, step345778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345779 : Forces 13 101 13 [3,1,0,9,0,11,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345780 : Forces 13 101 13 [3,1,12,9,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step402343 : Forces 13 101 14 [3,1,0,9,12,11,8,6,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402344 : Forces 13 101 14 [3,1,13,9,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402345 : Forces 13 101 14 [3,1,0,9,12,11,8,6,13,10,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step345781 : Forces 13 101 13 [3,1,0,9,12,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step402343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345782 : Forces 13 101 13 [3,1,0,9,0,11,8,6,12,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step248776 : Forces 13 101 12 [3,1,0,9,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step345779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345780⟩, True.intro⟩, step345781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248777 : Forces 13 101 12 [3,1,0,9,0,0,8,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162605 : Forces 13 101 11 [3,1,0,9,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step248773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248774⟩, True.intro⟩, step248775⟩, step248776⟩, True.intro⟩, True.intro⟩, step248777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97048 : Forces 13 101 10 [3,1,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162601⟩, True.intro⟩, step162602⟩, step162603⟩, True.intro⟩, True.intro⟩, step162604⟩, step162605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162606 : Forces 13 101 11 [3,1,0,0,9,0,8,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step162607 : Forces 13 101 11 [3,1,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248778 : Forces 13 101 12 [3,1,0,10,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248779 : Forces 13 101 12 [3,1,11,10,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4318c)] ?_
  decide +kernel

theorem step248780 : Forces 13 101 12 [3,1,0,10,9,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step345783 : Forces 13 101 13 [3,1,0,10,9,0,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step444140 : Forces 13 101 16 [3,1,12,10,9,0,8,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444141 : Forces 13 101 16 [3,1,12,10,9,15,8,6,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step444142 : Forces 13 101 16 [3,1,12,10,9,0,8,6,11,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431367 : Forces 13 101 15 [3,1,12,10,9,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step444140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402346 : Forces 13 101 14 [3,1,12,10,9,0,8,6,11,0,5,2] [] Required := by
  refine advance 6 8 ?_ step431367
  decide +kernel

theorem step345784 : Forces 13 101 13 [3,1,12,10,9,0,8,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402346
  decide +kernel

theorem step402347 : Forces 13 101 14 [3,1,0,10,9,12,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402348 : Forces 13 101 14 [3,1,13,10,9,12,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402349 : Forces 13 101 14 [3,1,0,10,9,12,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345785 : Forces 13 101 13 [3,1,0,10,9,12,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345786 : Forces 13 101 13 [3,1,0,10,9,0,8,6,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248781 : Forces 13 101 12 [3,1,0,10,9,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345784⟩, True.intro⟩, True.intro⟩, step345785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345787 : Forces 13 101 13 [3,1,0,10,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345788 : Forces 13 101 13 [3,1,12,10,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402350 : Forces 13 101 14 [3,1,0,10,9,12,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402351 : Forces 13 101 14 [3,1,13,10,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402352 : Forces 13 101 14 [3,1,0,10,9,12,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345789 : Forces 13 101 13 [3,1,0,10,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step402350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345790 : Forces 13 101 13 [3,1,0,10,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248782 : Forces 13 101 12 [3,1,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345788⟩, True.intro⟩, True.intro⟩, step345789⟩, True.intro⟩, True.intro⟩, step345790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162608 : Forces 13 101 11 [3,1,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248779⟩, True.intro⟩, True.intro⟩, step248780⟩, True.intro⟩, True.intro⟩, step248781⟩, step248782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248783 : Forces 13 101 12 [3,1,0,0,9,10,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248784 : Forces 13 101 12 [3,1,11,0,9,10,8,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step345791 : Forces 13 101 13 [3,1,0,11,9,10,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345792 : Forces 13 101 13 [3,1,12,11,9,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step345793 : Forces 13 101 13 [3,1,0,11,9,10,8,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step345794 : Forces 13 101 13 [3,1,0,11,9,10,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248785 : Forces 13 101 12 [3,1,0,11,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345793⟩, step345794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345795 : Forces 13 101 13 [3,1,0,0,9,10,8,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345796 : Forces 13 101 13 [3,1,12,0,9,10,8,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step402353 : Forces 13 101 14 [3,1,0,12,9,10,8,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402354 : Forces 13 101 14 [3,1,13,12,9,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402355 : Forces 13 101 14 [3,1,0,12,9,10,8,6,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step345797 : Forces 13 101 13 [3,1,0,12,9,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345798 : Forces 13 101 13 [3,1,0,0,9,10,8,6,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248786 : Forces 13 101 12 [3,1,0,0,9,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345796⟩, step345797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248787 : Forces 13 101 12 [3,1,0,0,9,10,8,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162609 : Forces 13 101 11 [3,1,0,0,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248784⟩, step248785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248786⟩, step248787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248788 : Forces 13 101 12 [3,1,0,0,9,0,8,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248789 : Forces 13 101 12 [3,1,11,0,9,0,8,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step345799 : Forces 13 101 13 [3,1,0,11,9,0,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345800 : Forces 13 101 13 [3,1,12,11,9,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345801 : Forces 13 101 13 [3,1,0,11,9,12,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345802 : Forces 13 101 13 [3,1,0,11,9,0,8,6,10,12,5,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step248790 : Forces 13 101 12 [3,1,0,11,9,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345800⟩, True.intro⟩, True.intro⟩, step345801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345803 : Forces 13 101 13 [3,1,0,0,9,11,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345804 : Forces 13 101 13 [3,1,12,0,9,11,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402356 : Forces 13 101 14 [3,1,0,12,9,11,8,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402357 : Forces 13 101 14 [3,1,13,12,9,11,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402358 : Forces 13 101 14 [3,1,0,12,9,11,8,6,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345805 : Forces 13 101 13 [3,1,0,12,9,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345806 : Forces 13 101 13 [3,1,0,0,9,11,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248791 : Forces 13 101 12 [3,1,0,0,9,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345804⟩, step345805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248792 : Forces 13 101 12 [3,1,0,0,9,0,8,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162610 : Forces 13 101 11 [3,1,0,0,9,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248789⟩, step248790⟩, True.intro⟩, step248791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248793 : Forces 13 101 12 [3,1,0,0,9,0,8,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step248794 : Forces 13 101 12 [3,1,11,0,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345807 : Forces 13 101 13 [3,1,0,11,9,0,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345808 : Forces 13 101 13 [3,1,12,11,9,0,8,6,0,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x1325281e318a),(1,p 0x4c94a0318c)] ?_
  decide +kernel

theorem step345809 : Forces 13 101 13 [3,1,0,11,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345810 : Forces 13 101 13 [3,1,0,11,9,0,8,6,12,10,5,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step248795 : Forces 13 101 12 [3,1,0,11,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step345807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345808⟩, True.intro⟩, True.intro⟩, step345809⟩, True.intro⟩, True.intro⟩, step345810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345811 : Forces 13 101 13 [3,1,0,0,9,11,8,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345812 : Forces 13 101 13 [3,1,12,0,9,11,8,6,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step402359 : Forces 13 101 14 [3,1,0,12,9,11,8,6,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402360 : Forces 13 101 14 [3,1,13,12,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402361 : Forces 13 101 14 [3,1,0,12,9,11,8,6,13,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step345813 : Forces 13 101 13 [3,1,0,12,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step402359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345814 : Forces 13 101 13 [3,1,0,0,9,11,8,6,12,10,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step248796 : Forces 13 101 12 [3,1,0,0,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step345811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345812⟩, step345813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248797 : Forces 13 101 12 [3,1,0,0,9,0,8,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162611 : Forces 13 101 11 [3,1,0,0,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step248793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248794⟩, step248795⟩, True.intro⟩, step248796⟩, True.intro⟩, True.intro⟩, step248797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97049 : Forces 13 101 10 [3,1,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162607⟩, step162608⟩, True.intro⟩, step162609⟩, True.intro⟩, True.intro⟩, step162610⟩, step162611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162612 : Forces 13 101 11 [3,1,0,0,0,9,8,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step162613 : Forces 13 101 11 [3,1,10,0,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248798 : Forces 13 101 12 [3,1,0,10,0,9,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248799 : Forces 13 101 12 [3,1,11,10,0,9,8,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step345815 : Forces 13 101 13 [3,1,0,10,11,9,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345816 : Forces 13 101 13 [3,1,12,10,11,9,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step402362 : Forces 13 101 14 [3,1,0,10,11,9,8,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402363 : Forces 13 101 14 [3,1,13,10,11,9,8,6,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402364 : Forces 13 101 14 [3,1,0,10,11,9,8,6,12,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345817 : Forces 13 101 13 [3,1,0,10,11,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step402362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345818 : Forces 13 101 13 [3,1,0,10,11,9,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248800 : Forces 13 101 12 [3,1,0,10,11,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345817⟩, step345818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248801 : Forces 13 101 12 [3,1,0,10,0,9,8,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step345819 : Forces 13 101 13 [3,1,0,10,0,9,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345820 : Forces 13 101 13 [3,1,12,10,0,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402365 : Forces 13 101 14 [3,1,0,10,12,9,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402366 : Forces 13 101 14 [3,1,13,10,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402367 : Forces 13 101 14 [3,1,0,10,12,9,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345821 : Forces 13 101 13 [3,1,0,10,12,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step402365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345822 : Forces 13 101 13 [3,1,0,10,0,9,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248802 : Forces 13 101 12 [3,1,0,10,0,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345820⟩, True.intro⟩, step345821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162614 : Forces 13 101 11 [3,1,0,10,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248799⟩, True.intro⟩, step248800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248801⟩, step248802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248803 : Forces 13 101 12 [3,1,0,0,10,9,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248804 : Forces 13 101 12 [3,1,11,0,10,9,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x32992940949c58841842082102),(2857,p 0x174c94a02108)] ?_
  decide +kernel

theorem step345823 : Forces 13 101 13 [3,1,0,11,10,9,8,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345824 : Forces 13 101 13 [3,1,12,11,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step402368 : Forces 13 101 14 [3,1,0,11,10,9,8,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402369 : Forces 13 101 14 [3,1,13,11,10,9,8,6,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402370 : Forces 13 101 14 [3,1,0,11,10,9,8,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345825 : Forces 13 101 13 [3,1,0,11,10,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step402368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345826 : Forces 13 101 13 [3,1,0,11,10,9,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248805 : Forces 13 101 12 [3,1,0,11,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345825⟩, step345826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248806 : Forces 13 101 12 [3,1,0,0,10,9,8,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step345827 : Forces 13 101 13 [3,1,0,0,10,9,8,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345828 : Forces 13 101 13 [3,1,12,0,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402371 : Forces 13 101 14 [3,1,0,12,10,9,8,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402372 : Forces 13 101 14 [3,1,13,12,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402373 : Forces 13 101 14 [3,1,0,12,10,9,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345829 : Forces 13 101 13 [3,1,0,12,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step402371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345830 : Forces 13 101 13 [3,1,0,0,10,9,8,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248807 : Forces 13 101 12 [3,1,0,0,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345828⟩, step345829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162615 : Forces 13 101 11 [3,1,0,0,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248804⟩, step248805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248806⟩, step248807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248808 : Forces 13 101 12 [3,1,0,0,0,9,8,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248809 : Forces 13 101 12 [3,1,11,0,0,9,8,6,10,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32629229481e58841842082102),(1,p 0x294a1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step345831 : Forces 13 101 13 [3,1,0,11,0,9,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345832 : Forces 13 101 13 [3,1,12,11,0,9,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345833 : Forces 13 101 13 [3,1,0,11,12,9,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step345834 : Forces 13 101 13 [3,1,0,11,0,9,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248810 : Forces 13 101 12 [3,1,0,11,0,9,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345832⟩, True.intro⟩, step345833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345835 : Forces 13 101 13 [3,1,0,0,11,9,8,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345836 : Forces 13 101 13 [3,1,12,0,11,9,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345837 : Forces 13 101 13 [3,1,0,12,11,9,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step345838 : Forces 13 101 13 [3,1,0,0,11,9,8,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248811 : Forces 13 101 12 [3,1,0,0,11,9,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345836⟩, step345837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248812 : Forces 13 101 12 [3,1,0,0,0,9,8,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162616 : Forces 13 101 11 [3,1,0,0,0,9,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248809⟩, step248810⟩, step248811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162617 : Forces 13 101 11 [3,1,0,0,0,9,8,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step97050 : Forces 13 101 10 [3,1,0,0,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162613⟩, step162614⟩, step162615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162616⟩, step162617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162618 : Forces 13 101 11 [3,1,0,0,0,0,8,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step162619 : Forces 13 101 11 [3,1,10,0,0,0,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248813 : Forces 13 101 12 [3,1,0,10,0,0,8,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248814 : Forces 13 101 12 [3,1,11,10,0,0,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345839 : Forces 13 101 13 [3,1,0,10,11,0,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345840 : Forces 13 101 13 [3,1,12,10,11,0,8,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step345841 : Forces 13 101 13 [3,1,0,10,11,12,8,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step345842 : Forces 13 101 13 [3,1,0,10,11,0,8,6,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step248815 : Forces 13 101 12 [3,1,0,10,11,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345840⟩, True.intro⟩, True.intro⟩, step345841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345843 : Forces 13 101 13 [3,1,0,10,0,11,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345844 : Forces 13 101 13 [3,1,12,10,0,11,8,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step345845 : Forces 13 101 13 [3,1,0,10,12,11,8,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step345846 : Forces 13 101 13 [3,1,0,10,0,11,8,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248816 : Forces 13 101 12 [3,1,0,10,0,11,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345844⟩, True.intro⟩, step345845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248817 : Forces 13 101 12 [3,1,0,10,0,0,8,6,9,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162620 : Forces 13 101 11 [3,1,0,10,0,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248814⟩, True.intro⟩, step248815⟩, step248816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248818 : Forces 13 101 12 [3,1,0,0,10,0,8,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248819 : Forces 13 101 12 [3,1,11,0,10,0,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345847 : Forces 13 101 13 [3,1,0,11,10,0,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345848 : Forces 13 101 13 [3,1,12,11,10,0,8,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step402374 : Forces 13 101 14 [3,1,0,11,10,12,8,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402375 : Forces 13 101 14 [3,1,13,11,10,12,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402376 : Forces 13 101 14 [3,1,0,11,10,12,8,6,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345849 : Forces 13 101 13 [3,1,0,11,10,12,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345850 : Forces 13 101 13 [3,1,0,11,10,0,8,6,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step248820 : Forces 13 101 12 [3,1,0,11,10,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345848⟩, True.intro⟩, True.intro⟩, step345849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345851 : Forces 13 101 13 [3,1,0,0,10,11,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345852 : Forces 13 101 13 [3,1,12,0,10,11,8,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step402377 : Forces 13 101 14 [3,1,0,12,10,11,8,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402378 : Forces 13 101 14 [3,1,13,12,10,11,8,6,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402379 : Forces 13 101 14 [3,1,0,12,10,11,8,6,9,13,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step345853 : Forces 13 101 13 [3,1,0,12,10,11,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345854 : Forces 13 101 13 [3,1,0,0,10,11,8,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248821 : Forces 13 101 12 [3,1,0,0,10,11,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345852⟩, step345853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248822 : Forces 13 101 12 [3,1,0,0,10,0,8,6,9,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162621 : Forces 13 101 11 [3,1,0,0,10,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248819⟩, step248820⟩, True.intro⟩, step248821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248823 : Forces 13 101 12 [3,1,0,0,0,10,8,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248824 : Forces 13 101 12 [3,1,11,0,0,10,8,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345855 : Forces 13 101 13 [3,1,0,11,0,10,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345856 : Forces 13 101 13 [3,1,12,11,0,10,8,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step345857 : Forces 13 101 13 [3,1,0,11,12,10,8,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345858 : Forces 13 101 13 [3,1,0,11,0,10,8,6,9,12,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step248825 : Forces 13 101 12 [3,1,0,11,0,10,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345856⟩, True.intro⟩, step345857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345859 : Forces 13 101 13 [3,1,0,0,11,10,8,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345860 : Forces 13 101 13 [3,1,12,0,11,10,8,6,9,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step345861 : Forces 13 101 13 [3,1,0,12,11,10,8,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345862 : Forces 13 101 13 [3,1,0,0,11,10,8,6,9,12,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step248826 : Forces 13 101 12 [3,1,0,0,11,10,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345860⟩, step345861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248827 : Forces 13 101 12 [3,1,0,0,0,10,8,6,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162622 : Forces 13 101 11 [3,1,0,0,0,10,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248824⟩, step248825⟩, step248826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162623 : Forces 13 101 11 [3,1,0,0,0,0,8,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step97051 : Forces 13 101 10 [3,1,0,0,0,0,8,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step162618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162619⟩, step162620⟩, step162621⟩, step162622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97052 : Forces 13 101 10 [3,1,0,0,0,0,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47228 : Forces 13 101 9 [3,1,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step97046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97047⟩, step97048⟩, step97049⟩, step97050⟩, True.intro⟩, True.intro⟩, step97051⟩, step97052⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
