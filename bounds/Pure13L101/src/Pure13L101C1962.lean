import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46800 : Forces 13 101 9 [3,1,0,0,0,0,6,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step46801 : Forces 13 101 9 [3,1,8,0,0,0,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160702 : Forces 13 101 11 [3,1,0,8,0,0,6,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160703 : Forces 13 101 11 [3,1,10,8,0,0,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step341327 : Forces 13 101 13 [3,1,0,8,10,0,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341328 : Forces 13 101 13 [3,1,12,8,10,0,6,5,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xca64a50252722318a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step341329 : Forces 13 101 13 [3,1,0,8,10,12,6,5,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step399872 : Forces 13 101 14 [3,1,0,8,10,0,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399873 : Forces 13 101 14 [3,1,13,8,10,0,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399874 : Forces 13 101 14 [3,1,0,8,10,13,6,5,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step399875 : Forces 13 101 14 [3,1,0,8,10,0,6,5,12,13,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step341330 : Forces 13 101 13 [3,1,0,8,10,0,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step399872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399873⟩, True.intro⟩, True.intro⟩, step399874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399876 : Forces 13 101 14 [3,1,0,8,10,0,6,5,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399877 : Forces 13 101 14 [3,1,13,8,10,0,6,5,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step399878 : Forces 13 101 14 [3,1,0,8,10,13,6,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step399879 : Forces 13 101 14 [3,1,0,8,10,0,6,5,13,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step341331 : Forces 13 101 13 [3,1,0,8,10,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step399876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399877⟩, True.intro⟩, True.intro⟩, step399878⟩, True.intro⟩, True.intro⟩, step399879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245326 : Forces 13 101 12 [3,1,0,8,10,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341328⟩, True.intro⟩, True.intro⟩, step341329⟩, True.intro⟩, True.intro⟩, step341330⟩, step341331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160704 : Forces 13 101 11 [3,1,0,8,10,0,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step245326
  decide +kernel

theorem step341332 : Forces 13 101 13 [3,1,0,8,0,10,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step341333 : Forces 13 101 13 [3,1,12,8,0,10,6,5,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step399880 : Forces 13 101 14 [3,1,0,8,12,10,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399881 : Forces 13 101 14 [3,1,13,8,12,10,6,5,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step430557 : Forces 13 101 15 [3,1,0,8,12,10,6,5,13,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430558 : Forces 13 101 15 [3,1,14,8,12,10,6,5,13,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step430559 : Forces 13 101 15 [3,1,0,8,12,10,6,5,13,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step399882 : Forces 13 101 14 [3,1,0,8,12,10,6,5,13,0,7,2] [] Required := by
  refine splitGap ?_ step430557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399883 : Forces 13 101 14 [3,1,0,8,12,10,6,5,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step341334 : Forces 13 101 13 [3,1,0,8,12,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step399880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399882⟩, step399883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399884 : Forces 13 101 14 [3,1,0,8,0,10,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399885 : Forces 13 101 14 [3,1,13,8,0,10,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399886 : Forces 13 101 14 [3,1,0,8,13,10,6,5,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step430560 : Forces 13 101 15 [3,1,0,8,0,10,6,5,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430561 : Forces 13 101 15 [3,1,14,8,0,10,6,5,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step430562 : Forces 13 101 15 [3,1,0,8,14,10,6,5,12,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step399887 : Forces 13 101 14 [3,1,0,8,0,10,6,5,12,13,7,2] [] Required := by
  refine splitGap ?_ step430560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430561⟩, True.intro⟩, step430562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341335 : Forces 13 101 13 [3,1,0,8,0,10,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step399884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399885⟩, True.intro⟩, step399886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341336 : Forces 13 101 13 [3,1,0,8,0,10,6,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step245327 : Forces 13 101 12 [3,1,0,8,0,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341333⟩, True.intro⟩, step341334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341335⟩, step341336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160705 : Forces 13 101 11 [3,1,0,8,0,10,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step245327
  decide +kernel

theorem step341337 : Forces 13 101 13 [3,1,0,8,0,0,6,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step341338 : Forces 13 101 13 [3,1,12,8,0,0,6,5,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step399888 : Forces 13 101 14 [3,1,0,8,12,0,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399889 : Forces 13 101 14 [3,1,13,8,12,0,6,5,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step430563 : Forces 13 101 15 [3,1,0,8,12,13,6,5,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430564 : Forces 13 101 15 [3,1,14,8,12,13,6,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step430565 : Forces 13 101 15 [3,1,0,8,12,13,6,5,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step399890 : Forces 13 101 14 [3,1,0,8,12,13,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step430563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399891 : Forces 13 101 14 [3,1,0,8,12,0,6,5,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step341339 : Forces 13 101 13 [3,1,0,8,12,0,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step399888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399889⟩, True.intro⟩, True.intro⟩, step399890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399892 : Forces 13 101 14 [3,1,0,8,0,12,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399893 : Forces 13 101 14 [3,1,13,8,0,12,6,5,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step399894 : Forces 13 101 14 [3,1,0,8,13,12,6,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step399895 : Forces 13 101 14 [3,1,0,8,0,12,6,5,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step341340 : Forces 13 101 13 [3,1,0,8,0,12,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step399892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399893⟩, True.intro⟩, step399894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341341 : Forces 13 101 13 [3,1,0,8,0,0,6,5,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step245328 : Forces 13 101 12 [3,1,0,8,0,0,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step341337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341338⟩, True.intro⟩, step341339⟩, step341340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160706 : Forces 13 101 11 [3,1,0,8,0,0,6,5,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step245328
  decide +kernel

theorem step341342 : Forces 13 101 13 [3,1,0,8,0,0,6,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step341343 : Forces 13 101 13 [3,1,12,8,0,0,6,5,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a08962948),(1,p 0x4c94a06962948)] ?_
  decide +kernel

theorem step399896 : Forces 13 101 14 [3,1,0,8,12,0,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399897 : Forces 13 101 14 [3,1,13,8,12,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399898 : Forces 13 101 14 [3,1,0,8,12,13,6,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step399899 : Forces 13 101 14 [3,1,0,8,12,0,6,5,13,10,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step341344 : Forces 13 101 13 [3,1,0,8,12,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399897⟩, True.intro⟩, True.intro⟩, step399898⟩, True.intro⟩, True.intro⟩, step399899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399900 : Forces 13 101 14 [3,1,0,8,0,12,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399901 : Forces 13 101 14 [3,1,13,8,0,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430566 : Forces 13 101 15 [3,1,0,8,13,12,6,5,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430567 : Forces 13 101 15 [3,1,14,8,13,12,6,5,0,10,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step430568 : Forces 13 101 15 [3,1,0,8,13,12,6,5,14,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399902 : Forces 13 101 14 [3,1,0,8,13,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step430566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399903 : Forces 13 101 14 [3,1,0,8,0,12,6,5,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step341345 : Forces 13 101 13 [3,1,0,8,0,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399901⟩, True.intro⟩, step399902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341346 : Forces 13 101 13 [3,1,0,8,0,0,6,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245329 : Forces 13 101 12 [3,1,0,8,0,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step341342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341343⟩, True.intro⟩, step341344⟩, step341345⟩, True.intro⟩, True.intro⟩, step341346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160707 : Forces 13 101 11 [3,1,0,8,0,0,6,5,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step245329
  decide +kernel

theorem step96038 : Forces 13 101 10 [3,1,0,8,0,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160703⟩, True.intro⟩, step160704⟩, step160705⟩, True.intro⟩, True.intro⟩, step160706⟩, step160707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46802 : Forces 13 101 9 [3,1,0,8,0,0,6,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96038
  decide +kernel

theorem step160708 : Forces 13 101 11 [3,1,0,0,8,0,6,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160709 : Forces 13 101 11 [3,1,10,0,8,0,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step341347 : Forces 13 101 13 [3,1,0,10,8,0,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step430569 : Forces 13 101 15 [3,1,12,10,8,0,6,5,0,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step430570 : Forces 13 101 15 [3,1,12,10,8,14,6,5,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step443773 : Forces 13 101 16 [3,1,12,10,8,0,6,5,14,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443774 : Forces 13 101 16 [3,1,12,10,8,15,6,5,14,0,7,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step443775 : Forces 13 101 16 [3,1,12,10,8,0,6,5,14,15,7,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step430571 : Forces 13 101 15 [3,1,12,10,8,0,6,5,14,0,7,2] [] Required := by
  refine splitGap ?_ step443773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430572 : Forces 13 101 15 [3,1,12,10,8,0,6,5,0,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step399904 : Forces 13 101 14 [3,1,12,10,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step430569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430570⟩, True.intro⟩, True.intro⟩, step430571⟩, step430572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341348 : Forces 13 101 13 [3,1,12,10,8,0,6,5,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step399904
  decide +kernel

theorem step341349 : Forces 13 101 13 [3,1,0,10,8,12,6,5,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step399905 : Forces 13 101 14 [3,1,0,10,8,0,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399906 : Forces 13 101 14 [3,1,13,10,8,0,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399907 : Forces 13 101 14 [3,1,0,10,8,13,6,5,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step399908 : Forces 13 101 14 [3,1,0,10,8,0,6,5,12,13,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step341350 : Forces 13 101 13 [3,1,0,10,8,0,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step399905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399906⟩, True.intro⟩, True.intro⟩, step399907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399909 : Forces 13 101 14 [3,1,0,10,8,0,6,5,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step443776 : Forces 13 101 16 [3,1,13,10,8,0,6,5,0,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443777 : Forces 13 101 16 [3,1,13,10,8,15,6,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step443778 : Forces 13 101 16 [3,1,13,10,8,0,6,5,15,12,7,2] [] Required := by
  refine collision 0 4 8 10 27 ?_
  decide +kernel

theorem step430573 : Forces 13 101 15 [3,1,13,10,8,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step443776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443777⟩, True.intro⟩, True.intro⟩, step443778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399910 : Forces 13 101 14 [3,1,13,10,8,0,6,5,0,12,7,2] [] Required := by
  refine advance 1 3 ?_ step430573
  decide +kernel

theorem step399911 : Forces 13 101 14 [3,1,0,10,8,13,6,5,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step399912 : Forces 13 101 14 [3,1,0,10,8,0,6,5,13,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step341351 : Forces 13 101 13 [3,1,0,10,8,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step399909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399910⟩, True.intro⟩, True.intro⟩, step399911⟩, True.intro⟩, True.intro⟩, step399912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245330 : Forces 13 101 12 [3,1,0,10,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341348⟩, True.intro⟩, True.intro⟩, step341349⟩, True.intro⟩, True.intro⟩, step341350⟩, step341351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160710 : Forces 13 101 11 [3,1,0,10,8,0,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step245330
  decide +kernel

theorem step341352 : Forces 13 101 13 [3,1,0,0,8,10,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step341353 : Forces 13 101 13 [3,1,12,0,8,10,6,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step399913 : Forces 13 101 14 [3,1,0,12,8,10,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399914 : Forces 13 101 14 [3,1,13,12,8,10,6,5,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step399915 : Forces 13 101 14 [3,1,0,12,8,10,6,5,13,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step399916 : Forces 13 101 14 [3,1,0,12,8,10,6,5,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step341354 : Forces 13 101 13 [3,1,0,12,8,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step399913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399915⟩, step399916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341355 : Forces 13 101 13 [3,1,0,0,8,10,6,5,12,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x326292314814a3912c518828c2),(1000,p 0x18a50b1c318818c2),(333,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step341356 : Forces 13 101 13 [3,1,0,0,8,10,6,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step245331 : Forces 13 101 12 [3,1,0,0,8,10,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341353⟩, step341354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341355⟩, step341356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160711 : Forces 13 101 11 [3,1,0,0,8,10,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step245331
  decide +kernel

theorem step160712 : Forces 13 101 11 [3,1,0,0,8,0,6,5,10,0,7,2] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step341357 : Forces 13 101 13 [3,1,0,0,8,0,6,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step341358 : Forces 13 101 13 [3,1,12,0,8,0,6,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step399917 : Forces 13 101 14 [3,1,0,12,8,0,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399918 : Forces 13 101 14 [3,1,13,12,8,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399919 : Forces 13 101 14 [3,1,0,12,8,13,6,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step399920 : Forces 13 101 14 [3,1,0,12,8,0,6,5,13,10,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341359 : Forces 13 101 13 [3,1,0,12,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399918⟩, True.intro⟩, True.intro⟩, step399919⟩, True.intro⟩, True.intro⟩, step399920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399921 : Forces 13 101 14 [3,1,0,0,8,12,6,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step399922 : Forces 13 101 14 [3,1,13,0,8,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430574 : Forces 13 101 15 [3,1,0,13,8,12,6,5,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430575 : Forces 13 101 15 [3,1,14,13,8,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step430576 : Forces 13 101 15 [3,1,0,13,8,12,6,5,14,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399923 : Forces 13 101 14 [3,1,0,13,8,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step430574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399924 : Forces 13 101 14 [3,1,0,0,8,12,6,5,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step341360 : Forces 13 101 13 [3,1,0,0,8,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step399921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399922⟩, step399923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341361 : Forces 13 101 13 [3,1,0,0,8,0,6,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245332 : Forces 13 101 12 [3,1,0,0,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step341357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341358⟩, step341359⟩, True.intro⟩, step341360⟩, True.intro⟩, True.intro⟩, step341361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160713 : Forces 13 101 11 [3,1,0,0,8,0,6,5,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step245332
  decide +kernel

theorem step96039 : Forces 13 101 10 [3,1,0,0,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160709⟩, step160710⟩, True.intro⟩, step160711⟩, True.intro⟩, True.intro⟩, step160712⟩, step160713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46803 : Forces 13 101 9 [3,1,0,0,8,0,6,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96039
  decide +kernel

theorem step160714 : Forces 13 101 11 [3,1,0,0,0,8,6,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step160715 : Forces 13 101 11 [3,1,10,0,0,8,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step341362 : Forces 13 101 13 [3,1,0,10,0,8,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step341363 : Forces 13 101 13 [3,1,12,10,0,8,6,5,0,0,7,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5025271e2948),(1666,p 0x32992940949c314a)] ?_
  decide +kernel

theorem step399925 : Forces 13 101 14 [3,1,0,10,12,8,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399926 : Forces 13 101 14 [3,1,13,10,12,8,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step443779 : Forces 13 101 16 [3,1,0,10,12,8,6,5,13,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443780 : Forces 13 101 16 [3,1,15,10,12,8,6,5,13,0,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step443781 : Forces 13 101 16 [3,1,0,10,12,8,6,5,13,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step430577 : Forces 13 101 15 [3,1,0,10,12,8,6,5,13,0,7,2] [] Required := by
  refine splitGap ?_ step443779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399927 : Forces 13 101 14 [3,1,0,10,12,8,6,5,13,0,7,2] [] Required := by
  refine advance 5 7 ?_ step430577
  decide +kernel

theorem step399928 : Forces 13 101 14 [3,1,0,10,12,8,6,5,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step341364 : Forces 13 101 13 [3,1,0,10,12,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step399925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399927⟩, step399928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399929 : Forces 13 101 14 [3,1,0,10,0,8,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399930 : Forces 13 101 14 [3,1,13,10,0,8,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399931 : Forces 13 101 14 [3,1,0,10,13,8,6,5,12,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step399932 : Forces 13 101 14 [3,1,0,10,0,8,6,5,12,13,7,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step341365 : Forces 13 101 13 [3,1,0,10,0,8,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step399929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399930⟩, True.intro⟩, step399931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341366 : Forces 13 101 13 [3,1,0,10,0,8,6,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step245333 : Forces 13 101 12 [3,1,0,10,0,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step341362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341363⟩, True.intro⟩, step341364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341365⟩, step341366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160716 : Forces 13 101 11 [3,1,0,10,0,8,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step245333
  decide +kernel

theorem step160717 : Forces 13 101 11 [3,1,0,0,10,8,6,5,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x653252812938b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step160718 : Forces 13 101 11 [3,1,0,0,0,8,6,5,10,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step160719 : Forces 13 101 11 [3,1,0,0,0,8,6,5,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step96040 : Forces 13 101 10 [3,1,0,0,0,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step160714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160715⟩, step160716⟩, step160717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160718⟩, step160719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46804 : Forces 13 101 9 [3,1,0,0,0,8,6,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96040
  decide +kernel

theorem step46805 : Forces 13 101 9 [3,1,0,0,0,0,6,5,8,0,7,2] [] Required := by
  refine priced 99 [(1,p 0x326292314818a3954d12c518828c2),(8,p 0x326292314814a39344f2c518828c2),(6,p 0x14a50f2c91c318818c2),(1,p 0x7962108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step160720 : Forces 13 101 11 [3,1,0,0,0,0,6,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step160721 : Forces 13 101 11 [3,1,10,0,0,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step341367 : Forces 13 101 13 [3,1,0,10,0,0,6,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step341368 : Forces 13 101 13 [3,1,12,10,0,0,6,5,0,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a08962948),(1,p 0x4c94a06962948)] ?_
  decide +kernel

theorem step399933 : Forces 13 101 14 [3,1,0,10,12,0,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399934 : Forces 13 101 14 [3,1,13,10,12,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430578 : Forces 13 101 15 [3,1,0,10,12,13,6,5,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430579 : Forces 13 101 15 [3,1,14,10,12,13,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430580 : Forces 13 101 15 [3,1,0,10,12,13,6,5,14,8,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step399935 : Forces 13 101 14 [3,1,0,10,12,13,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step430578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399936 : Forces 13 101 14 [3,1,0,10,12,0,6,5,13,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341369 : Forces 13 101 13 [3,1,0,10,12,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step399933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399934⟩, True.intro⟩, True.intro⟩, step399935⟩, True.intro⟩, True.intro⟩, step399936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399937 : Forces 13 101 14 [3,1,0,10,0,12,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399938 : Forces 13 101 14 [3,1,13,10,0,12,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399939 : Forces 13 101 14 [3,1,0,10,13,12,6,5,0,8,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step399940 : Forces 13 101 14 [3,1,0,10,0,12,6,5,13,8,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step341370 : Forces 13 101 13 [3,1,0,10,0,12,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step399937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399938⟩, True.intro⟩, step399939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341371 : Forces 13 101 13 [3,1,0,10,0,0,6,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245334 : Forces 13 101 12 [3,1,0,10,0,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step341367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341368⟩, True.intro⟩, step341369⟩, step341370⟩, True.intro⟩, True.intro⟩, step341371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160722 : Forces 13 101 11 [3,1,0,10,0,0,6,5,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step245334
  decide +kernel

theorem step341372 : Forces 13 101 13 [3,1,0,0,10,0,6,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step341373 : Forces 13 101 13 [3,1,12,0,10,0,6,5,0,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x264a503c63142908),(1,p 0x99294063182108)] ?_
  decide +kernel

theorem step399941 : Forces 13 101 14 [3,1,0,12,10,0,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399942 : Forces 13 101 14 [3,1,13,12,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430581 : Forces 13 101 15 [3,1,0,12,10,13,6,5,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430582 : Forces 13 101 15 [3,1,14,12,10,13,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430583 : Forces 13 101 15 [3,1,0,12,10,13,6,5,14,8,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step399943 : Forces 13 101 14 [3,1,0,12,10,13,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step430581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399944 : Forces 13 101 14 [3,1,0,12,10,0,6,5,13,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341374 : Forces 13 101 13 [3,1,0,12,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step399941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399942⟩, True.intro⟩, True.intro⟩, step399943⟩, True.intro⟩, True.intro⟩, step399944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399945 : Forces 13 101 14 [3,1,0,0,10,12,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step399946 : Forces 13 101 14 [3,1,13,0,10,12,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399947 : Forces 13 101 14 [3,1,0,13,10,12,6,5,0,8,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step399948 : Forces 13 101 14 [3,1,0,0,10,12,6,5,13,8,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step341375 : Forces 13 101 13 [3,1,0,0,10,12,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step399945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399946⟩, step399947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341376 : Forces 13 101 13 [3,1,0,0,10,0,6,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245335 : Forces 13 101 12 [3,1,0,0,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step341372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341373⟩, step341374⟩, True.intro⟩, step341375⟩, True.intro⟩, True.intro⟩, step341376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160723 : Forces 13 101 11 [3,1,0,0,10,0,6,5,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step245335
  decide +kernel

theorem step341377 : Forces 13 101 13 [3,1,0,0,0,10,6,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step341378 : Forces 13 101 13 [3,1,12,0,0,10,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step399949 : Forces 13 101 14 [3,1,0,12,0,10,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399950 : Forces 13 101 14 [3,1,13,12,0,10,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430584 : Forces 13 101 15 [3,1,0,12,13,10,6,5,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430585 : Forces 13 101 15 [3,1,14,12,13,10,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430586 : Forces 13 101 15 [3,1,0,12,13,10,6,5,14,8,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step399951 : Forces 13 101 14 [3,1,0,12,13,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step430584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399952 : Forces 13 101 14 [3,1,0,12,0,10,6,5,13,8,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step341379 : Forces 13 101 13 [3,1,0,12,0,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step399949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399950⟩, True.intro⟩, step399951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341380 : Forces 13 101 13 [3,1,0,0,12,10,6,5,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step341381 : Forces 13 101 13 [3,1,0,0,0,10,6,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245336 : Forces 13 101 12 [3,1,0,0,0,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step341377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341378⟩, step341379⟩, step341380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160724 : Forces 13 101 11 [3,1,0,0,0,10,6,5,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step245336
  decide +kernel

theorem step160725 : Forces 13 101 11 [3,1,0,0,0,0,6,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96041 : Forces 13 101 10 [3,1,0,0,0,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step160720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160721⟩, step160722⟩, step160723⟩, step160724⟩, True.intro⟩, True.intro⟩, step160725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46806 : Forces 13 101 9 [3,1,0,0,0,0,6,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step96041
  decide +kernel

theorem step20434 : Forces 13 101 8 [3,1,0,0,0,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step46800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46801⟩, step46802⟩, step46803⟩, step46804⟩, True.intro⟩, True.intro⟩, step46805⟩, step46806⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
