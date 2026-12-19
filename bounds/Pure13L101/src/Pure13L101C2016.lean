import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97004 : Forces 13 101 10 [3,1,0,0,0,0,6,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step97005 : Forces 13 101 10 [3,1,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step162444 : Forces 13 101 11 [3,1,0,9,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162445 : Forces 13 101 11 [3,1,10,9,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248350 : Forces 13 101 12 [3,1,0,9,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248351 : Forces 13 101 12 [3,1,11,9,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step345205 : Forces 13 101 13 [3,1,0,9,10,11,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345206 : Forces 13 101 13 [3,1,12,9,10,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step402053 : Forces 13 101 14 [3,1,0,9,10,11,6,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402054 : Forces 13 101 14 [3,1,13,9,10,11,6,8,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step402055 : Forces 13 101 14 [3,1,0,9,10,11,6,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step345207 : Forces 13 101 13 [3,1,0,9,10,11,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step402053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345208 : Forces 13 101 13 [3,1,0,9,10,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248352 : Forces 13 101 12 [3,1,0,9,10,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step345205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345207⟩, step345208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248353 : Forces 13 101 12 [3,1,0,9,10,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step345209 : Forces 13 101 13 [3,1,0,9,10,0,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345210 : Forces 13 101 13 [3,1,12,9,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345211 : Forces 13 101 13 [3,1,0,9,10,12,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step402056 : Forces 13 101 14 [3,1,0,9,10,0,6,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step402057 : Forces 13 101 14 [3,1,13,9,10,0,6,8,12,11,5,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step402058 : Forces 13 101 14 [3,1,0,9,10,13,6,8,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step345212 : Forces 13 101 13 [3,1,0,9,10,0,6,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step402056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402057⟩, True.intro⟩, True.intro⟩, step402058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248354 : Forces 13 101 12 [3,1,0,9,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step345209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345210⟩, True.intro⟩, True.intro⟩, step345211⟩, True.intro⟩, True.intro⟩, step345212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162446 : Forces 13 101 11 [3,1,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step248350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248351⟩, True.intro⟩, True.intro⟩, step248352⟩, True.intro⟩, True.intro⟩, step248353⟩, step248354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248355 : Forces 13 101 12 [3,1,0,9,0,10,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248356 : Forces 13 101 12 [3,1,11,9,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step345213 : Forces 13 101 13 [3,1,0,9,11,10,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345214 : Forces 13 101 13 [3,1,12,9,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345215 : Forces 13 101 13 [3,1,0,9,11,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step402059 : Forces 13 101 14 [3,1,0,9,11,10,6,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402060 : Forces 13 101 14 [3,1,13,9,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402061 : Forces 13 101 14 [3,1,0,9,11,10,6,8,13,12,5,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step345216 : Forces 13 101 13 [3,1,0,9,11,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step402059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248357 : Forces 13 101 12 [3,1,0,9,11,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step345213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345215⟩, step345216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345217 : Forces 13 101 13 [3,1,0,9,0,10,6,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345218 : Forces 13 101 13 [3,1,12,9,0,10,6,8,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402062 : Forces 13 101 14 [3,1,0,9,12,10,6,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402063 : Forces 13 101 14 [3,1,13,9,12,10,6,8,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402064 : Forces 13 101 14 [3,1,0,9,12,10,6,8,11,13,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345219 : Forces 13 101 13 [3,1,0,9,12,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step402062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345220 : Forces 13 101 13 [3,1,0,9,0,10,6,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248358 : Forces 13 101 12 [3,1,0,9,0,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step345217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345218⟩, True.intro⟩, step345219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248359 : Forces 13 101 12 [3,1,0,9,0,10,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162447 : Forces 13 101 11 [3,1,0,9,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step248355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248356⟩, True.intro⟩, step248357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248358⟩, step248359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248360 : Forces 13 101 12 [3,1,0,9,0,0,6,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248361 : Forces 13 101 12 [3,1,11,9,0,0,6,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step345221 : Forces 13 101 13 [3,1,0,9,11,0,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step444103 : Forces 13 101 16 [3,1,12,9,11,0,6,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444104 : Forces 13 101 16 [3,1,12,9,11,15,6,8,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step444105 : Forces 13 101 16 [3,1,12,9,11,0,6,8,10,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step431262 : Forces 13 101 15 [3,1,12,9,11,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step444103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402065 : Forces 13 101 14 [3,1,12,9,11,0,6,8,10,0,5,2] [] Required := by
  refine advance 6 8 ?_ step431262
  decide +kernel

theorem step345222 : Forces 13 101 13 [3,1,12,9,11,0,6,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402065
  decide +kernel

theorem step345223 : Forces 13 101 13 [3,1,0,9,11,12,6,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step345224 : Forces 13 101 13 [3,1,0,9,11,0,6,8,10,12,5,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step248362 : Forces 13 101 12 [3,1,0,9,11,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step345221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345222⟩, True.intro⟩, True.intro⟩, step345223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345225 : Forces 13 101 13 [3,1,0,9,0,11,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345226 : Forces 13 101 13 [3,1,12,9,0,11,6,8,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step402066 : Forces 13 101 14 [3,1,0,9,12,11,6,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402067 : Forces 13 101 14 [3,1,13,9,12,11,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402068 : Forces 13 101 14 [3,1,0,9,12,11,6,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345227 : Forces 13 101 13 [3,1,0,9,12,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step402066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345228 : Forces 13 101 13 [3,1,0,9,0,11,6,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248363 : Forces 13 101 12 [3,1,0,9,0,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step345225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345226⟩, True.intro⟩, step345227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248364 : Forces 13 101 12 [3,1,0,9,0,0,6,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162448 : Forces 13 101 11 [3,1,0,9,0,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step248360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248361⟩, True.intro⟩, step248362⟩, step248363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248365 : Forces 13 101 12 [3,1,0,9,0,0,6,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step248366 : Forces 13 101 12 [3,1,11,9,0,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345229 : Forces 13 101 13 [3,1,0,9,11,0,6,8,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345230 : Forces 13 101 13 [3,1,12,9,11,0,6,8,0,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a0418c),(1,p 0x4c94a0318c)] ?_
  decide +kernel

theorem step402069 : Forces 13 101 14 [3,1,0,9,11,12,6,8,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402070 : Forces 13 101 14 [3,1,13,9,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402071 : Forces 13 101 14 [3,1,0,9,11,12,6,8,13,10,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step345231 : Forces 13 101 13 [3,1,0,9,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step402069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345232 : Forces 13 101 13 [3,1,0,9,11,0,6,8,12,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step248367 : Forces 13 101 12 [3,1,0,9,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step345229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345230⟩, True.intro⟩, True.intro⟩, step345231⟩, True.intro⟩, True.intro⟩, step345232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248368 : Forces 13 101 12 [3,1,0,9,0,11,6,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step248369 : Forces 13 101 12 [3,1,0,9,0,0,6,8,11,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x9a239482c518828c2),(417,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step162449 : Forces 13 101 11 [3,1,0,9,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step248365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248366⟩, True.intro⟩, step248367⟩, step248368⟩, True.intro⟩, True.intro⟩, step248369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97006 : Forces 13 101 10 [3,1,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162445⟩, True.intro⟩, step162446⟩, step162447⟩, True.intro⟩, True.intro⟩, step162448⟩, step162449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162450 : Forces 13 101 11 [3,1,0,0,9,0,6,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step162451 : Forces 13 101 11 [3,1,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248370 : Forces 13 101 12 [3,1,0,10,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248371 : Forces 13 101 12 [3,1,11,10,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4318c)] ?_
  decide +kernel

theorem step345233 : Forces 13 101 13 [3,1,0,10,9,11,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345234 : Forces 13 101 13 [3,1,12,10,9,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step345235 : Forces 13 101 13 [3,1,0,10,9,11,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step345236 : Forces 13 101 13 [3,1,0,10,9,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248372 : Forces 13 101 12 [3,1,0,10,9,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step345233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345235⟩, step345236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248373 : Forces 13 101 12 [3,1,0,10,9,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step345237 : Forces 13 101 13 [3,1,0,10,9,0,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345238 : Forces 13 101 13 [3,1,12,10,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345239 : Forces 13 101 13 [3,1,0,10,9,12,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step402072 : Forces 13 101 14 [3,1,0,10,9,0,6,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step402073 : Forces 13 101 14 [3,1,13,10,9,0,6,8,12,11,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step402074 : Forces 13 101 14 [3,1,0,10,9,13,6,8,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step345240 : Forces 13 101 13 [3,1,0,10,9,0,6,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step402072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402073⟩, True.intro⟩, True.intro⟩, step402074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248374 : Forces 13 101 12 [3,1,0,10,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step345237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345238⟩, True.intro⟩, True.intro⟩, step345239⟩, True.intro⟩, True.intro⟩, step345240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162452 : Forces 13 101 11 [3,1,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step248370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248371⟩, True.intro⟩, True.intro⟩, step248372⟩, True.intro⟩, True.intro⟩, step248373⟩, step248374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248375 : Forces 13 101 12 [3,1,0,0,9,10,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248376 : Forces 13 101 12 [3,1,11,0,9,10,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step345241 : Forces 13 101 13 [3,1,0,11,9,10,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345242 : Forces 13 101 13 [3,1,12,11,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step345243 : Forces 13 101 13 [3,1,0,11,9,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step345244 : Forces 13 101 13 [3,1,0,11,9,10,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248377 : Forces 13 101 12 [3,1,0,11,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step345241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345243⟩, step345244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248378 : Forces 13 101 12 [3,1,0,0,9,10,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step248379 : Forces 13 101 12 [3,1,0,0,9,10,6,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162453 : Forces 13 101 11 [3,1,0,0,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step248375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248376⟩, step248377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248378⟩, step248379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248380 : Forces 13 101 12 [3,1,0,0,9,0,6,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248381 : Forces 13 101 12 [3,1,11,0,9,0,6,8,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step345245 : Forces 13 101 13 [3,1,0,11,9,0,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345246 : Forces 13 101 13 [3,1,12,11,9,0,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step345247 : Forces 13 101 13 [3,1,0,11,9,12,6,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step345248 : Forces 13 101 13 [3,1,0,11,9,0,6,8,10,12,5,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step248382 : Forces 13 101 12 [3,1,0,11,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step345245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345246⟩, True.intro⟩, True.intro⟩, step345247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345249 : Forces 13 101 13 [3,1,0,0,9,11,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345250 : Forces 13 101 13 [3,1,12,0,9,11,6,8,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step402075 : Forces 13 101 14 [3,1,0,12,9,11,6,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402076 : Forces 13 101 14 [3,1,13,12,9,11,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402077 : Forces 13 101 14 [3,1,0,12,9,11,6,8,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345251 : Forces 13 101 13 [3,1,0,12,9,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step402075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345252 : Forces 13 101 13 [3,1,0,0,9,11,6,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248383 : Forces 13 101 12 [3,1,0,0,9,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step345249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345250⟩, step345251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248384 : Forces 13 101 12 [3,1,0,0,9,0,6,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162454 : Forces 13 101 11 [3,1,0,0,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step248380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248381⟩, step248382⟩, True.intro⟩, step248383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248385 : Forces 13 101 12 [3,1,0,0,9,0,6,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step248386 : Forces 13 101 12 [3,1,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345253 : Forces 13 101 13 [3,1,0,11,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345254 : Forces 13 101 13 [3,1,12,11,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step402078 : Forces 13 101 14 [3,1,0,11,9,12,6,8,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402079 : Forces 13 101 14 [3,1,13,11,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402080 : Forces 13 101 14 [3,1,0,11,9,12,6,8,13,10,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step345255 : Forces 13 101 13 [3,1,0,11,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step402078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345256 : Forces 13 101 13 [3,1,0,11,9,0,6,8,12,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step248387 : Forces 13 101 12 [3,1,0,11,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step345253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345254⟩, True.intro⟩, True.intro⟩, step345255⟩, True.intro⟩, True.intro⟩, step345256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248388 : Forces 13 101 12 [3,1,0,0,9,11,6,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step248389 : Forces 13 101 12 [3,1,0,0,9,0,6,8,11,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0x990628f2c518828c2),(477,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step162455 : Forces 13 101 11 [3,1,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step248385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248386⟩, step248387⟩, True.intro⟩, step248388⟩, True.intro⟩, True.intro⟩, step248389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97007 : Forces 13 101 10 [3,1,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162451⟩, step162452⟩, True.intro⟩, step162453⟩, True.intro⟩, True.intro⟩, step162454⟩, step162455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162456 : Forces 13 101 11 [3,1,0,0,0,9,6,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step162457 : Forces 13 101 11 [3,1,10,0,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248390 : Forces 13 101 12 [3,1,0,10,0,9,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248391 : Forces 13 101 12 [3,1,11,10,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345257 : Forces 13 101 13 [3,1,0,10,11,9,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345258 : Forces 13 101 13 [3,1,12,10,11,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step345259 : Forces 13 101 13 [3,1,0,10,11,9,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step402081 : Forces 13 101 14 [3,1,0,10,11,9,6,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402082 : Forces 13 101 14 [3,1,13,10,11,9,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402083 : Forces 13 101 14 [3,1,0,10,11,9,6,8,13,12,5,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step345260 : Forces 13 101 13 [3,1,0,10,11,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step402081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248392 : Forces 13 101 12 [3,1,0,10,11,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step345257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345259⟩, step345260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345261 : Forces 13 101 13 [3,1,0,10,0,9,6,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345262 : Forces 13 101 13 [3,1,12,10,0,9,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step402084 : Forces 13 101 14 [3,1,0,10,12,9,6,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402085 : Forces 13 101 14 [3,1,13,10,12,9,6,8,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402086 : Forces 13 101 14 [3,1,0,10,12,9,6,8,11,13,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345263 : Forces 13 101 13 [3,1,0,10,12,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step402084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345264 : Forces 13 101 13 [3,1,0,10,0,9,6,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248393 : Forces 13 101 12 [3,1,0,10,0,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step345261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345262⟩, True.intro⟩, step345263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345265 : Forces 13 101 13 [3,1,0,10,0,9,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345266 : Forces 13 101 13 [3,1,12,10,0,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402087 : Forces 13 101 14 [3,1,0,10,12,9,6,8,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402088 : Forces 13 101 14 [3,1,13,10,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402089 : Forces 13 101 14 [3,1,0,10,12,9,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345267 : Forces 13 101 13 [3,1,0,10,12,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step402087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345268 : Forces 13 101 13 [3,1,0,10,0,9,6,8,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step248394 : Forces 13 101 12 [3,1,0,10,0,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step345265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345266⟩, True.intro⟩, step345267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162458 : Forces 13 101 11 [3,1,0,10,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step248390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248391⟩, True.intro⟩, step248392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248393⟩, step248394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248395 : Forces 13 101 12 [3,1,0,0,10,9,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248396 : Forces 13 101 12 [3,1,11,0,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345269 : Forces 13 101 13 [3,1,0,11,10,9,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345270 : Forces 13 101 13 [3,1,12,11,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step402090 : Forces 13 101 14 [3,1,0,11,10,9,6,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402091 : Forces 13 101 14 [3,1,13,11,10,9,6,8,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402092 : Forces 13 101 14 [3,1,0,11,10,9,6,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step345271 : Forces 13 101 13 [3,1,0,11,10,9,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step402090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345272 : Forces 13 101 13 [3,1,0,11,10,9,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248397 : Forces 13 101 12 [3,1,0,11,10,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step345269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345271⟩, step345272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248398 : Forces 13 101 12 [3,1,0,0,10,9,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step345273 : Forces 13 101 13 [3,1,0,0,10,9,6,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345274 : Forces 13 101 13 [3,1,12,0,10,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402093 : Forces 13 101 14 [3,1,0,12,10,9,6,8,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402094 : Forces 13 101 14 [3,1,13,12,10,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402095 : Forces 13 101 14 [3,1,0,12,10,9,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step345275 : Forces 13 101 13 [3,1,0,12,10,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step402093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345276 : Forces 13 101 13 [3,1,0,0,10,9,6,8,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step248399 : Forces 13 101 12 [3,1,0,0,10,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step345273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345274⟩, step345275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162459 : Forces 13 101 11 [3,1,0,0,10,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step248395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248396⟩, step248397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248398⟩, step248399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248400 : Forces 13 101 12 [3,1,0,0,0,9,6,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248401 : Forces 13 101 12 [3,1,11,0,0,9,6,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345277 : Forces 13 101 13 [3,1,0,11,0,9,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345278 : Forces 13 101 13 [3,1,12,11,0,9,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step345279 : Forces 13 101 13 [3,1,0,11,12,9,6,8,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step345280 : Forces 13 101 13 [3,1,0,11,0,9,6,8,10,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step248402 : Forces 13 101 12 [3,1,0,11,0,9,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step345277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345278⟩, True.intro⟩, step345279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345281 : Forces 13 101 13 [3,1,0,0,11,9,6,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345282 : Forces 13 101 13 [3,1,12,0,11,9,6,8,10,0,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step345283 : Forces 13 101 13 [3,1,0,12,11,9,6,8,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step345284 : Forces 13 101 13 [3,1,0,0,11,9,6,8,10,12,5,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step248403 : Forces 13 101 12 [3,1,0,0,11,9,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step345281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345282⟩, step345283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248404 : Forces 13 101 12 [3,1,0,0,0,9,6,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162460 : Forces 13 101 11 [3,1,0,0,0,9,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step248400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248401⟩, step248402⟩, step248403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162461 : Forces 13 101 11 [3,1,0,0,0,9,6,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step97008 : Forces 13 101 10 [3,1,0,0,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162457⟩, step162458⟩, step162459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162460⟩, step162461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162462 : Forces 13 101 11 [3,1,0,0,0,0,6,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step162463 : Forces 13 101 11 [3,1,10,0,0,0,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step248405 : Forces 13 101 12 [3,1,0,10,0,0,6,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248406 : Forces 13 101 12 [3,1,11,10,0,0,6,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step345285 : Forces 13 101 13 [3,1,0,10,11,0,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345286 : Forces 13 101 13 [3,1,12,10,11,0,6,8,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step345287 : Forces 13 101 13 [3,1,0,10,11,12,6,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step345288 : Forces 13 101 13 [3,1,0,10,11,0,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248407 : Forces 13 101 12 [3,1,0,10,11,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step345285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345286⟩, True.intro⟩, True.intro⟩, step345287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248408 : Forces 13 101 12 [3,1,0,10,0,11,6,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248409 : Forces 13 101 12 [3,1,0,10,0,0,6,8,9,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162464 : Forces 13 101 11 [3,1,0,10,0,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step248405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248406⟩, True.intro⟩, step248407⟩, step248408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248410 : Forces 13 101 12 [3,1,0,0,10,0,6,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248411 : Forces 13 101 12 [3,1,11,0,10,0,6,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step345289 : Forces 13 101 13 [3,1,0,11,10,0,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345290 : Forces 13 101 13 [3,1,12,11,10,0,6,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step402096 : Forces 13 101 14 [3,1,0,11,10,12,6,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402097 : Forces 13 101 14 [3,1,13,11,10,12,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402098 : Forces 13 101 14 [3,1,0,11,10,12,6,8,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step345291 : Forces 13 101 13 [3,1,0,11,10,12,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step402096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345292 : Forces 13 101 13 [3,1,0,11,10,0,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248412 : Forces 13 101 12 [3,1,0,11,10,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step345289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345290⟩, True.intro⟩, True.intro⟩, step345291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248413 : Forces 13 101 12 [3,1,0,0,10,11,6,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248414 : Forces 13 101 12 [3,1,0,0,10,0,6,8,9,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162465 : Forces 13 101 11 [3,1,0,0,10,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step248410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248411⟩, step248412⟩, True.intro⟩, step248413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248415 : Forces 13 101 12 [3,1,0,0,0,10,6,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248416 : Forces 13 101 12 [3,1,11,0,0,10,6,8,9,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32629229481e58841842082102),(1,p 0x294a1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step345293 : Forces 13 101 13 [3,1,0,11,0,10,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345294 : Forces 13 101 13 [3,1,12,11,0,10,6,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step345295 : Forces 13 101 13 [3,1,0,11,12,10,6,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345296 : Forces 13 101 13 [3,1,0,11,0,10,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248417 : Forces 13 101 12 [3,1,0,11,0,10,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step345293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345294⟩, True.intro⟩, step345295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345297 : Forces 13 101 13 [3,1,0,0,11,10,6,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345298 : Forces 13 101 13 [3,1,12,0,11,10,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345299 : Forces 13 101 13 [3,1,0,12,11,10,6,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345300 : Forces 13 101 13 [3,1,0,0,11,10,6,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248418 : Forces 13 101 12 [3,1,0,0,11,10,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step345297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345298⟩, step345299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248419 : Forces 13 101 12 [3,1,0,0,0,10,6,8,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162466 : Forces 13 101 11 [3,1,0,0,0,10,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step248415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248416⟩, step248417⟩, step248418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162467 : Forces 13 101 11 [3,1,0,0,0,0,6,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step97009 : Forces 13 101 10 [3,1,0,0,0,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step162462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162463⟩, step162464⟩, step162465⟩, step162466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97010 : Forces 13 101 10 [3,1,0,0,0,0,6,8,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47220 : Forces 13 101 9 [3,1,0,0,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step97004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97005⟩, step97006⟩, step97007⟩, step97008⟩, True.intro⟩, True.intro⟩, step97009⟩, step97010⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
