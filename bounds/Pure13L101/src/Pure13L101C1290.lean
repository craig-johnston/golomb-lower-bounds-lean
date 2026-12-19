import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step79761 : Forces 13 101 10 [1,4,0,0,0,0,3,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step79762 : Forces 13 101 10 [1,4,9,0,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step217866 : Forces 13 101 12 [1,4,0,9,0,0,3,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step310952 : Forces 13 101 13 [1,4,11,9,0,0,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step382376 : Forces 13 101 14 [1,4,11,9,12,0,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382377 : Forces 13 101 14 [1,4,11,9,12,13,3,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step382378 : Forces 13 101 14 [1,4,11,9,12,0,3,7,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step382379 : Forces 13 101 14 [1,4,11,9,12,0,3,7,0,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step310953 : Forces 13 101 13 [1,4,11,9,12,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step382376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382377⟩, True.intro⟩, True.intro⟩, step382378⟩, step382379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310954 : Forces 13 101 13 [1,4,11,9,0,12,3,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step310955 : Forces 13 101 13 [1,4,11,9,0,0,3,7,12,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xc5288962948)] ?_
  decide +kernel

theorem step310956 : Forces 13 101 13 [1,4,11,9,0,0,3,7,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step217867 : Forces 13 101 12 [1,4,11,9,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step310952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310953⟩, step310954⟩, True.intro⟩, True.intro⟩, step310955⟩, step310956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310957 : Forces 13 101 13 [1,4,0,9,11,0,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382380 : Forces 13 101 14 [1,4,12,9,11,0,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382381 : Forces 13 101 14 [1,4,12,9,11,13,3,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step382382 : Forces 13 101 14 [1,4,12,9,11,0,3,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step382383 : Forces 13 101 14 [1,4,12,9,11,0,3,7,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310958 : Forces 13 101 13 [1,4,12,9,11,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step382380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382381⟩, True.intro⟩, True.intro⟩, step382382⟩, step382383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382384 : Forces 13 101 14 [1,4,0,9,11,12,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382385 : Forces 13 101 14 [1,4,13,9,11,12,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step382386 : Forces 13 101 14 [1,4,0,9,11,12,3,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step421211 : Forces 13 101 15 [1,4,0,9,11,12,3,7,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421212 : Forces 13 101 15 [1,4,14,9,11,12,3,7,0,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step421213 : Forces 13 101 15 [1,4,0,9,11,12,3,7,14,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step382387 : Forces 13 101 14 [1,4,0,9,11,12,3,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step421211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310959 : Forces 13 101 13 [1,4,0,9,11,12,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step382384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382386⟩, step382387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382388 : Forces 13 101 14 [1,4,0,9,11,0,3,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382389 : Forces 13 101 14 [1,4,13,9,11,0,3,7,12,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step421214 : Forces 13 101 15 [1,4,0,9,11,13,3,7,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421215 : Forces 13 101 15 [1,4,14,9,11,13,3,7,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step421216 : Forces 13 101 15 [1,4,0,9,11,13,3,7,12,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382390 : Forces 13 101 14 [1,4,0,9,11,13,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step421214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382391 : Forces 13 101 14 [1,4,0,9,11,0,3,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310960 : Forces 13 101 13 [1,4,0,9,11,0,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step382388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382389⟩, True.intro⟩, True.intro⟩, step382390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310961 : Forces 13 101 13 [1,4,0,9,11,0,3,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217868 : Forces 13 101 12 [1,4,0,9,11,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step310957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310958⟩, True.intro⟩, True.intro⟩, step310959⟩, True.intro⟩, True.intro⟩, step310960⟩, step310961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310962 : Forces 13 101 13 [1,4,0,9,0,11,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step310963 : Forces 13 101 13 [1,4,12,9,0,11,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step310964 : Forces 13 101 13 [1,4,0,9,12,11,3,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step382392 : Forces 13 101 14 [1,4,0,9,0,11,3,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382393 : Forces 13 101 14 [1,4,13,9,0,11,3,7,12,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step382394 : Forces 13 101 14 [1,4,0,9,13,11,3,7,12,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step382395 : Forces 13 101 14 [1,4,0,9,0,11,3,7,12,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310965 : Forces 13 101 13 [1,4,0,9,0,11,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step382392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382393⟩, True.intro⟩, step382394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382396 : Forces 13 101 14 [1,4,0,9,0,11,3,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382397 : Forces 13 101 14 [1,4,13,9,0,11,3,7,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step439761 : Forces 13 101 16 [1,4,0,9,13,11,3,7,0,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439762 : Forces 13 101 16 [1,4,15,9,13,11,3,7,0,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step439763 : Forces 13 101 16 [1,4,0,9,13,11,3,7,15,12,6,2] [] Required := by
  refine collision 3 6 8 11 33 ?_
  decide +kernel

theorem step421217 : Forces 13 101 15 [1,4,0,9,13,11,3,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step439761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382398 : Forces 13 101 14 [1,4,0,9,13,11,3,7,0,12,6,2] [] Required := by
  refine advance 5 7 ?_ step421217
  decide +kernel

theorem step382399 : Forces 13 101 14 [1,4,0,9,0,11,3,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step310966 : Forces 13 101 13 [1,4,0,9,0,11,3,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step382396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382397⟩, True.intro⟩, step382398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217869 : Forces 13 101 12 [1,4,0,9,0,11,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step310962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310963⟩, True.intro⟩, step310964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310965⟩, step310966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310967 : Forces 13 101 13 [1,4,0,9,0,0,3,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step310968 : Forces 13 101 13 [1,4,12,9,0,0,3,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step310969 : Forces 13 101 13 [1,4,0,9,12,0,3,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step382400 : Forces 13 101 14 [1,4,0,9,0,12,3,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382401 : Forces 13 101 14 [1,4,13,9,0,12,3,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step382402 : Forces 13 101 14 [1,4,0,9,13,12,3,7,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step382403 : Forces 13 101 14 [1,4,0,9,0,12,3,7,11,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step310970 : Forces 13 101 13 [1,4,0,9,0,12,3,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step382400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382401⟩, True.intro⟩, step382402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310971 : Forces 13 101 13 [1,4,0,9,0,0,3,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217870 : Forces 13 101 12 [1,4,0,9,0,0,3,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step310967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310968⟩, True.intro⟩, step310969⟩, step310970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310972 : Forces 13 101 13 [1,4,0,9,0,0,3,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step310973 : Forces 13 101 13 [1,4,12,9,0,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step382404 : Forces 13 101 14 [1,4,0,9,12,0,3,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382405 : Forces 13 101 14 [1,4,13,9,12,0,3,7,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step421218 : Forces 13 101 15 [1,4,0,9,12,13,3,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421219 : Forces 13 101 15 [1,4,14,9,12,13,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421220 : Forces 13 101 15 [1,4,0,9,12,13,3,7,14,11,6,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step382406 : Forces 13 101 14 [1,4,0,9,12,13,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step421218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421221 : Forces 13 101 15 [1,4,0,9,12,0,3,7,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421222 : Forces 13 101 15 [1,4,14,9,12,0,3,7,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421223 : Forces 13 101 15 [1,4,0,9,12,14,3,7,13,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step382407 : Forces 13 101 14 [1,4,0,9,12,0,3,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step421221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421222⟩, True.intro⟩, True.intro⟩, step421223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310974 : Forces 13 101 13 [1,4,0,9,12,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step382404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382405⟩, True.intro⟩, True.intro⟩, step382406⟩, True.intro⟩, True.intro⟩, step382407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382408 : Forces 13 101 14 [1,4,0,9,0,12,3,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382409 : Forces 13 101 14 [1,4,13,9,0,12,3,7,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382410 : Forces 13 101 14 [1,4,0,9,13,12,3,7,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step421224 : Forces 13 101 15 [1,4,0,9,0,12,3,7,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421225 : Forces 13 101 15 [1,4,14,9,0,12,3,7,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421226 : Forces 13 101 15 [1,4,0,9,14,12,3,7,13,11,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step382411 : Forces 13 101 14 [1,4,0,9,0,12,3,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step421224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421225⟩, True.intro⟩, step421226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310975 : Forces 13 101 13 [1,4,0,9,0,12,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step382408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382409⟩, True.intro⟩, step382410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310976 : Forces 13 101 13 [1,4,0,9,0,0,3,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step217871 : Forces 13 101 12 [1,4,0,9,0,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step310972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310973⟩, True.intro⟩, step310974⟩, step310975⟩, True.intro⟩, True.intro⟩, step310976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140295 : Forces 13 101 11 [1,4,0,9,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step217866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217867⟩, True.intro⟩, step217868⟩, step217869⟩, True.intro⟩, True.intro⟩, step217870⟩, step217871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79763 : Forces 13 101 10 [1,4,0,9,0,0,3,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step140295
  decide +kernel

theorem step217872 : Forces 13 101 12 [1,4,0,0,9,0,3,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310977 : Forces 13 101 13 [1,4,11,0,9,0,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step382412 : Forces 13 101 14 [1,4,11,12,9,0,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382413 : Forces 13 101 14 [1,4,11,12,9,13,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step382414 : Forces 13 101 14 [1,4,11,12,9,0,3,7,13,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step382415 : Forces 13 101 14 [1,4,11,12,9,0,3,7,0,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step310978 : Forces 13 101 13 [1,4,11,12,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step382412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382413⟩, True.intro⟩, True.intro⟩, step382414⟩, step382415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310979 : Forces 13 101 13 [1,4,11,0,9,12,3,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step382416 : Forces 13 101 14 [1,4,11,0,9,0,3,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step382417 : Forces 13 101 14 [1,4,11,13,9,0,3,7,12,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step382418 : Forces 13 101 14 [1,4,11,0,9,13,3,7,12,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step382419 : Forces 13 101 14 [1,4,11,0,9,0,3,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310980 : Forces 13 101 13 [1,4,11,0,9,0,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step382416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382417⟩, True.intro⟩, step382418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382420 : Forces 13 101 14 [1,4,11,0,9,0,3,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421227 : Forces 13 101 15 [1,4,11,13,9,0,3,7,0,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421228 : Forces 13 101 15 [1,4,11,13,9,14,3,7,0,12,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step421229 : Forces 13 101 15 [1,4,11,13,9,0,3,7,14,12,6,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step382421 : Forces 13 101 14 [1,4,11,13,9,0,3,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step421227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421228⟩, True.intro⟩, True.intro⟩, step421229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382422 : Forces 13 101 14 [1,4,11,0,9,13,3,7,0,12,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step382423 : Forces 13 101 14 [1,4,11,0,9,0,3,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step310981 : Forces 13 101 13 [1,4,11,0,9,0,3,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step382420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382421⟩, True.intro⟩, step382422⟩, True.intro⟩, True.intro⟩, step382423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217873 : Forces 13 101 12 [1,4,11,0,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step310977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310978⟩, True.intro⟩, step310979⟩, True.intro⟩, True.intro⟩, step310980⟩, step310981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310982 : Forces 13 101 13 [1,4,0,11,9,0,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382424 : Forces 13 101 14 [1,4,12,11,9,0,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382425 : Forces 13 101 14 [1,4,12,11,9,13,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step382426 : Forces 13 101 14 [1,4,12,11,9,0,3,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step421230 : Forces 13 101 15 [1,4,12,11,9,0,3,7,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421231 : Forces 13 101 15 [1,4,12,11,9,14,3,7,0,13,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step421232 : Forces 13 101 15 [1,4,12,11,9,0,3,7,14,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step382427 : Forces 13 101 14 [1,4,12,11,9,0,3,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step421230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421231⟩, True.intro⟩, True.intro⟩, step421232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310983 : Forces 13 101 13 [1,4,12,11,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step382424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382425⟩, True.intro⟩, True.intro⟩, step382426⟩, step382427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382428 : Forces 13 101 14 [1,4,0,11,9,12,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382429 : Forces 13 101 14 [1,4,13,11,9,12,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step382430 : Forces 13 101 14 [1,4,0,11,9,12,3,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step382431 : Forces 13 101 14 [1,4,0,11,9,12,3,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step310984 : Forces 13 101 13 [1,4,0,11,9,12,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step382428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382430⟩, step382431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382432 : Forces 13 101 14 [1,4,0,11,9,0,3,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421233 : Forces 13 101 15 [1,4,13,11,9,0,3,7,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421234 : Forces 13 101 15 [1,4,13,11,9,14,3,7,12,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step421235 : Forces 13 101 15 [1,4,13,11,9,0,3,7,12,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382433 : Forces 13 101 14 [1,4,13,11,9,0,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step421233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382434 : Forces 13 101 14 [1,4,0,11,9,13,3,7,12,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step382435 : Forces 13 101 14 [1,4,0,11,9,0,3,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310985 : Forces 13 101 13 [1,4,0,11,9,0,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step382432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382433⟩, True.intro⟩, True.intro⟩, step382434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310986 : Forces 13 101 13 [1,4,0,11,9,0,3,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step217874 : Forces 13 101 12 [1,4,0,11,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step310982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310983⟩, True.intro⟩, True.intro⟩, step310984⟩, True.intro⟩, True.intro⟩, step310985⟩, step310986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310987 : Forces 13 101 13 [1,4,0,0,9,11,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step310988 : Forces 13 101 13 [1,4,12,0,9,11,3,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step310989 : Forces 13 101 13 [1,4,0,12,9,11,3,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step382436 : Forces 13 101 14 [1,4,0,0,9,11,3,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382437 : Forces 13 101 14 [1,4,13,0,9,11,3,7,12,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xc5282908)] ?_
  decide +kernel

theorem step382438 : Forces 13 101 14 [1,4,0,13,9,11,3,7,12,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step382439 : Forces 13 101 14 [1,4,0,0,9,11,3,7,12,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step310990 : Forces 13 101 13 [1,4,0,0,9,11,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step382436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382437⟩, step382438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310991 : Forces 13 101 13 [1,4,0,0,9,11,3,7,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step217875 : Forces 13 101 12 [1,4,0,0,9,11,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step310987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310988⟩, step310989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310990⟩, step310991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310992 : Forces 13 101 13 [1,4,0,0,9,0,3,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step382440 : Forces 13 101 14 [1,4,12,0,9,0,3,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step421236 : Forces 13 101 15 [1,4,12,13,9,0,3,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421237 : Forces 13 101 15 [1,4,12,13,9,14,3,7,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step421238 : Forces 13 101 15 [1,4,12,13,9,0,3,7,11,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step382441 : Forces 13 101 14 [1,4,12,13,9,0,3,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step421236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382442 : Forces 13 101 14 [1,4,12,0,9,13,3,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step382443 : Forces 13 101 14 [1,4,12,0,9,0,3,7,11,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step310993 : Forces 13 101 13 [1,4,12,0,9,0,3,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step382440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382441⟩, True.intro⟩, step382442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310994 : Forces 13 101 13 [1,4,0,12,9,0,3,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step310995 : Forces 13 101 13 [1,4,0,0,9,12,3,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step310996 : Forces 13 101 13 [1,4,0,0,9,0,3,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step217876 : Forces 13 101 12 [1,4,0,0,9,0,3,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step310992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310993⟩, step310994⟩, True.intro⟩, step310995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310997 : Forces 13 101 13 [1,4,0,0,9,0,3,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310998 : Forces 13 101 13 [1,4,12,0,9,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step382444 : Forces 13 101 14 [1,4,0,12,9,0,3,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382445 : Forces 13 101 14 [1,4,13,12,9,0,3,7,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step421239 : Forces 13 101 15 [1,4,0,12,9,13,3,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421240 : Forces 13 101 15 [1,4,14,12,9,13,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421241 : Forces 13 101 15 [1,4,0,12,9,13,3,7,14,11,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step382446 : Forces 13 101 14 [1,4,0,12,9,13,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step421239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421242 : Forces 13 101 15 [1,4,0,12,9,0,3,7,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421243 : Forces 13 101 15 [1,4,14,12,9,0,3,7,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421244 : Forces 13 101 15 [1,4,0,12,9,14,3,7,13,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step382447 : Forces 13 101 14 [1,4,0,12,9,0,3,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step421242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421243⟩, True.intro⟩, True.intro⟩, step421244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310999 : Forces 13 101 13 [1,4,0,12,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step382444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382445⟩, True.intro⟩, True.intro⟩, step382446⟩, True.intro⟩, True.intro⟩, step382447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382448 : Forces 13 101 14 [1,4,0,0,9,12,3,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step382449 : Forces 13 101 14 [1,4,13,0,9,12,3,7,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382450 : Forces 13 101 14 [1,4,0,13,9,12,3,7,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step382451 : Forces 13 101 14 [1,4,0,0,9,12,3,7,13,11,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step311000 : Forces 13 101 13 [1,4,0,0,9,12,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step382448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382449⟩, step382450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311001 : Forces 13 101 13 [1,4,0,0,9,0,3,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step217877 : Forces 13 101 12 [1,4,0,0,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step310997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310998⟩, step310999⟩, True.intro⟩, step311000⟩, True.intro⟩, True.intro⟩, step311001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140296 : Forces 13 101 11 [1,4,0,0,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step217872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217873⟩, step217874⟩, True.intro⟩, step217875⟩, True.intro⟩, True.intro⟩, step217876⟩, step217877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79764 : Forces 13 101 10 [1,4,0,0,9,0,3,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step140296
  decide +kernel

theorem step79765 : Forces 13 101 10 [1,4,0,0,0,9,3,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step217878 : Forces 13 101 12 [1,4,0,0,0,0,3,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step217879 : Forces 13 101 12 [1,4,11,0,0,0,3,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311002 : Forces 13 101 13 [1,4,0,11,0,0,3,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step311003 : Forces 13 101 13 [1,4,12,11,0,0,3,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step382452 : Forces 13 101 14 [1,4,0,11,12,0,3,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421245 : Forces 13 101 15 [1,4,13,11,12,0,3,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421246 : Forces 13 101 15 [1,4,13,11,12,14,3,7,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step421247 : Forces 13 101 15 [1,4,13,11,12,0,3,7,9,14,6,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step382453 : Forces 13 101 14 [1,4,13,11,12,0,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step421245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382454 : Forces 13 101 14 [1,4,0,11,12,13,3,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step382455 : Forces 13 101 14 [1,4,0,11,12,0,3,7,9,13,6,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step311004 : Forces 13 101 13 [1,4,0,11,12,0,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step382452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382453⟩, True.intro⟩, True.intro⟩, step382454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382456 : Forces 13 101 14 [1,4,0,11,0,12,3,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382457 : Forces 13 101 14 [1,4,13,11,0,12,3,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step421248 : Forces 13 101 15 [1,4,0,11,13,12,3,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421249 : Forces 13 101 15 [1,4,14,11,13,12,3,7,9,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step421250 : Forces 13 101 15 [1,4,0,11,13,12,3,7,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382458 : Forces 13 101 14 [1,4,0,11,13,12,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step421248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382459 : Forces 13 101 14 [1,4,0,11,0,12,3,7,9,13,6,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step311005 : Forces 13 101 13 [1,4,0,11,0,12,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step382456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382457⟩, True.intro⟩, step382458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311006 : Forces 13 101 13 [1,4,0,11,0,0,3,7,9,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step217880 : Forces 13 101 12 [1,4,0,11,0,0,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step311002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311003⟩, True.intro⟩, step311004⟩, step311005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311007 : Forces 13 101 13 [1,4,0,0,11,0,3,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step311008 : Forces 13 101 13 [1,4,12,0,11,0,3,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step382460 : Forces 13 101 14 [1,4,0,12,11,0,3,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421251 : Forces 13 101 15 [1,4,13,12,11,0,3,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421252 : Forces 13 101 15 [1,4,13,12,11,14,3,7,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step421253 : Forces 13 101 15 [1,4,13,12,11,0,3,7,9,14,6,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step382461 : Forces 13 101 14 [1,4,13,12,11,0,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step421251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382462 : Forces 13 101 14 [1,4,0,12,11,13,3,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step382463 : Forces 13 101 14 [1,4,0,12,11,0,3,7,9,13,6,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step311009 : Forces 13 101 13 [1,4,0,12,11,0,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step382460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382461⟩, True.intro⟩, True.intro⟩, step382462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382464 : Forces 13 101 14 [1,4,0,0,11,12,3,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382465 : Forces 13 101 14 [1,4,13,0,11,12,3,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step421254 : Forces 13 101 15 [1,4,0,13,11,12,3,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421255 : Forces 13 101 15 [1,4,14,13,11,12,3,7,9,0,6,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step421256 : Forces 13 101 15 [1,4,0,13,11,12,3,7,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382466 : Forces 13 101 14 [1,4,0,13,11,12,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step421254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382467 : Forces 13 101 14 [1,4,0,0,11,12,3,7,9,13,6,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step311010 : Forces 13 101 13 [1,4,0,0,11,12,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step382464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382465⟩, step382466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311011 : Forces 13 101 13 [1,4,0,0,11,0,3,7,9,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step217881 : Forces 13 101 12 [1,4,0,0,11,0,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step311007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311008⟩, step311009⟩, True.intro⟩, step311010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311012 : Forces 13 101 13 [1,4,0,0,0,11,3,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step311013 : Forces 13 101 13 [1,4,12,0,0,11,3,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step382468 : Forces 13 101 14 [1,4,0,12,0,11,3,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382469 : Forces 13 101 14 [1,4,13,12,0,11,3,7,9,0,6,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step439764 : Forces 13 101 16 [1,4,0,12,13,11,3,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439765 : Forces 13 101 16 [1,4,15,12,13,11,3,7,9,0,6,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step439766 : Forces 13 101 16 [1,4,0,12,13,11,3,7,9,15,6,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step421257 : Forces 13 101 15 [1,4,0,12,13,11,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step439764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382470 : Forces 13 101 14 [1,4,0,12,13,11,3,7,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421257
  decide +kernel

theorem step382471 : Forces 13 101 14 [1,4,0,12,0,11,3,7,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step311014 : Forces 13 101 13 [1,4,0,12,0,11,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step382468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382469⟩, True.intro⟩, step382470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382472 : Forces 13 101 14 [1,4,0,0,12,11,3,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step382473 : Forces 13 101 14 [1,4,13,0,12,11,3,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step439767 : Forces 13 101 16 [1,4,0,13,12,11,3,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439768 : Forces 13 101 16 [1,4,15,13,12,11,3,7,9,0,6,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step439769 : Forces 13 101 16 [1,4,0,13,12,11,3,7,9,15,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step421258 : Forces 13 101 15 [1,4,0,13,12,11,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step439767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382474 : Forces 13 101 14 [1,4,0,13,12,11,3,7,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421258
  decide +kernel

theorem step382475 : Forces 13 101 14 [1,4,0,0,12,11,3,7,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step311015 : Forces 13 101 13 [1,4,0,0,12,11,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step382472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382473⟩, step382474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311016 : Forces 13 101 13 [1,4,0,0,0,11,3,7,9,12,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step217882 : Forces 13 101 12 [1,4,0,0,0,11,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step311012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311013⟩, step311014⟩, step311015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217883 : Forces 13 101 12 [1,4,0,0,0,0,3,7,9,11,6,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step140297 : Forces 13 101 11 [1,4,0,0,0,0,3,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step217878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217879⟩, step217880⟩, step217881⟩, step217882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79766 : Forces 13 101 10 [1,4,0,0,0,0,3,7,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step140297
  decide +kernel

theorem step217884 : Forces 13 101 12 [1,4,0,0,0,0,3,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step217885 : Forces 13 101 12 [1,4,11,0,0,0,3,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step311017 : Forces 13 101 13 [1,4,0,11,0,0,3,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311018 : Forces 13 101 13 [1,4,12,11,0,0,3,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382476 : Forces 13 101 14 [1,4,0,11,12,0,3,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382477 : Forces 13 101 14 [1,4,13,11,12,0,3,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step382478 : Forces 13 101 14 [1,4,0,11,12,13,3,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382479 : Forces 13 101 14 [1,4,0,11,12,0,3,7,13,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step311019 : Forces 13 101 13 [1,4,0,11,12,0,3,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step382476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382477⟩, True.intro⟩, True.intro⟩, step382478⟩, True.intro⟩, True.intro⟩, step382479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311020 : Forces 13 101 13 [1,4,0,11,0,12,3,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311021 : Forces 13 101 13 [1,4,0,11,0,0,3,7,12,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step217886 : Forces 13 101 12 [1,4,0,11,0,0,3,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step311017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311018⟩, True.intro⟩, step311019⟩, step311020⟩, True.intro⟩, True.intro⟩, step311021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311022 : Forces 13 101 13 [1,4,0,0,11,0,3,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311023 : Forces 13 101 13 [1,4,12,0,11,0,3,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382480 : Forces 13 101 14 [1,4,0,12,11,0,3,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382481 : Forces 13 101 14 [1,4,13,12,11,0,3,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step382482 : Forces 13 101 14 [1,4,0,12,11,13,3,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step382483 : Forces 13 101 14 [1,4,0,12,11,0,3,7,13,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step311024 : Forces 13 101 13 [1,4,0,12,11,0,3,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step382480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382481⟩, True.intro⟩, True.intro⟩, step382482⟩, True.intro⟩, True.intro⟩, step382483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311025 : Forces 13 101 13 [1,4,0,0,11,12,3,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311026 : Forces 13 101 13 [1,4,0,0,11,0,3,7,12,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step217887 : Forces 13 101 12 [1,4,0,0,11,0,3,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step311022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311023⟩, step311024⟩, True.intro⟩, step311025⟩, True.intro⟩, True.intro⟩, step311026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217888 : Forces 13 101 12 [1,4,0,0,0,11,3,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step217889 : Forces 13 101 12 [1,4,0,0,0,0,3,7,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step140298 : Forces 13 101 11 [1,4,0,0,0,0,3,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step217884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217885⟩, step217886⟩, step217887⟩, step217888⟩, True.intro⟩, True.intro⟩, step217889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79767 : Forces 13 101 10 [1,4,0,0,0,0,3,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step140298
  decide +kernel

theorem step37919 : Forces 13 101 9 [1,4,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step79761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79762⟩, step79763⟩, step79764⟩, step79765⟩, True.intro⟩, True.intro⟩, step79766⟩, step79767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16967 : Forces 13 101 8 [1,4,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37919
  decide +kernel

theorem step79768 : Forces 13 101 10 [1,4,0,0,0,0,3,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step140299 : Forces 13 101 11 [1,4,9,0,0,0,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step217890 : Forces 13 101 12 [1,4,9,10,0,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step311027 : Forces 13 101 13 [1,4,9,10,11,0,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311028 : Forces 13 101 13 [1,4,9,10,11,12,3,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step311029 : Forces 13 101 13 [1,4,9,10,11,0,3,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step311030 : Forces 13 101 13 [1,4,9,10,11,0,3,0,7,12,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step217891 : Forces 13 101 12 [1,4,9,10,11,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311028⟩, True.intro⟩, step311029⟩, True.intro⟩, step311030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217892 : Forces 13 101 12 [1,4,9,10,0,11,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step217893 : Forces 13 101 12 [1,4,9,10,0,0,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step217894 : Forces 13 101 12 [1,4,9,10,0,0,3,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step140300 : Forces 13 101 11 [1,4,9,10,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217891⟩, step217892⟩, True.intro⟩, step217893⟩, True.intro⟩, step217894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217895 : Forces 13 101 12 [1,4,9,0,10,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311031 : Forces 13 101 13 [1,4,9,11,10,0,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311032 : Forces 13 101 13 [1,4,9,11,10,12,3,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step447366 : Forces 13 101 17 [1,4,9,11,10,0,3,12,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step447367 : Forces 13 101 17 [1,4,9,11,10,16,3,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step447368 : Forces 13 101 17 [1,4,9,11,10,0,3,12,7,16,6,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step439770 : Forces 13 101 16 [1,4,9,11,10,0,3,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step447366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421259 : Forces 13 101 15 [1,4,9,11,10,0,3,12,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step439770
  decide +kernel

theorem step382484 : Forces 13 101 14 [1,4,9,11,10,0,3,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step421259
  decide +kernel

theorem step311033 : Forces 13 101 13 [1,4,9,11,10,0,3,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step382484
  decide +kernel

theorem step311034 : Forces 13 101 13 [1,4,9,11,10,0,3,0,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step217896 : Forces 13 101 12 [1,4,9,11,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step311031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311032⟩, True.intro⟩, step311033⟩, True.intro⟩, step311034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217897 : Forces 13 101 12 [1,4,9,0,10,11,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step217898 : Forces 13 101 12 [1,4,9,0,10,0,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step217899 : Forces 13 101 12 [1,4,9,0,10,0,3,0,7,11,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step140301 : Forces 13 101 11 [1,4,9,0,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step217895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217896⟩, True.intro⟩, step217897⟩, True.intro⟩, step217898⟩, True.intro⟩, step217899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140302 : Forces 13 101 11 [1,4,9,0,0,10,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140303 : Forces 13 101 11 [1,4,9,0,0,0,3,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step140304 : Forces 13 101 11 [1,4,9,0,0,0,3,0,7,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x44841c7962108)] ?_
  decide +kernel

theorem step79769 : Forces 13 101 10 [1,4,9,0,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step140299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140300⟩, step140301⟩, step140302⟩, True.intro⟩, step140303⟩, True.intro⟩, step140304⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
