import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42095 : Forces 13 101 9 [1,0,0,4,6,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step226774 : Forces 13 101 12 [1,8,0,4,6,0,7,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226775 : Forces 13 101 12 [1,8,11,4,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step319818 : Forces 13 101 13 [1,8,0,4,6,11,7,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step319819 : Forces 13 101 13 [1,8,12,4,6,11,7,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step388396 : Forces 13 101 14 [1,8,0,4,6,11,7,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388397 : Forces 13 101 14 [1,8,13,4,6,11,7,12,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step424987 : Forces 13 101 15 [1,8,0,4,6,11,7,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424988 : Forces 13 101 15 [1,8,14,4,6,11,7,12,13,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step424989 : Forces 13 101 15 [1,8,0,4,6,11,7,12,13,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388398 : Forces 13 101 14 [1,8,0,4,6,11,7,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step424987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388399 : Forces 13 101 14 [1,8,0,4,6,11,7,12,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step319820 : Forces 13 101 13 [1,8,0,4,6,11,7,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step388396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388398⟩, step388399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388400 : Forces 13 101 14 [1,8,0,4,6,11,7,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388401 : Forces 13 101 14 [1,8,13,4,6,11,7,0,12,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step424990 : Forces 13 101 15 [1,8,0,4,6,11,7,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424991 : Forces 13 101 15 [1,8,14,4,6,11,7,13,12,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step424992 : Forces 13 101 15 [1,8,0,4,6,11,7,13,12,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388402 : Forces 13 101 14 [1,8,0,4,6,11,7,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step424990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388403 : Forces 13 101 14 [1,8,0,4,6,11,7,0,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step319821 : Forces 13 101 13 [1,8,0,4,6,11,7,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step388400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388402⟩, True.intro⟩, step388403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319822 : Forces 13 101 13 [1,8,0,4,6,11,7,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226776 : Forces 13 101 12 [1,8,0,4,6,11,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step319818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319820⟩, step319821⟩, step319822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319823 : Forces 13 101 13 [1,8,0,4,6,0,7,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step319824 : Forces 13 101 13 [1,8,12,4,6,0,7,11,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step319825 : Forces 13 101 13 [1,8,0,4,6,12,7,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step388404 : Forces 13 101 14 [1,8,0,4,6,0,7,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388405 : Forces 13 101 14 [1,8,13,4,6,0,7,11,12,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step388406 : Forces 13 101 14 [1,8,0,4,6,13,7,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step388407 : Forces 13 101 14 [1,8,0,4,6,0,7,11,12,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step319826 : Forces 13 101 13 [1,8,0,4,6,0,7,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step388404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388405⟩, True.intro⟩, True.intro⟩, step388406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388408 : Forces 13 101 14 [1,8,0,4,6,0,7,11,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388409 : Forces 13 101 14 [1,8,13,4,6,0,7,11,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step424993 : Forces 13 101 15 [1,8,0,4,6,13,7,11,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424994 : Forces 13 101 15 [1,8,14,4,6,13,7,11,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step424995 : Forces 13 101 15 [1,8,0,4,6,13,7,11,14,12,3,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step388410 : Forces 13 101 14 [1,8,0,4,6,13,7,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step424993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424996 : Forces 13 101 15 [1,8,0,4,6,0,7,11,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424997 : Forces 13 101 15 [1,8,14,4,6,0,7,11,13,12,3,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step424998 : Forces 13 101 15 [1,8,0,4,6,14,7,11,13,12,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step388411 : Forces 13 101 14 [1,8,0,4,6,0,7,11,13,12,3,2] [] Required := by
  refine splitGap ?_ step424996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424997⟩, True.intro⟩, True.intro⟩, step424998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319827 : Forces 13 101 13 [1,8,0,4,6,0,7,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step388408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388409⟩, True.intro⟩, True.intro⟩, step388410⟩, True.intro⟩, True.intro⟩, step388411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226777 : Forces 13 101 12 [1,8,0,4,6,0,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step319823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319824⟩, True.intro⟩, True.intro⟩, step319825⟩, True.intro⟩, True.intro⟩, step319826⟩, step319827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319828 : Forces 13 101 13 [1,8,0,4,6,0,7,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319829 : Forces 13 101 13 [1,8,12,4,6,0,7,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388412 : Forces 13 101 14 [1,8,0,4,6,12,7,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388413 : Forces 13 101 14 [1,8,13,4,6,12,7,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step424999 : Forces 13 101 15 [1,8,0,4,6,12,7,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425000 : Forces 13 101 15 [1,8,14,4,6,12,7,13,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step425001 : Forces 13 101 15 [1,8,0,4,6,12,7,13,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step388414 : Forces 13 101 14 [1,8,0,4,6,12,7,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step424999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388415 : Forces 13 101 14 [1,8,0,4,6,12,7,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319830 : Forces 13 101 13 [1,8,0,4,6,12,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step388412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388414⟩, True.intro⟩, step388415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388416 : Forces 13 101 14 [1,8,0,4,6,0,7,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388417 : Forces 13 101 14 [1,8,13,4,6,0,7,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step388418 : Forces 13 101 14 [1,8,0,4,6,13,7,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step425002 : Forces 13 101 15 [1,8,0,4,6,0,7,12,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425003 : Forces 13 101 15 [1,8,14,4,6,0,7,12,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step425004 : Forces 13 101 15 [1,8,0,4,6,14,7,12,11,13,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step388419 : Forces 13 101 14 [1,8,0,4,6,0,7,12,11,13,3,2] [] Required := by
  refine splitGap ?_ step425002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425003⟩, True.intro⟩, True.intro⟩, step425004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319831 : Forces 13 101 13 [1,8,0,4,6,0,7,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step388416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388417⟩, True.intro⟩, True.intro⟩, step388418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388420 : Forces 13 101 14 [1,8,0,4,6,0,7,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388421 : Forces 13 101 14 [1,8,13,4,6,0,7,0,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388422 : Forces 13 101 14 [1,8,0,4,6,13,7,0,11,12,3,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step425005 : Forces 13 101 15 [1,8,0,4,6,0,7,13,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425006 : Forces 13 101 15 [1,8,14,4,6,0,7,13,11,12,3,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step425007 : Forces 13 101 15 [1,8,0,4,6,14,7,13,11,12,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step388423 : Forces 13 101 14 [1,8,0,4,6,0,7,13,11,12,3,2] [] Required := by
  refine splitGap ?_ step425005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425006⟩, True.intro⟩, True.intro⟩, step425007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319832 : Forces 13 101 13 [1,8,0,4,6,0,7,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step388420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388421⟩, True.intro⟩, True.intro⟩, step388422⟩, True.intro⟩, step388423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226778 : Forces 13 101 12 [1,8,0,4,6,0,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319829⟩, True.intro⟩, True.intro⟩, step319830⟩, True.intro⟩, step319831⟩, True.intro⟩, step319832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319833 : Forces 13 101 13 [1,8,0,4,6,0,7,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319834 : Forces 13 101 13 [1,8,12,4,6,0,7,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step388424 : Forces 13 101 14 [1,8,0,4,6,12,7,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step388425 : Forces 13 101 14 [1,8,13,4,6,12,7,0,0,11,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step441773 : Forces 13 101 16 [1,8,0,4,6,12,7,13,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441774 : Forces 13 101 16 [1,8,15,4,6,12,7,13,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step441775 : Forces 13 101 16 [1,8,0,4,6,12,7,13,15,11,3,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step425008 : Forces 13 101 15 [1,8,0,4,6,12,7,13,0,11,3,2] [] Required := by
  refine splitGap ?_ step441773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388426 : Forces 13 101 14 [1,8,0,4,6,12,7,13,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425008
  decide +kernel

theorem step388427 : Forces 13 101 14 [1,8,0,4,6,12,7,0,13,11,3,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step319835 : Forces 13 101 13 [1,8,0,4,6,12,7,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step388424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388426⟩, step388427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388428 : Forces 13 101 14 [1,8,0,4,6,0,7,12,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388429 : Forces 13 101 14 [1,8,13,4,6,0,7,12,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x6494a04a4e4473143188)] ?_
  decide +kernel

theorem step388430 : Forces 13 101 14 [1,8,0,4,6,13,7,12,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step441776 : Forces 13 101 16 [1,8,0,4,6,0,7,12,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441777 : Forces 13 101 16 [1,8,15,4,6,0,7,12,13,11,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step441778 : Forces 13 101 16 [1,8,0,4,6,15,7,12,13,11,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step425009 : Forces 13 101 15 [1,8,0,4,6,0,7,12,13,11,3,2] [] Required := by
  refine splitGap ?_ step441776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441777⟩, True.intro⟩, True.intro⟩, step441778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388431 : Forces 13 101 14 [1,8,0,4,6,0,7,12,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425009
  decide +kernel

theorem step319836 : Forces 13 101 13 [1,8,0,4,6,0,7,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step388428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388429⟩, True.intro⟩, True.intro⟩, step388430⟩, True.intro⟩, True.intro⟩, step388431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388432 : Forces 13 101 14 [1,8,0,4,6,0,7,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388433 : Forces 13 101 14 [1,8,13,4,6,0,7,0,12,11,3,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step388434 : Forces 13 101 14 [1,8,0,4,6,13,7,0,12,11,3,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step441779 : Forces 13 101 16 [1,8,0,4,6,0,7,13,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441780 : Forces 13 101 16 [1,8,15,4,6,0,7,13,12,11,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step441781 : Forces 13 101 16 [1,8,0,4,6,15,7,13,12,11,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step425010 : Forces 13 101 15 [1,8,0,4,6,0,7,13,12,11,3,2] [] Required := by
  refine splitGap ?_ step441779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441780⟩, True.intro⟩, True.intro⟩, step441781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388435 : Forces 13 101 14 [1,8,0,4,6,0,7,13,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425010
  decide +kernel

theorem step319837 : Forces 13 101 13 [1,8,0,4,6,0,7,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step388432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388433⟩, True.intro⟩, True.intro⟩, step388434⟩, True.intro⟩, step388435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226779 : Forces 13 101 12 [1,8,0,4,6,0,7,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step319833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319834⟩, True.intro⟩, True.intro⟩, step319835⟩, True.intro⟩, step319836⟩, step319837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148792 : Forces 13 101 11 [1,8,0,4,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226775⟩, True.intro⟩, True.intro⟩, step226776⟩, True.intro⟩, step226777⟩, step226778⟩, step226779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87050 : Forces 13 101 10 [1,8,0,4,6,0,7,0,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step148792
  decide +kernel

theorem step42096 : Forces 13 101 9 [1,8,0,4,6,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87050
  decide +kernel

theorem step42097 : Forces 13 101 9 [1,0,8,4,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step42098 : Forces 13 101 9 [1,0,0,4,6,8,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(472,p 0x32cb2620e250612828841079a3082),(188,p 0x32caa4a0e25061082884107962882),(221,p 0x65344841c48a1082),(566,p 0x194c842048a1082),(220,p 0x194c842038a1082),(880,p 0x25290a1082)] ?_
  decide +kernel

theorem step42099 : Forces 13 101 9 [1,0,0,4,6,0,7,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step87051 : Forces 13 101 10 [1,0,0,4,6,0,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step87052 : Forces 13 101 10 [1,9,0,4,6,0,7,0,8,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step87053 : Forces 13 101 10 [1,0,9,4,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87054 : Forces 13 101 10 [1,0,0,4,6,9,7,0,8,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step87055 : Forces 13 101 10 [1,0,0,4,6,0,7,9,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step87056 : Forces 13 101 10 [1,0,0,4,6,0,7,0,8,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x5c941c78e62873105922082),(1,p 0x26420e3c631448a1082),(1,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step42100 : Forces 13 101 9 [1,0,0,4,6,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87052⟩, step87053⟩, True.intro⟩, True.intro⟩, step87054⟩, True.intro⟩, step87055⟩, True.intro⟩, step87056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42101 : Forces 13 101 9 [1,0,0,4,6,0,7,0,0,8,3,2] [] Required := by
  refine priced 9998 [(571,p 0x1964b41c89062883106962882),(286,p 0x194c841c88e62873105922082),(143,p 0x194c841c78e628631058e1882),(1571,p 0x990840631838a1082)] ?_
  decide +kernel

theorem step19086 : Forces 13 101 8 [1,0,0,4,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42096⟩, step42097⟩, True.intro⟩, True.intro⟩, step42098⟩, True.intro⟩, step42099⟩, step42100⟩, step42101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42102 : Forces 13 101 9 [1,0,0,4,6,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step226780 : Forces 13 101 12 [1,8,0,4,6,0,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step226781 : Forces 13 101 12 [1,8,11,4,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step226782 : Forces 13 101 12 [1,8,0,4,6,11,0,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step319838 : Forces 13 101 13 [1,8,0,4,6,0,11,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step319839 : Forces 13 101 13 [1,8,12,4,6,0,11,7,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step319840 : Forces 13 101 13 [1,8,0,4,6,12,11,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step388436 : Forces 13 101 14 [1,8,0,4,6,0,11,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388437 : Forces 13 101 14 [1,8,13,4,6,0,11,7,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52089062873103186)] ?_
  decide +kernel

theorem step388438 : Forces 13 101 14 [1,8,0,4,6,13,11,7,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388439 : Forces 13 101 14 [1,8,0,4,6,0,11,7,12,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step319841 : Forces 13 101 13 [1,8,0,4,6,0,11,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step388436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388437⟩, True.intro⟩, True.intro⟩, step388438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388440 : Forces 13 101 14 [1,8,0,4,6,0,11,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388441 : Forces 13 101 14 [1,8,13,4,6,0,11,7,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step425011 : Forces 13 101 15 [1,8,0,4,6,13,11,7,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425012 : Forces 13 101 15 [1,8,14,4,6,13,11,7,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step425013 : Forces 13 101 15 [1,8,0,4,6,13,11,7,14,12,3,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step388442 : Forces 13 101 14 [1,8,0,4,6,13,11,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step425011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425014 : Forces 13 101 15 [1,8,0,4,6,0,11,7,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425015 : Forces 13 101 15 [1,8,14,4,6,0,11,7,13,12,3,2] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step425016 : Forces 13 101 15 [1,8,0,4,6,14,11,7,13,12,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step388443 : Forces 13 101 14 [1,8,0,4,6,0,11,7,13,12,3,2] [] Required := by
  refine splitGap ?_ step425014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425015⟩, True.intro⟩, True.intro⟩, step425016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319842 : Forces 13 101 13 [1,8,0,4,6,0,11,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step388440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388441⟩, True.intro⟩, True.intro⟩, step388442⟩, True.intro⟩, True.intro⟩, step388443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226783 : Forces 13 101 12 [1,8,0,4,6,0,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step319838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319839⟩, True.intro⟩, True.intro⟩, step319840⟩, True.intro⟩, True.intro⟩, step319841⟩, step319842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226784 : Forces 13 101 12 [1,8,0,4,6,0,0,7,11,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c8314418834518828c2),(527,p 0x19314918a41344831439882c518828c2)] ?_
  decide +kernel

theorem step319843 : Forces 13 101 13 [1,8,0,4,6,0,0,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step319844 : Forces 13 101 13 [1,8,12,4,6,0,0,7,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319845 : Forces 13 101 13 [1,8,0,4,6,12,0,7,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839439c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step388444 : Forces 13 101 14 [1,8,0,4,6,0,12,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388445 : Forces 13 101 14 [1,8,13,4,6,0,12,7,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98940949c89062873103186)] ?_
  decide +kernel

theorem step388446 : Forces 13 101 14 [1,8,0,4,6,13,12,7,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step388447 : Forces 13 101 14 [1,8,0,4,6,0,12,7,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step319846 : Forces 13 101 13 [1,8,0,4,6,0,12,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step388444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388445⟩, True.intro⟩, True.intro⟩, step388446⟩, True.intro⟩, True.intro⟩, step388447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319847 : Forces 13 101 13 [1,8,0,4,6,0,0,7,12,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x13448314398834518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step226785 : Forces 13 101 12 [1,8,0,4,6,0,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step319843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319844⟩, True.intro⟩, True.intro⟩, step319845⟩, step319846⟩, True.intro⟩, step319847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148793 : Forces 13 101 11 [1,8,0,4,6,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226781⟩, True.intro⟩, True.intro⟩, step226782⟩, step226783⟩, True.intro⟩, step226784⟩, step226785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87057 : Forces 13 101 10 [1,8,0,4,6,0,0,7,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step148793
  decide +kernel

theorem step42103 : Forces 13 101 9 [1,8,0,4,6,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87057
  decide +kernel

theorem step42104 : Forces 13 101 9 [1,0,8,4,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step42105 : Forces 13 101 9 [1,0,0,4,6,8,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x32c98941324e61072883906962882),(513,p 0x32c98941320e61072873905962882),(256,p 0x324a5244739838a1082)] ?_
  decide +kernel

theorem step42106 : Forces 13 101 9 [1,0,0,4,6,0,8,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step42107 : Forces 13 101 9 [1,0,0,4,6,0,0,7,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42108 : Forces 13 101 9 [1,0,0,4,6,0,0,7,0,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x1931282689062883106962882),(1,p 0x4a521ce70a1082)] ?_
  decide +kernel

theorem step19087 : Forces 13 101 8 [1,0,0,4,6,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42103⟩, step42104⟩, True.intro⟩, True.intro⟩, step42105⟩, step42106⟩, True.intro⟩, step42107⟩, step42108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42109 : Forces 13 101 9 [1,0,0,4,6,0,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step226786 : Forces 13 101 12 [1,8,0,4,6,0,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step226787 : Forces 13 101 12 [1,8,11,4,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step319848 : Forces 13 101 13 [1,8,0,4,6,11,0,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step319849 : Forces 13 101 13 [1,8,12,4,6,11,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step388448 : Forces 13 101 14 [1,8,0,4,6,11,12,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388449 : Forces 13 101 14 [1,8,13,4,6,11,12,0,7,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step425017 : Forces 13 101 15 [1,8,0,4,6,11,12,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425018 : Forces 13 101 15 [1,8,14,4,6,11,12,13,7,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step425019 : Forces 13 101 15 [1,8,0,4,6,11,12,13,7,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388450 : Forces 13 101 14 [1,8,0,4,6,11,12,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step425017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388451 : Forces 13 101 14 [1,8,0,4,6,11,12,0,7,13,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step319850 : Forces 13 101 13 [1,8,0,4,6,11,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step388448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388450⟩, True.intro⟩, step388451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388452 : Forces 13 101 14 [1,8,0,4,6,11,0,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388453 : Forces 13 101 14 [1,8,13,4,6,11,0,12,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step425020 : Forces 13 101 15 [1,8,0,4,6,11,13,12,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425021 : Forces 13 101 15 [1,8,14,4,6,11,13,12,7,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step425022 : Forces 13 101 15 [1,8,0,4,6,11,13,12,7,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step388454 : Forces 13 101 14 [1,8,0,4,6,11,13,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step425020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388455 : Forces 13 101 14 [1,8,0,4,6,11,0,12,7,13,3,2] [] Required := by
  refine priced 10 [(1,p 0x990730839439c834518828c2)] ?_
  decide +kernel

theorem step319851 : Forces 13 101 13 [1,8,0,4,6,11,0,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step388452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388454⟩, True.intro⟩, True.intro⟩, step388455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319852 : Forces 13 101 13 [1,8,0,4,6,11,0,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226788 : Forces 13 101 12 [1,8,0,4,6,11,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step319848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319850⟩, step319851⟩, True.intro⟩, step319852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319853 : Forces 13 101 13 [1,8,0,4,6,0,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319854 : Forces 13 101 13 [1,8,12,4,6,0,11,0,7,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388456 : Forces 13 101 14 [1,8,0,4,6,12,11,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388457 : Forces 13 101 14 [1,8,13,4,6,12,11,0,7,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step425023 : Forces 13 101 15 [1,8,0,4,6,12,11,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425024 : Forces 13 101 15 [1,8,14,4,6,12,11,13,7,0,3,2] [] Required := by
  refine collision 2 5 6 8 24 ?_
  decide +kernel

theorem step425025 : Forces 13 101 15 [1,8,0,4,6,12,11,13,7,14,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step388458 : Forces 13 101 14 [1,8,0,4,6,12,11,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step425023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388459 : Forces 13 101 14 [1,8,0,4,6,12,11,0,7,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319855 : Forces 13 101 13 [1,8,0,4,6,12,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step388456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388458⟩, True.intro⟩, step388459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388460 : Forces 13 101 14 [1,8,0,4,6,0,11,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388461 : Forces 13 101 14 [1,8,13,4,6,0,11,12,7,0,3,2] [] Required := by
  refine collision 2 5 6 8 23 ?_
  decide +kernel

theorem step388462 : Forces 13 101 14 [1,8,0,4,6,13,11,12,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388463 : Forces 13 101 14 [1,8,0,4,6,0,11,12,7,13,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step319856 : Forces 13 101 13 [1,8,0,4,6,0,11,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step388460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388461⟩, True.intro⟩, True.intro⟩, step388462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319857 : Forces 13 101 13 [1,8,0,4,6,0,11,0,7,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x324a0e44731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step226789 : Forces 13 101 12 [1,8,0,4,6,0,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step319853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319854⟩, True.intro⟩, True.intro⟩, step319855⟩, True.intro⟩, step319856⟩, True.intro⟩, step319857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319858 : Forces 13 101 13 [1,8,0,4,6,0,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step319859 : Forces 13 101 13 [1,8,12,4,6,0,0,11,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step319860 : Forces 13 101 13 [1,8,0,4,6,12,0,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step388464 : Forces 13 101 14 [1,8,0,4,6,0,12,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388465 : Forces 13 101 14 [1,8,13,4,6,0,12,11,7,0,3,2] [] Required := by
  refine collision 2 5 6 8 23 ?_
  decide +kernel

theorem step388466 : Forces 13 101 14 [1,8,0,4,6,13,12,11,7,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step388467 : Forces 13 101 14 [1,8,0,4,6,0,12,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step319861 : Forces 13 101 13 [1,8,0,4,6,0,12,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step388464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388465⟩, True.intro⟩, True.intro⟩, step388466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319862 : Forces 13 101 13 [1,8,0,4,6,0,0,11,7,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x13447314398834518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step226790 : Forces 13 101 12 [1,8,0,4,6,0,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step319858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319859⟩, True.intro⟩, True.intro⟩, step319860⟩, step319861⟩, True.intro⟩, True.intro⟩, step319862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226791 : Forces 13 101 12 [1,8,0,4,6,0,0,0,7,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x653447314398834518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step148794 : Forces 13 101 11 [1,8,0,4,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step226786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226787⟩, True.intro⟩, True.intro⟩, step226788⟩, step226789⟩, step226790⟩, True.intro⟩, step226791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87058 : Forces 13 101 10 [1,8,0,4,6,0,0,0,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step148794
  decide +kernel

theorem step42110 : Forces 13 101 9 [1,8,0,4,6,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87058
  decide +kernel

theorem step42111 : Forces 13 101 9 [1,0,8,4,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step42112 : Forces 13 101 9 [1,0,0,4,6,8,0,0,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32629265324e61072873906962882),(1,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step87059 : Forces 13 101 10 [1,0,0,4,6,0,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step87060 : Forces 13 101 10 [1,9,0,4,6,0,8,0,7,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step87061 : Forces 13 101 10 [1,0,9,4,6,0,8,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87062 : Forces 13 101 10 [1,0,0,4,6,9,8,0,7,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step87063 : Forces 13 101 10 [1,0,0,4,6,0,8,9,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step87064 : Forces 13 101 10 [1,0,0,4,6,0,8,0,7,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x5c941c78e62873105922082),(1,p 0x26420e3c631448a1082),(1,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step42113 : Forces 13 101 9 [1,0,0,4,6,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87060⟩, step87061⟩, True.intro⟩, True.intro⟩, step87062⟩, True.intro⟩, step87063⟩, True.intro⟩, step87064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42114 : Forces 13 101 9 [1,0,0,4,6,0,0,8,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42115 : Forces 13 101 9 [1,0,0,4,6,0,0,0,7,8,3,2] [] Required := by
  refine priced 10000 [(789,p 0xca688e62873106962882),(264,p 0x9a278e628731058e1882),(789,p 0x4d134631438a1082),(526,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step19088 : Forces 13 101 8 [1,0,0,4,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42110⟩, step42111⟩, True.intro⟩, True.intro⟩, step42112⟩, step42113⟩, step42114⟩, True.intro⟩, step42115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19089 : Forces 13 101 8 [1,0,0,4,6,0,0,0,0,7,3,2] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step19090 : Forces 13 101 8 [1,0,0,4,0,6,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step87065 : Forces 13 101 10 [1,7,0,4,0,6,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step87066 : Forces 13 101 10 [1,7,9,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

end Pure13L101
