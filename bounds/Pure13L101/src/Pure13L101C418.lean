import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step112397 : Forces 13 101 11 [1,5,0,0,0,8,0,2,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112398 : Forces 13 101 11 [1,5,10,0,0,8,0,2,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step179990 : Forces 13 101 12 [1,5,0,10,0,8,0,2,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179991 : Forces 13 101 12 [1,5,11,10,0,8,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step357423 : Forces 13 101 14 [1,5,0,10,11,8,0,2,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357424 : Forces 13 101 14 [1,5,13,10,11,8,0,2,0,9,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357425 : Forces 13 101 14 [1,5,0,10,11,8,13,2,0,9,3,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step357426 : Forces 13 101 14 [1,5,0,10,11,8,0,2,13,9,3,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step267887 : Forces 13 101 13 [1,5,0,10,11,8,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step357423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357425⟩, True.intro⟩, step357426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179992 : Forces 13 101 12 [1,5,0,10,11,8,0,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267887
  decide +kernel

theorem step408117 : Forces 13 101 15 [1,5,0,10,0,8,11,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408118 : Forces 13 101 15 [1,5,14,10,0,8,11,2,0,9,3,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step433847 : Forces 13 101 16 [1,5,0,10,14,8,11,2,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433848 : Forces 13 101 16 [1,5,15,10,14,8,11,2,0,9,3,4] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step433849 : Forces 13 101 16 [1,5,0,10,14,8,11,2,15,9,3,4] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step408119 : Forces 13 101 15 [1,5,0,10,14,8,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step433847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408120 : Forces 13 101 15 [1,5,0,10,0,8,11,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357427 : Forces 13 101 14 [1,5,0,10,0,8,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408118⟩, True.intro⟩, step408119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267888 : Forces 13 101 13 [1,5,0,10,0,8,11,2,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step357427
  decide +kernel

theorem step179993 : Forces 13 101 12 [1,5,0,10,0,8,11,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267888
  decide +kernel

theorem step179994 : Forces 13 101 12 [1,5,0,10,0,8,0,2,11,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112399 : Forces 13 101 11 [1,5,0,10,0,8,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step179990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179991⟩, True.intro⟩, step179992⟩, True.intro⟩, step179993⟩, True.intro⟩, step179994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179995 : Forces 13 101 12 [1,5,0,0,10,8,0,2,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step179996 : Forces 13 101 12 [1,5,11,0,10,8,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step357428 : Forces 13 101 14 [1,5,0,11,10,8,0,2,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357429 : Forces 13 101 14 [1,5,13,11,10,8,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step357430 : Forces 13 101 14 [1,5,0,11,10,8,13,2,0,9,3,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step357431 : Forces 13 101 14 [1,5,0,11,10,8,0,2,13,9,3,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step267889 : Forces 13 101 13 [1,5,0,11,10,8,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step357428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357430⟩, True.intro⟩, step357431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179997 : Forces 13 101 12 [1,5,0,11,10,8,0,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267889
  decide +kernel

theorem step179998 : Forces 13 101 12 [1,5,0,0,10,8,11,2,0,9,3,4] [] Required := by
  refine priced 10006 [(455,p 0x64c4a0624e252612929134518828c2),(1818,p 0x992940b1c318818c2),(909,p 0x2108)] ?_
  decide +kernel

theorem step179999 : Forces 13 101 12 [1,5,0,0,10,8,0,2,11,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step112400 : Forces 13 101 11 [1,5,0,0,10,8,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step179995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179996⟩, step179997⟩, True.intro⟩, True.intro⟩, step179998⟩, True.intro⟩, step179999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112401 : Forces 13 101 11 [1,5,0,0,0,8,10,2,0,9,3,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step112402 : Forces 13 101 11 [1,5,0,0,0,8,0,2,10,9,3,4] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step59830 : Forces 13 101 10 [1,5,0,0,0,8,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step112397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112398⟩, step112399⟩, step112400⟩, True.intro⟩, step112401⟩, True.intro⟩, step112402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59831 : Forces 13 101 10 [1,5,0,0,0,0,8,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step59832 : Forces 13 101 10 [1,5,9,0,0,0,8,2,0,0,3,4] [] Required := by
  refine priced 10000 [(1143,p 0x32992940949c89a58841842082102),(571,p 0x6532528226922106),(857,p 0x194c94a06962108),(1429,p 0x154c94a06962108),(857,p 0x5494a46962108)] ?_
  decide +kernel

theorem step180000 : Forces 13 101 12 [1,5,0,9,0,0,8,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180001 : Forces 13 101 12 [1,5,11,9,0,0,8,2,0,0,3,4] [] Required := by
  refine priced 10002 [(345,p 0x1964c4a05a4e4d118a40a51852882942),(1724,p 0x32992940949c89a2948),(345,p 0x194c94a06962948)] ?_
  decide +kernel

theorem step267890 : Forces 13 101 13 [1,5,0,9,11,0,8,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357432 : Forces 13 101 14 [1,5,12,9,11,0,8,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357433 : Forces 13 101 14 [1,5,12,9,11,13,8,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step408121 : Forces 13 101 15 [1,5,12,9,11,0,8,2,13,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step408122 : Forces 13 101 15 [1,5,12,9,11,14,8,2,13,0,3,4] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step408123 : Forces 13 101 15 [1,5,12,9,11,0,8,2,13,14,3,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step357434 : Forces 13 101 14 [1,5,12,9,11,0,8,2,13,0,3,4] [] Required := by
  refine splitGap ?_ step408121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357435 : Forces 13 101 14 [1,5,12,9,11,0,8,2,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267891 : Forces 13 101 13 [1,5,12,9,11,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357433⟩, True.intro⟩, True.intro⟩, step357434⟩, step357435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267892 : Forces 13 101 13 [1,5,0,9,11,12,8,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step267893 : Forces 13 101 13 [1,5,0,9,11,0,8,2,12,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step357436 : Forces 13 101 14 [1,5,0,9,11,0,8,2,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357437 : Forces 13 101 14 [1,5,13,9,11,0,8,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408124 : Forces 13 101 15 [1,5,0,9,11,13,8,2,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408125 : Forces 13 101 15 [1,5,14,9,11,13,8,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408126 : Forces 13 101 15 [1,5,0,9,11,13,8,2,14,12,3,4] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step357438 : Forces 13 101 14 [1,5,0,9,11,13,8,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step408124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357439 : Forces 13 101 14 [1,5,0,9,11,0,8,2,13,12,3,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267894 : Forces 13 101 13 [1,5,0,9,11,0,8,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step357436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357437⟩, True.intro⟩, True.intro⟩, step357438⟩, True.intro⟩, True.intro⟩, step357439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180002 : Forces 13 101 12 [1,5,0,9,11,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267891⟩, True.intro⟩, True.intro⟩, step267892⟩, True.intro⟩, True.intro⟩, step267893⟩, step267894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267895 : Forces 13 101 13 [1,5,0,9,0,11,8,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step267896 : Forces 13 101 13 [1,5,12,9,0,11,8,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step267897 : Forces 13 101 13 [1,5,0,9,12,11,8,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step357440 : Forces 13 101 14 [1,5,0,9,0,11,8,2,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357441 : Forces 13 101 14 [1,5,13,9,0,11,8,2,12,0,3,4] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step357442 : Forces 13 101 14 [1,5,0,9,13,11,8,2,12,0,3,4] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step357443 : Forces 13 101 14 [1,5,0,9,0,11,8,2,12,13,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step267898 : Forces 13 101 13 [1,5,0,9,0,11,8,2,12,0,3,4] [] Required := by
  refine splitGap ?_ step357440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357441⟩, True.intro⟩, step357442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267899 : Forces 13 101 13 [1,5,0,9,0,11,8,2,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180003 : Forces 13 101 12 [1,5,0,9,0,11,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267896⟩, True.intro⟩, step267897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267898⟩, step267899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180004 : Forces 13 101 12 [1,5,0,9,0,0,8,2,11,0,3,4] [] Required := by
  refine priced 10004 [(328,p 0x19314918a40c51c9a239482c518828c2),(164,p 0x19314918a40b51c9a239482c518828c2),(328,p 0x19314918a40b51c9a231482c418820c2),(164,p 0x64a52489a294824418820c2),(2295,p 0x34529418c6)] ?_
  decide +kernel

theorem step267900 : Forces 13 101 13 [1,5,0,9,0,0,8,2,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step267901 : Forces 13 101 13 [1,5,12,9,0,0,8,2,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357444 : Forces 13 101 14 [1,5,0,9,12,0,8,2,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357445 : Forces 13 101 14 [1,5,13,9,12,0,8,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357446 : Forces 13 101 14 [1,5,0,9,12,13,8,2,0,11,3,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step357447 : Forces 13 101 14 [1,5,0,9,12,0,8,2,13,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step267902 : Forces 13 101 13 [1,5,0,9,12,0,8,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step357444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357445⟩, True.intro⟩, True.intro⟩, step357446⟩, True.intro⟩, True.intro⟩, step357447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357448 : Forces 13 101 14 [1,5,0,9,0,12,8,2,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357449 : Forces 13 101 14 [1,5,13,9,0,12,8,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357450 : Forces 13 101 14 [1,5,0,9,13,12,8,2,0,11,3,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step357451 : Forces 13 101 14 [1,5,0,9,0,12,8,2,13,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step267903 : Forces 13 101 13 [1,5,0,9,0,12,8,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step357448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357449⟩, True.intro⟩, step357450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267904 : Forces 13 101 13 [1,5,0,9,0,0,8,2,12,11,3,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180005 : Forces 13 101 12 [1,5,0,9,0,0,8,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step267900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267901⟩, True.intro⟩, step267902⟩, step267903⟩, True.intro⟩, True.intro⟩, step267904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112403 : Forces 13 101 11 [1,5,0,9,0,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180001⟩, True.intro⟩, step180002⟩, step180003⟩, True.intro⟩, True.intro⟩, step180004⟩, step180005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59833 : Forces 13 101 10 [1,5,0,9,0,0,8,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step112403
  decide +kernel

theorem step180006 : Forces 13 101 12 [1,5,0,0,9,0,8,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267905 : Forces 13 101 13 [1,5,11,0,9,0,8,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step357452 : Forces 13 101 14 [1,5,11,12,9,0,8,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357453 : Forces 13 101 14 [1,5,11,12,9,13,8,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357454 : Forces 13 101 14 [1,5,11,12,9,0,8,2,13,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step357455 : Forces 13 101 14 [1,5,11,12,9,0,8,2,0,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step267906 : Forces 13 101 13 [1,5,11,12,9,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357453⟩, True.intro⟩, True.intro⟩, step357454⟩, step357455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357456 : Forces 13 101 14 [1,5,11,0,9,12,8,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step357457 : Forces 13 101 14 [1,5,11,13,9,12,8,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step408127 : Forces 13 101 15 [1,5,11,0,9,12,8,2,13,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408128 : Forces 13 101 15 [1,5,11,14,9,12,8,2,13,0,3,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408129 : Forces 13 101 15 [1,5,11,0,9,12,8,2,13,14,3,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step357458 : Forces 13 101 14 [1,5,11,0,9,12,8,2,13,0,3,4] [] Required := by
  refine splitGap ?_ step408127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357459 : Forces 13 101 14 [1,5,11,0,9,12,8,2,0,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step267907 : Forces 13 101 13 [1,5,11,0,9,12,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357458⟩, step357459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267908 : Forces 13 101 13 [1,5,11,0,9,0,8,2,12,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step357460 : Forces 13 101 14 [1,5,11,0,9,0,8,2,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408130 : Forces 13 101 15 [1,5,11,13,9,0,8,2,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408131 : Forces 13 101 15 [1,5,11,13,9,14,8,2,0,12,3,4] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step408132 : Forces 13 101 15 [1,5,11,13,9,0,8,2,14,12,3,4] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step357461 : Forces 13 101 14 [1,5,11,13,9,0,8,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step408130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408131⟩, True.intro⟩, True.intro⟩, step408132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357462 : Forces 13 101 14 [1,5,11,0,9,13,8,2,0,12,3,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step357463 : Forces 13 101 14 [1,5,11,0,9,0,8,2,13,12,3,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267909 : Forces 13 101 13 [1,5,11,0,9,0,8,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step357460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357461⟩, True.intro⟩, step357462⟩, True.intro⟩, True.intro⟩, step357463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180007 : Forces 13 101 12 [1,5,11,0,9,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267906⟩, True.intro⟩, step267907⟩, True.intro⟩, True.intro⟩, step267908⟩, step267909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267910 : Forces 13 101 13 [1,5,0,11,9,0,8,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357464 : Forces 13 101 14 [1,5,12,11,9,0,8,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357465 : Forces 13 101 14 [1,5,12,11,9,13,8,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357466 : Forces 13 101 14 [1,5,12,11,9,0,8,2,13,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step357467 : Forces 13 101 14 [1,5,12,11,9,0,8,2,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267911 : Forces 13 101 13 [1,5,12,11,9,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357465⟩, True.intro⟩, True.intro⟩, step357466⟩, step357467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267912 : Forces 13 101 13 [1,5,0,11,9,12,8,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step267913 : Forces 13 101 13 [1,5,0,11,9,0,8,2,12,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step357468 : Forces 13 101 14 [1,5,0,11,9,0,8,2,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357469 : Forces 13 101 14 [1,5,13,11,9,0,8,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408133 : Forces 13 101 15 [1,5,0,11,9,13,8,2,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408134 : Forces 13 101 15 [1,5,14,11,9,13,8,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408135 : Forces 13 101 15 [1,5,0,11,9,13,8,2,14,12,3,4] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step357470 : Forces 13 101 14 [1,5,0,11,9,13,8,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step408133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357471 : Forces 13 101 14 [1,5,0,11,9,0,8,2,13,12,3,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267914 : Forces 13 101 13 [1,5,0,11,9,0,8,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step357468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357469⟩, True.intro⟩, True.intro⟩, step357470⟩, True.intro⟩, True.intro⟩, step357471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180008 : Forces 13 101 12 [1,5,0,11,9,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267911⟩, True.intro⟩, True.intro⟩, step267912⟩, True.intro⟩, True.intro⟩, step267913⟩, step267914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267915 : Forces 13 101 13 [1,5,0,0,9,11,8,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step357472 : Forces 13 101 14 [1,5,12,0,9,11,8,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step357473 : Forces 13 101 14 [1,5,12,13,9,11,8,2,0,0,3,4] [] Required := by
  refine collision 1 4 4 8 30 ?_
  decide +kernel

theorem step408136 : Forces 13 101 15 [1,5,12,0,9,11,8,2,13,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408137 : Forces 13 101 15 [1,5,12,14,9,11,8,2,13,0,3,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408138 : Forces 13 101 15 [1,5,12,0,9,11,8,2,13,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step357474 : Forces 13 101 14 [1,5,12,0,9,11,8,2,13,0,3,4] [] Required := by
  refine splitGap ?_ step408136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357475 : Forces 13 101 14 [1,5,12,0,9,11,8,2,0,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267916 : Forces 13 101 13 [1,5,12,0,9,11,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357474⟩, step357475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267917 : Forces 13 101 13 [1,5,0,12,9,11,8,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step267918 : Forces 13 101 13 [1,5,0,0,9,11,8,2,12,0,3,4] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step267919 : Forces 13 101 13 [1,5,0,0,9,11,8,2,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180009 : Forces 13 101 12 [1,5,0,0,9,11,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267916⟩, step267917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267918⟩, step267919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180010 : Forces 13 101 12 [1,5,0,0,9,0,8,2,11,0,3,4] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c99262912c518828c2),(769,p 0x294a0e63091c318818c2),(770,p 0x1218c6)] ?_
  decide +kernel

theorem step267920 : Forces 13 101 13 [1,5,0,0,9,0,8,2,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267921 : Forces 13 101 13 [1,5,12,0,9,0,8,2,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357476 : Forces 13 101 14 [1,5,0,12,9,0,8,2,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357477 : Forces 13 101 14 [1,5,13,12,9,0,8,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357478 : Forces 13 101 14 [1,5,0,12,9,13,8,2,0,11,3,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step357479 : Forces 13 101 14 [1,5,0,12,9,0,8,2,13,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step267922 : Forces 13 101 13 [1,5,0,12,9,0,8,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step357476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357477⟩, True.intro⟩, True.intro⟩, step357478⟩, True.intro⟩, True.intro⟩, step357479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357480 : Forces 13 101 14 [1,5,0,0,9,12,8,2,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357481 : Forces 13 101 14 [1,5,13,0,9,12,8,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357482 : Forces 13 101 14 [1,5,0,13,9,12,8,2,0,11,3,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step357483 : Forces 13 101 14 [1,5,0,0,9,12,8,2,13,11,3,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step267923 : Forces 13 101 13 [1,5,0,0,9,12,8,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step357480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357481⟩, step357482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267924 : Forces 13 101 13 [1,5,0,0,9,0,8,2,12,11,3,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180011 : Forces 13 101 12 [1,5,0,0,9,0,8,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step267920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267921⟩, step267922⟩, True.intro⟩, step267923⟩, True.intro⟩, True.intro⟩, step267924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112404 : Forces 13 101 11 [1,5,0,0,9,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180007⟩, step180008⟩, True.intro⟩, step180009⟩, True.intro⟩, True.intro⟩, step180010⟩, step180011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59834 : Forces 13 101 10 [1,5,0,0,9,0,8,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step112404
  decide +kernel

theorem step180012 : Forces 13 101 12 [1,5,0,0,0,9,8,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step180013 : Forces 13 101 12 [1,5,11,0,0,9,8,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step267925 : Forces 13 101 13 [1,5,0,11,0,9,8,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step267926 : Forces 13 101 13 [1,5,12,11,0,9,8,2,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step357484 : Forces 13 101 14 [1,5,0,11,12,9,8,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357485 : Forces 13 101 14 [1,5,13,11,12,9,8,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step357486 : Forces 13 101 14 [1,5,0,11,12,9,8,2,13,0,3,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408139 : Forces 13 101 15 [1,5,0,11,12,9,8,2,0,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408140 : Forces 13 101 15 [1,5,14,11,12,9,8,2,0,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step408141 : Forces 13 101 15 [1,5,0,11,12,9,8,2,14,13,3,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357487 : Forces 13 101 14 [1,5,0,11,12,9,8,2,0,13,3,4] [] Required := by
  refine splitGap ?_ step408139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267927 : Forces 13 101 13 [1,5,0,11,12,9,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357486⟩, step357487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267928 : Forces 13 101 13 [1,5,0,11,0,9,8,2,12,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c524629029472231482c418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step267929 : Forces 13 101 13 [1,5,0,11,0,9,8,2,0,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180014 : Forces 13 101 12 [1,5,0,11,0,9,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267926⟩, True.intro⟩, step267927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267928⟩, step267929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267930 : Forces 13 101 13 [1,5,0,0,11,9,8,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step267931 : Forces 13 101 13 [1,5,12,0,11,9,8,2,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step357488 : Forces 13 101 14 [1,5,0,12,11,9,8,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357489 : Forces 13 101 14 [1,5,13,12,11,9,8,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step357490 : Forces 13 101 14 [1,5,0,12,11,9,8,2,13,0,3,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step357491 : Forces 13 101 14 [1,5,0,12,11,9,8,2,0,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267932 : Forces 13 101 13 [1,5,0,12,11,9,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357490⟩, step357491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267933 : Forces 13 101 13 [1,5,0,0,11,9,8,2,12,0,3,4] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step267934 : Forces 13 101 13 [1,5,0,0,11,9,8,2,0,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180015 : Forces 13 101 12 [1,5,0,0,11,9,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267931⟩, step267932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267933⟩, step267934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180016 : Forces 13 101 12 [1,5,0,0,0,9,8,2,11,0,3,4] [] Required := by
  refine priced 10002 [(741,p 0xc98a48c520628e44f2c418820c2),(370,p 0x62942c91c318818c2),(3704,p 0x59218c6)] ?_
  decide +kernel

theorem step180017 : Forces 13 101 12 [1,5,0,0,0,9,8,2,0,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x264a5034b1c318818c2),(1,p 0x4c94a059218c6)] ?_
  decide +kernel

theorem step112405 : Forces 13 101 11 [1,5,0,0,0,9,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180013⟩, step180014⟩, step180015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180016⟩, step180017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59835 : Forces 13 101 10 [1,5,0,0,0,9,8,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step112405
  decide +kernel

theorem step59836 : Forces 13 101 10 [1,5,0,0,0,0,8,2,9,0,3,4] [] Required := by
  refine priced 9999 [(714,p 0x326292314818a3954d12c518828c2),(476,p 0x14a5112c91c318818c2),(239,p 0x52942c91c318818c2),(1428,p 0x1218c6)] ?_
  decide +kernel

theorem step59837 : Forces 13 101 10 [1,5,0,0,0,0,8,2,0,9,3,4] [] Required := by
  refine priced 10004 [(698,p 0x19312818939344d2c518828c2),(232,p 0x992941134b24318818c2),(233,p 0x99294112c91c318818c2),(697,p 0xd2c91c318818c2),(2093,p 0x6962108)] ?_
  decide +kernel

theorem step27857 : Forces 13 101 9 [1,5,0,0,0,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59832⟩, step59833⟩, step59834⟩, step59835⟩, True.intro⟩, True.intro⟩, step59836⟩, step59837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27858 : Forces 13 101 9 [1,5,0,0,0,0,0,2,8,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0x64c52462904d344d2c518828c2),(555,p 0x64c52462904d344d2c418820c2),(556,p 0x89a59218c6),(555,p 0x1a59218c6)] ?_
  decide +kernel

end Pure13L101
