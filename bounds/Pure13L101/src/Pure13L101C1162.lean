import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36046 : Forces 13 101 9 [1,5,0,0,3,0,7,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step76443 : Forces 13 101 10 [1,5,8,0,3,0,7,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step76444 : Forces 13 101 10 [1,5,8,9,3,0,7,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step76445 : Forces 13 101 10 [1,5,8,0,3,9,7,4,0,0,0,2] [] Required := by
  refine priced 9999 [(149,p 0x32cb26250292712930949488e41862083102),(448,p 0x32cb26250292712930949478c41862083102),(149,p 0x32cb25a50252712930949478c41862083102),(1344,p 0xcaa4a52),(1492,p 0x2e5294)] ?_
  decide +kernel

theorem step76446 : Forces 13 101 10 [1,5,8,0,3,0,7,4,9,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step136540 : Forces 13 101 11 [1,5,8,0,3,0,7,4,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136541 : Forces 13 101 11 [1,5,8,10,3,0,7,4,0,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136542 : Forces 13 101 11 [1,5,8,0,3,10,7,4,0,9,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136543 : Forces 13 101 11 [1,5,8,0,3,0,7,4,10,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step438976 : Forces 13 101 16 [1,5,8,0,3,0,7,4,0,9,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438977 : Forces 13 101 16 [1,5,8,15,3,0,7,4,0,9,10,2] [] Required := by
  refine priced 10003 [(714,p 0x64b4a0524e4483143188),(715,p 0x54a4a04a4e4483143188)] ?_
  decide +kernel

theorem step446924 : Forces 13 101 17 [1,5,8,0,3,15,7,4,0,9,10,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446925 : Forces 13 101 17 [1,5,8,16,3,15,7,4,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step446926 : Forces 13 101 17 [1,5,8,0,3,15,7,4,16,9,10,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step438978 : Forces 13 101 16 [1,5,8,0,3,15,7,4,0,9,10,2] [] Required := by
  refine splitGap ?_ step446924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438979 : Forces 13 101 16 [1,5,8,0,3,0,7,4,15,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step419342 : Forces 13 101 15 [1,5,8,0,3,0,7,4,0,9,10,2] [] Required := by
  refine splitGap ?_ step438976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438977⟩, True.intro⟩, step438978⟩, True.intro⟩, True.intro⟩, step438979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378813 : Forces 13 101 14 [1,5,8,0,3,0,7,4,0,9,10,2] [] Required := by
  refine advance 0 3 ?_ step419342
  decide +kernel

theorem step306020 : Forces 13 101 13 [1,5,8,0,3,0,7,4,0,9,10,2] [] Required := by
  refine advance 1 3 ?_ step378813
  decide +kernel

theorem step213314 : Forces 13 101 12 [1,5,8,0,3,0,7,4,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step306020
  decide +kernel

theorem step136544 : Forces 13 101 11 [1,5,8,0,3,0,7,4,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step213314
  decide +kernel

theorem step76447 : Forces 13 101 10 [1,5,8,0,3,0,7,4,0,9,0,2] [] Required := by
  refine splitGap ?_ step136540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136541⟩, True.intro⟩, step136542⟩, True.intro⟩, True.intro⟩, step136543⟩, True.intro⟩, step136544⟩, True.intro⟩
  decide +kernel

theorem step76448 : Forces 13 101 10 [1,5,8,0,3,0,7,4,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step36047 : Forces 13 101 9 [1,5,8,0,3,0,7,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step76443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76444⟩, True.intro⟩, step76445⟩, True.intro⟩, True.intro⟩, step76446⟩, step76447⟩, step76448⟩, True.intro⟩
  decide +kernel

theorem step36048 : Forces 13 101 9 [1,5,0,8,3,0,7,4,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step36049 : Forces 13 101 9 [1,5,0,0,3,8,7,4,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step36050 : Forces 13 101 9 [1,5,0,0,3,0,7,4,8,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step76449 : Forces 13 101 10 [1,5,0,0,3,0,7,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136545 : Forces 13 101 11 [1,5,9,0,3,0,7,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136546 : Forces 13 101 11 [1,5,9,10,3,0,7,4,0,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step136547 : Forces 13 101 11 [1,5,9,0,3,10,7,4,0,8,0,2] [] Required := by
  refine priced 9998 [(93,p 0x19316a326250312718930c494a9041882084102),(185,p 0x19316a326250312718930c494a9041872083902),(92,p 0x19316a326250292714930a49489041872083902),(1297,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step136548 : Forces 13 101 11 [1,5,9,0,3,0,7,4,10,8,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step378814 : Forces 13 101 14 [1,5,9,0,3,0,7,4,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378815 : Forces 13 101 14 [1,5,9,13,3,0,7,4,0,8,10,2] [] Required := by
  refine priced 5001 [(469,p 0x64b4a0524e4483143988),(156,p 0x54a4a04a4e4483143988)] ?_
  decide +kernel

theorem step378816 : Forces 13 101 14 [1,5,9,0,3,13,7,4,0,8,10,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step378817 : Forces 13 101 14 [1,5,9,0,3,0,7,4,13,8,10,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step306021 : Forces 13 101 13 [1,5,9,0,3,0,7,4,0,8,10,2] [] Required := by
  refine splitGap ?_ step378814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378815⟩, True.intro⟩, step378816⟩, True.intro⟩, True.intro⟩, step378817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213315 : Forces 13 101 12 [1,5,9,0,3,0,7,4,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step306021
  decide +kernel

theorem step136549 : Forces 13 101 11 [1,5,9,0,3,0,7,4,0,8,10,2] [] Required := by
  refine advance 6 8 ?_ step213315
  decide +kernel

theorem step76450 : Forces 13 101 10 [1,5,9,0,3,0,7,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step136545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136546⟩, True.intro⟩, step136547⟩, True.intro⟩, True.intro⟩, step136548⟩, True.intro⟩, step136549⟩, True.intro⟩
  decide +kernel

theorem step76451 : Forces 13 101 10 [1,5,0,9,3,0,7,4,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76452 : Forces 13 101 10 [1,5,0,0,3,9,7,4,0,8,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76453 : Forces 13 101 10 [1,5,0,0,3,0,7,4,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76454 : Forces 13 101 10 [1,5,0,0,3,0,7,4,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step36051 : Forces 13 101 9 [1,5,0,0,3,0,7,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step76449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76450⟩, step76451⟩, True.intro⟩, step76452⟩, True.intro⟩, True.intro⟩, step76453⟩, True.intro⟩, step76454⟩, True.intro⟩
  decide +kernel

theorem step76455 : Forces 13 101 10 [1,5,0,0,3,0,7,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step306022 : Forces 13 101 13 [1,5,9,0,3,0,7,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step306023 : Forces 13 101 13 [1,5,9,12,3,0,7,4,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step306024 : Forces 13 101 13 [1,5,9,0,3,12,7,4,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step378818 : Forces 13 101 14 [1,5,9,0,3,0,7,4,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step378819 : Forces 13 101 14 [1,5,9,13,3,0,7,4,12,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step378820 : Forces 13 101 14 [1,5,9,0,3,13,7,4,12,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step378821 : Forces 13 101 14 [1,5,9,0,3,0,7,4,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step306025 : Forces 13 101 13 [1,5,9,0,3,0,7,4,12,0,8,2] [] Required := by
  refine splitGap ?_ step378818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378819⟩, True.intro⟩, step378820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378822 : Forces 13 101 14 [1,5,9,0,3,0,7,4,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378823 : Forces 13 101 14 [1,5,9,13,3,0,7,4,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step378824 : Forces 13 101 14 [1,5,9,0,3,13,7,4,0,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step446927 : Forces 13 101 17 [1,5,9,0,3,0,7,4,13,12,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446928 : Forces 13 101 17 [1,5,9,16,3,0,7,4,13,12,8,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step450685 : Forces 13 101 19 [1,5,9,0,3,16,7,4,13,12,8,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450686 : Forces 13 101 19 [1,5,9,18,3,16,7,4,13,12,8,2] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step449953 : Forces 13 101 18 [1,5,9,0,3,16,7,4,13,12,8,2] [] Required := by
  refine splitGap ?_ step450685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446929 : Forces 13 101 17 [1,5,9,0,3,16,7,4,13,12,8,2] [] Required := by
  refine advance 7 9 ?_ step449953
  decide +kernel

theorem step438980 : Forces 13 101 16 [1,5,9,0,3,0,7,4,13,12,8,2] [] Required := by
  refine splitGap ?_ step446927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446928⟩, True.intro⟩, step446929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419343 : Forces 13 101 15 [1,5,9,0,3,0,7,4,13,12,8,2] [] Required := by
  refine advance 0 3 ?_ step438980
  decide +kernel

theorem step378825 : Forces 13 101 14 [1,5,9,0,3,0,7,4,13,12,8,2] [] Required := by
  refine advance 1 3 ?_ step419343
  decide +kernel

theorem step306026 : Forces 13 101 13 [1,5,9,0,3,0,7,4,0,12,8,2] [] Required := by
  refine splitGap ?_ step378822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378823⟩, True.intro⟩, step378824⟩, True.intro⟩, True.intro⟩, step378825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213316 : Forces 13 101 12 [1,5,9,0,3,0,7,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step306022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306023⟩, True.intro⟩, step306024⟩, True.intro⟩, True.intro⟩, step306025⟩, step306026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136550 : Forces 13 101 11 [1,5,9,0,3,0,7,4,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step213316
  decide +kernel

theorem step76456 : Forces 13 101 10 [1,5,9,0,3,0,7,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136550
  decide +kernel

theorem step76457 : Forces 13 101 10 [1,5,0,9,3,0,7,4,0,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0524e4c8314418834518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step76458 : Forces 13 101 10 [1,5,0,0,3,9,7,4,0,0,8,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0524e25261292913c618830c2),(1250,p 0x32a92940d1c318818c2),(833,p 0x5494a418c6),(417,p 0x4a52)] ?_
  decide +kernel

theorem step76459 : Forces 13 101 10 [1,5,0,0,3,0,7,4,9,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step306027 : Forces 13 101 13 [1,5,0,0,3,0,7,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step306028 : Forces 13 101 13 [1,5,12,0,3,0,7,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378826 : Forces 13 101 14 [1,5,0,12,3,0,7,4,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378827 : Forces 13 101 14 [1,5,13,12,3,0,7,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419344 : Forces 13 101 15 [1,5,0,12,3,13,7,4,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419345 : Forces 13 101 15 [1,5,14,12,3,13,7,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step419346 : Forces 13 101 15 [1,5,0,12,3,13,7,4,14,9,8,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step378828 : Forces 13 101 14 [1,5,0,12,3,13,7,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step419344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378829 : Forces 13 101 14 [1,5,0,12,3,0,7,4,13,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306029 : Forces 13 101 13 [1,5,0,12,3,0,7,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step378826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378827⟩, True.intro⟩, True.intro⟩, step378828⟩, True.intro⟩, True.intro⟩, step378829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306030 : Forces 13 101 13 [1,5,0,0,3,12,7,4,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306031 : Forces 13 101 13 [1,5,0,0,3,0,7,4,12,9,8,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step213317 : Forces 13 101 12 [1,5,0,0,3,0,7,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step306027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306028⟩, step306029⟩, True.intro⟩, step306030⟩, True.intro⟩, True.intro⟩, step306031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136551 : Forces 13 101 11 [1,5,0,0,3,0,7,4,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step213317
  decide +kernel

theorem step76460 : Forces 13 101 10 [1,5,0,0,3,0,7,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136551
  decide +kernel

theorem step36052 : Forces 13 101 9 [1,5,0,0,3,0,7,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step76455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76456⟩, step76457⟩, True.intro⟩, step76458⟩, True.intro⟩, True.intro⟩, step76459⟩, step76460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16122 : Forces 13 101 8 [1,5,0,0,3,0,7,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step36046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36047⟩, step36048⟩, True.intro⟩, step36049⟩, True.intro⟩, True.intro⟩, step36050⟩, step36051⟩, step36052⟩, True.intro⟩
  decide +kernel

theorem step16123 : Forces 13 101 8 [1,5,0,0,3,0,0,4,7,0,0,2] [] Required := by
  refine priced 100 [(1,p 0xcb2629231482a99262913c618830c2),(1,p 0xcb2629231482a992628d34618830c2),(7,p 0xcb2629231482a992628d2c518828c2),(1,p 0xcb26292314826890628d2c518828c2),(1,p 0x64a52868c62891c318818c2)] ?_
  decide +kernel

theorem step36053 : Forces 13 101 9 [1,5,0,0,3,0,0,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76461 : Forces 13 101 10 [1,5,8,0,3,0,0,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76462 : Forces 13 101 10 [1,5,8,9,3,0,0,4,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step136552 : Forces 13 101 11 [1,5,8,0,3,9,0,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136553 : Forces 13 101 11 [1,5,8,10,3,9,0,4,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136554 : Forces 13 101 11 [1,5,8,0,3,9,10,4,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step136555 : Forces 13 101 11 [1,5,8,0,3,9,0,4,10,7,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136556 : Forces 13 101 11 [1,5,8,0,3,9,0,4,0,7,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step76463 : Forces 13 101 10 [1,5,8,0,3,9,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step136552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136553⟩, True.intro⟩, True.intro⟩, step136554⟩, True.intro⟩, step136555⟩, True.intro⟩, step136556⟩, True.intro⟩
  decide +kernel

theorem step76464 : Forces 13 101 10 [1,5,8,0,3,0,9,4,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step76465 : Forces 13 101 10 [1,5,8,0,3,0,0,4,9,7,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step136557 : Forces 13 101 11 [1,5,8,0,3,0,0,4,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step136558 : Forces 13 101 11 [1,5,8,10,3,0,0,4,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step136559 : Forces 13 101 11 [1,5,8,0,3,10,0,4,0,7,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136560 : Forces 13 101 11 [1,5,8,0,3,0,10,4,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step136561 : Forces 13 101 11 [1,5,8,0,3,0,0,4,10,7,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step76466 : Forces 13 101 10 [1,5,8,0,3,0,0,4,0,7,9,2] [] Required := by
  refine splitGap ?_ step136557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136558⟩, True.intro⟩, step136559⟩, step136560⟩, True.intro⟩, step136561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36054 : Forces 13 101 9 [1,5,8,0,3,0,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step76461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76462⟩, True.intro⟩, step76463⟩, step76464⟩, True.intro⟩, step76465⟩, True.intro⟩, step76466⟩, True.intro⟩
  decide +kernel

theorem step36055 : Forces 13 101 9 [1,5,0,8,3,0,0,4,0,7,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step76467 : Forces 13 101 10 [1,5,0,0,3,8,0,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step136562 : Forces 13 101 11 [1,5,9,0,3,8,0,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136563 : Forces 13 101 11 [1,5,9,10,3,8,0,4,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step136564 : Forces 13 101 11 [1,5,9,0,3,8,10,4,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step136565 : Forces 13 101 11 [1,5,9,0,3,8,0,4,10,7,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step378830 : Forces 13 101 14 [1,5,9,0,3,8,0,4,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378831 : Forces 13 101 14 [1,5,9,13,3,8,0,4,0,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step378832 : Forces 13 101 14 [1,5,9,0,3,8,13,4,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step378833 : Forces 13 101 14 [1,5,9,0,3,8,0,4,13,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306032 : Forces 13 101 13 [1,5,9,0,3,8,0,4,0,7,10,2] [] Required := by
  refine splitGap ?_ step378830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378831⟩, True.intro⟩, True.intro⟩, step378832⟩, True.intro⟩, step378833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213318 : Forces 13 101 12 [1,5,9,0,3,8,0,4,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step306032
  decide +kernel

theorem step136566 : Forces 13 101 11 [1,5,9,0,3,8,0,4,0,7,10,2] [] Required := by
  refine advance 4 6 ?_ step213318
  decide +kernel

theorem step76468 : Forces 13 101 10 [1,5,9,0,3,8,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step136562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136563⟩, True.intro⟩, True.intro⟩, step136564⟩, True.intro⟩, step136565⟩, True.intro⟩, step136566⟩, True.intro⟩
  decide +kernel

theorem step76469 : Forces 13 101 10 [1,5,0,9,3,8,0,4,0,7,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step76470 : Forces 13 101 10 [1,5,0,0,3,8,9,4,0,7,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76471 : Forces 13 101 10 [1,5,0,0,3,8,0,4,9,7,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4316918b41528e612728f34618830c2),(500,p 0x3262d4316918b41528e612728f34518828c2),(333,p 0x19316a18b4911ce60e728d1c318818c2),(667,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step76472 : Forces 13 101 10 [1,5,0,0,3,8,0,4,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36056 : Forces 13 101 9 [1,5,0,0,3,8,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step76467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76468⟩, step76469⟩, True.intro⟩, True.intro⟩, step76470⟩, True.intro⟩, step76471⟩, True.intro⟩, step76472⟩, True.intro⟩
  decide +kernel

theorem step76473 : Forces 13 101 10 [1,5,0,0,3,0,8,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136567 : Forces 13 101 11 [1,5,9,0,3,0,8,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136568 : Forces 13 101 11 [1,5,9,10,3,0,8,4,0,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step136569 : Forces 13 101 11 [1,5,9,0,3,10,8,4,0,7,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step136570 : Forces 13 101 11 [1,5,9,0,3,0,8,4,10,7,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step136571 : Forces 13 101 11 [1,5,9,0,3,0,8,4,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step76474 : Forces 13 101 10 [1,5,9,0,3,0,8,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step136567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136568⟩, True.intro⟩, step136569⟩, True.intro⟩, True.intro⟩, step136570⟩, True.intro⟩, step136571⟩, True.intro⟩
  decide +kernel

theorem step76475 : Forces 13 101 10 [1,5,0,9,3,0,8,4,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step76476 : Forces 13 101 10 [1,5,0,0,3,9,8,4,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step76477 : Forces 13 101 10 [1,5,0,0,3,0,8,4,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step136572 : Forces 13 101 11 [1,5,0,0,3,0,8,4,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136573 : Forces 13 101 11 [1,5,10,0,3,0,8,4,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step136574 : Forces 13 101 11 [1,5,0,10,3,0,8,4,0,7,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step136575 : Forces 13 101 11 [1,5,0,0,3,10,8,4,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step136576 : Forces 13 101 11 [1,5,0,0,3,0,8,4,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step76478 : Forces 13 101 10 [1,5,0,0,3,0,8,4,0,7,9,2] [] Required := by
  refine splitGap ?_ step136572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136573⟩, step136574⟩, True.intro⟩, step136575⟩, True.intro⟩, True.intro⟩, step136576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36057 : Forces 13 101 9 [1,5,0,0,3,0,8,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step76473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76474⟩, step76475⟩, True.intro⟩, step76476⟩, True.intro⟩, True.intro⟩, step76477⟩, True.intro⟩, step76478⟩, True.intro⟩
  decide +kernel

theorem step36058 : Forces 13 101 9 [1,5,0,0,3,0,0,4,8,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step76479 : Forces 13 101 10 [1,5,0,0,3,0,0,4,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76480 : Forces 13 101 10 [1,5,9,0,3,0,0,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76481 : Forces 13 101 10 [1,5,0,9,3,0,0,4,0,7,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831441882c518828c2)] ?_
  decide +kernel

theorem step213319 : Forces 13 101 12 [1,5,0,0,3,9,0,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step213320 : Forces 13 101 12 [1,5,11,0,3,9,0,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step378834 : Forces 13 101 14 [1,5,0,11,3,9,0,4,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step378835 : Forces 13 101 14 [1,5,13,11,3,9,0,4,0,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839441c8)] ?_
  decide +kernel

theorem step378836 : Forces 13 101 14 [1,5,0,11,3,9,13,4,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step378837 : Forces 13 101 14 [1,5,0,11,3,9,0,4,13,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step306033 : Forces 13 101 13 [1,5,0,11,3,9,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step378834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378836⟩, True.intro⟩, step378837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213321 : Forces 13 101 12 [1,5,0,11,3,9,0,4,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step306033
  decide +kernel

theorem step213322 : Forces 13 101 12 [1,5,0,0,3,9,11,4,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step213323 : Forces 13 101 12 [1,5,0,0,3,9,0,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136577 : Forces 13 101 11 [1,5,0,0,3,9,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step213319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213320⟩, step213321⟩, True.intro⟩, True.intro⟩, step213322⟩, True.intro⟩, step213323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76482 : Forces 13 101 10 [1,5,0,0,3,9,0,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step136577
  decide +kernel

theorem step213324 : Forces 13 101 12 [1,5,0,0,3,0,9,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213325 : Forces 13 101 12 [1,5,11,0,3,0,9,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step306034 : Forces 13 101 13 [1,5,0,11,3,0,9,4,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step306035 : Forces 13 101 13 [1,5,12,11,3,0,9,4,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step306036 : Forces 13 101 13 [1,5,0,11,3,12,9,4,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step306037 : Forces 13 101 13 [1,5,0,11,3,0,9,4,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step213326 : Forces 13 101 12 [1,5,0,11,3,0,9,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step306034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306035⟩, True.intro⟩, True.intro⟩, step306036⟩, True.intro⟩, True.intro⟩, step306037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306038 : Forces 13 101 13 [1,5,0,0,3,11,9,4,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step306039 : Forces 13 101 13 [1,5,12,0,3,11,9,4,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step306040 : Forces 13 101 13 [1,5,0,12,3,11,9,4,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step306041 : Forces 13 101 13 [1,5,0,0,3,11,9,4,12,7,8,2] [] Required := by
  refine collision 4 8 8 11 27 ?_
  decide +kernel

theorem step213327 : Forces 13 101 12 [1,5,0,0,3,11,9,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step306038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306039⟩, step306040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213328 : Forces 13 101 12 [1,5,0,0,3,0,9,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136578 : Forces 13 101 11 [1,5,0,0,3,0,9,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step213324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213325⟩, step213326⟩, True.intro⟩, step213327⟩, True.intro⟩, True.intro⟩, step213328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76483 : Forces 13 101 10 [1,5,0,0,3,0,9,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step136578
  decide +kernel

theorem step76484 : Forces 13 101 10 [1,5,0,0,3,0,0,4,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step36059 : Forces 13 101 9 [1,5,0,0,3,0,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step76479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76480⟩, step76481⟩, True.intro⟩, step76482⟩, step76483⟩, True.intro⟩, step76484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16124 : Forces 13 101 8 [1,5,0,0,3,0,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step36053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36054⟩, step36055⟩, True.intro⟩, step36056⟩, step36057⟩, True.intro⟩, step36058⟩, True.intro⟩, step36059⟩, True.intro⟩
  decide +kernel

end Pure13L101
