import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13998 : Forces 13 101 8 [1,0,0,4,6,0,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca699062873105962882),(1,p 0xcb29a688e62863104922082),(1,p 0x6534d13c631438e1882)] ?_
  decide +kernel

theorem step64652 : Forces 13 101 10 [1,7,0,4,6,0,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step64653 : Forces 13 101 10 [1,7,9,4,6,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step64654 : Forces 13 101 10 [1,7,0,4,6,9,0,0,0,0,2,3] [] Required := by
  refine priced 50 [(2,p 0x32cb2992730839441c834518828c2),(3,p 0x32cae990730839439c834518828c2),(4,p 0x2e9a239ce),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step189350 : Forces 13 101 12 [1,7,0,4,6,0,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189351 : Forces 13 101 12 [1,7,11,4,6,0,9,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step189352 : Forces 13 101 12 [1,7,0,4,6,11,9,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xcb2b928388418420a34518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step276951 : Forces 13 101 13 [1,7,0,4,6,0,9,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step276952 : Forces 13 101 13 [1,7,12,4,6,0,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step361946 : Forces 13 101 14 [1,7,0,4,6,12,9,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step361947 : Forces 13 101 14 [1,7,13,4,6,12,9,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step410542 : Forces 13 101 15 [1,7,0,4,6,12,9,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410543 : Forces 13 101 15 [1,7,14,4,6,12,9,11,13,0,2,3] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step410544 : Forces 13 101 15 [1,7,0,4,6,12,9,11,13,14,2,3] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step361948 : Forces 13 101 14 [1,7,0,4,6,12,9,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step410542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361949 : Forces 13 101 14 [1,7,0,4,6,12,9,11,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276953 : Forces 13 101 13 [1,7,0,4,6,12,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step361946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361948⟩, step361949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361950 : Forces 13 101 14 [1,7,0,4,6,0,9,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361951 : Forces 13 101 14 [1,7,13,4,6,0,9,11,12,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step361952 : Forces 13 101 14 [1,7,0,4,6,13,9,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step410545 : Forces 13 101 15 [1,7,0,4,6,0,9,11,12,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410546 : Forces 13 101 15 [1,7,14,4,6,0,9,11,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410547 : Forces 13 101 15 [1,7,0,4,6,14,9,11,12,13,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step361953 : Forces 13 101 14 [1,7,0,4,6,0,9,11,12,13,2,3] [] Required := by
  refine splitGap ?_ step410545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410546⟩, True.intro⟩, True.intro⟩, step410547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276954 : Forces 13 101 13 [1,7,0,4,6,0,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step361950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361951⟩, True.intro⟩, True.intro⟩, step361952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361954 : Forces 13 101 14 [1,7,0,4,6,0,9,11,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361955 : Forces 13 101 14 [1,7,13,4,6,0,9,11,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step361956 : Forces 13 101 14 [1,7,0,4,6,13,9,11,0,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x64b4a04a4e34518828c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step361957 : Forces 13 101 14 [1,7,0,4,6,0,9,11,13,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step276955 : Forces 13 101 13 [1,7,0,4,6,0,9,11,0,12,2,3] [] Required := by
  refine splitGap ?_ step361954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361955⟩, True.intro⟩, True.intro⟩, step361956⟩, True.intro⟩, True.intro⟩, step361957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189353 : Forces 13 101 12 [1,7,0,4,6,0,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step276951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276952⟩, True.intro⟩, True.intro⟩, step276953⟩, True.intro⟩, True.intro⟩, step276954⟩, step276955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276956 : Forces 13 101 13 [1,7,0,4,6,0,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step276957 : Forces 13 101 13 [1,7,12,4,6,0,9,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step361958 : Forces 13 101 14 [1,7,0,4,6,12,9,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361959 : Forces 13 101 14 [1,7,13,4,6,12,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step361960 : Forces 13 101 14 [1,7,0,4,6,12,9,13,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step361961 : Forces 13 101 14 [1,7,0,4,6,12,9,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276958 : Forces 13 101 13 [1,7,0,4,6,12,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step361958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361960⟩, True.intro⟩, step361961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361962 : Forces 13 101 14 [1,7,0,4,6,0,9,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361963 : Forces 13 101 14 [1,7,13,4,6,0,9,12,11,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step361964 : Forces 13 101 14 [1,7,0,4,6,13,9,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step410548 : Forces 13 101 15 [1,7,0,4,6,0,9,12,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410549 : Forces 13 101 15 [1,7,14,4,6,0,9,12,11,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410550 : Forces 13 101 15 [1,7,0,4,6,14,9,12,11,13,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step361965 : Forces 13 101 14 [1,7,0,4,6,0,9,12,11,13,2,3] [] Required := by
  refine splitGap ?_ step410548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410549⟩, True.intro⟩, True.intro⟩, step410550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276959 : Forces 13 101 13 [1,7,0,4,6,0,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step361962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361963⟩, True.intro⟩, True.intro⟩, step361964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276960 : Forces 13 101 13 [1,7,0,4,6,0,9,0,11,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step189354 : Forces 13 101 12 [1,7,0,4,6,0,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step276956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276957⟩, True.intro⟩, True.intro⟩, step276958⟩, True.intro⟩, step276959⟩, True.intro⟩, step276960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189355 : Forces 13 101 12 [1,7,0,4,6,0,9,0,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] ?_
  decide +kernel

theorem step119119 : Forces 13 101 11 [1,7,0,4,6,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189351⟩, True.intro⟩, True.intro⟩, step189352⟩, True.intro⟩, step189353⟩, step189354⟩, step189355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64655 : Forces 13 101 10 [1,7,0,4,6,0,9,0,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step119119
  decide +kernel

theorem step64656 : Forces 13 101 10 [1,7,0,4,6,0,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x32c989413448314418834518828c2),(527,p 0x32c98941344831439882c518828c2),(526,p 0x1525291e318c),(526,p 0x39ce)] ?_
  decide +kernel

theorem step64657 : Forces 13 101 10 [1,7,0,4,6,0,0,0,9,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x326292653448314398834518828c2),(1,p 0xa52889e318c),(1,p 0x39ce)] ?_
  decide +kernel

theorem step64658 : Forces 13 101 10 [1,7,0,4,6,0,0,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step30501 : Forces 13 101 9 [1,7,0,4,6,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64653⟩, True.intro⟩, True.intro⟩, step64654⟩, step64655⟩, step64656⟩, step64657⟩, step64658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13999 : Forces 13 101 8 [1,7,0,4,6,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30501
  decide +kernel

theorem step14000 : Forces 13 101 8 [1,0,7,4,6,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step14001 : Forces 13 101 8 [1,0,0,4,6,7,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(110,p 0x65965724e612728939079a3082),(659,p 0x65965324e610728839069a3082),(660,p 0x194d13c739838a1082),(439,p 0x174d11ce70a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step30502 : Forces 13 101 9 [1,0,0,4,6,0,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step189356 : Forces 13 101 12 [1,8,0,4,6,0,7,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189357 : Forces 13 101 12 [1,8,11,4,6,0,7,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step276961 : Forces 13 101 13 [1,8,0,4,6,11,7,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step276962 : Forces 13 101 13 [1,8,12,4,6,11,7,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step276963 : Forces 13 101 13 [1,8,0,4,6,11,7,12,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1964b4a04a4e34518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step361966 : Forces 13 101 14 [1,8,0,4,6,11,7,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361967 : Forces 13 101 14 [1,8,13,4,6,11,7,0,12,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step410551 : Forces 13 101 15 [1,8,0,4,6,11,7,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410552 : Forces 13 101 15 [1,8,14,4,6,11,7,13,12,0,2,3] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step410553 : Forces 13 101 15 [1,8,0,4,6,11,7,13,12,14,2,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step361968 : Forces 13 101 14 [1,8,0,4,6,11,7,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step410551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361969 : Forces 13 101 14 [1,8,0,4,6,11,7,0,12,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step276964 : Forces 13 101 13 [1,8,0,4,6,11,7,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step361966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361968⟩, True.intro⟩, step361969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276965 : Forces 13 101 13 [1,8,0,4,6,11,7,0,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189358 : Forces 13 101 12 [1,8,0,4,6,11,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step276961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276963⟩, step276964⟩, step276965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276966 : Forces 13 101 13 [1,8,0,4,6,0,7,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step276967 : Forces 13 101 13 [1,8,12,4,6,0,7,11,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step276968 : Forces 13 101 13 [1,8,0,4,6,12,7,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step361970 : Forces 13 101 14 [1,8,0,4,6,0,7,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361971 : Forces 13 101 14 [1,8,13,4,6,0,7,11,12,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step361972 : Forces 13 101 14 [1,8,0,4,6,13,7,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step361973 : Forces 13 101 14 [1,8,0,4,6,0,7,11,12,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step276969 : Forces 13 101 13 [1,8,0,4,6,0,7,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step361970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361971⟩, True.intro⟩, True.intro⟩, step361972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361974 : Forces 13 101 14 [1,8,0,4,6,0,7,11,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361975 : Forces 13 101 14 [1,8,13,4,6,0,7,11,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step435102 : Forces 13 101 16 [1,8,0,4,6,13,7,11,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435103 : Forces 13 101 16 [1,8,15,4,6,13,7,11,0,12,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step435104 : Forces 13 101 16 [1,8,0,4,6,13,7,11,15,12,2,3] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step410554 : Forces 13 101 15 [1,8,0,4,6,13,7,11,0,12,2,3] [] Required := by
  refine splitGap ?_ step435102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361976 : Forces 13 101 14 [1,8,0,4,6,13,7,11,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410554
  decide +kernel

theorem step435105 : Forces 13 101 16 [1,8,0,4,6,0,7,11,13,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435106 : Forces 13 101 16 [1,8,15,4,6,0,7,11,13,12,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step435107 : Forces 13 101 16 [1,8,0,4,6,15,7,11,13,12,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step410555 : Forces 13 101 15 [1,8,0,4,6,0,7,11,13,12,2,3] [] Required := by
  refine splitGap ?_ step435105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435106⟩, True.intro⟩, True.intro⟩, step435107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361977 : Forces 13 101 14 [1,8,0,4,6,0,7,11,13,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410555
  decide +kernel

theorem step276970 : Forces 13 101 13 [1,8,0,4,6,0,7,11,0,12,2,3] [] Required := by
  refine splitGap ?_ step361974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361975⟩, True.intro⟩, True.intro⟩, step361976⟩, True.intro⟩, True.intro⟩, step361977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189359 : Forces 13 101 12 [1,8,0,4,6,0,7,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step276966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276967⟩, True.intro⟩, True.intro⟩, step276968⟩, True.intro⟩, True.intro⟩, step276969⟩, step276970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276971 : Forces 13 101 13 [1,8,0,4,6,0,7,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step276972 : Forces 13 101 13 [1,8,12,4,6,0,7,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step361978 : Forces 13 101 14 [1,8,0,4,6,12,7,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361979 : Forces 13 101 14 [1,8,13,4,6,12,7,0,11,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step410556 : Forces 13 101 15 [1,8,0,4,6,12,7,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410557 : Forces 13 101 15 [1,8,14,4,6,12,7,13,11,0,2,3] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step410558 : Forces 13 101 15 [1,8,0,4,6,12,7,13,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step361980 : Forces 13 101 14 [1,8,0,4,6,12,7,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step410556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361981 : Forces 13 101 14 [1,8,0,4,6,12,7,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276973 : Forces 13 101 13 [1,8,0,4,6,12,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step361978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361980⟩, True.intro⟩, step361981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361982 : Forces 13 101 14 [1,8,0,4,6,0,7,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361983 : Forces 13 101 14 [1,8,13,4,6,0,7,12,11,0,2,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step361984 : Forces 13 101 14 [1,8,0,4,6,13,7,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step410559 : Forces 13 101 15 [1,8,0,4,6,0,7,12,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410560 : Forces 13 101 15 [1,8,14,4,6,0,7,12,11,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410561 : Forces 13 101 15 [1,8,0,4,6,14,7,12,11,13,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step361985 : Forces 13 101 14 [1,8,0,4,6,0,7,12,11,13,2,3] [] Required := by
  refine splitGap ?_ step410559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410560⟩, True.intro⟩, True.intro⟩, step410561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276974 : Forces 13 101 13 [1,8,0,4,6,0,7,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step361982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361983⟩, True.intro⟩, True.intro⟩, step361984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361986 : Forces 13 101 14 [1,8,0,4,6,0,7,0,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step361987 : Forces 13 101 14 [1,8,13,4,6,0,7,0,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step361988 : Forces 13 101 14 [1,8,0,4,6,13,7,0,11,12,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step435108 : Forces 13 101 16 [1,8,0,4,6,0,7,13,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435109 : Forces 13 101 16 [1,8,15,4,6,0,7,13,11,12,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step435110 : Forces 13 101 16 [1,8,0,4,6,15,7,13,11,12,2,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step410562 : Forces 13 101 15 [1,8,0,4,6,0,7,13,11,12,2,3] [] Required := by
  refine splitGap ?_ step435108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435109⟩, True.intro⟩, True.intro⟩, step435110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361989 : Forces 13 101 14 [1,8,0,4,6,0,7,13,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410562
  decide +kernel

theorem step276975 : Forces 13 101 13 [1,8,0,4,6,0,7,0,11,12,2,3] [] Required := by
  refine splitGap ?_ step361986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361987⟩, True.intro⟩, True.intro⟩, step361988⟩, True.intro⟩, step361989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189360 : Forces 13 101 12 [1,8,0,4,6,0,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step276971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276972⟩, True.intro⟩, True.intro⟩, step276973⟩, True.intro⟩, step276974⟩, True.intro⟩, step276975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276976 : Forces 13 101 13 [1,8,0,4,6,0,7,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step276977 : Forces 13 101 13 [1,8,12,4,6,0,7,0,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276978 : Forces 13 101 13 [1,8,0,4,6,12,7,0,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x329928388418420a34518828c2),(4,p 0x264210)] ?_
  decide +kernel

theorem step410563 : Forces 13 101 15 [1,8,0,4,6,0,7,12,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step410564 : Forces 13 101 15 [1,8,14,4,6,0,7,12,0,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step435111 : Forces 13 101 16 [1,8,0,4,6,14,7,12,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435112 : Forces 13 101 16 [1,8,15,4,6,14,7,12,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step435113 : Forces 13 101 16 [1,8,0,4,6,14,7,12,15,11,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step410565 : Forces 13 101 15 [1,8,0,4,6,14,7,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step435111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435114 : Forces 13 101 16 [1,8,0,4,6,0,7,12,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435115 : Forces 13 101 16 [1,8,15,4,6,0,7,12,14,11,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step435116 : Forces 13 101 16 [1,8,0,4,6,15,7,12,14,11,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step410566 : Forces 13 101 15 [1,8,0,4,6,0,7,12,14,11,2,3] [] Required := by
  refine splitGap ?_ step435114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435115⟩, True.intro⟩, True.intro⟩, step435116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361990 : Forces 13 101 14 [1,8,0,4,6,0,7,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step410563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410564⟩, True.intro⟩, True.intro⟩, step410565⟩, True.intro⟩, True.intro⟩, step410566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276979 : Forces 13 101 13 [1,8,0,4,6,0,7,12,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361990
  decide +kernel

theorem step276980 : Forces 13 101 13 [1,8,0,4,6,0,7,0,12,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step189361 : Forces 13 101 12 [1,8,0,4,6,0,7,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step276976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276977⟩, True.intro⟩, True.intro⟩, step276978⟩, True.intro⟩, step276979⟩, step276980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119120 : Forces 13 101 11 [1,8,0,4,6,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189357⟩, True.intro⟩, True.intro⟩, step189358⟩, True.intro⟩, step189359⟩, step189360⟩, step189361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64659 : Forces 13 101 10 [1,8,0,4,6,0,7,0,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step119120
  decide +kernel

theorem step30503 : Forces 13 101 9 [1,8,0,4,6,0,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64659
  decide +kernel

theorem step30504 : Forces 13 101 9 [1,0,8,4,6,0,7,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step30505 : Forces 13 101 9 [1,0,0,4,6,8,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step30506 : Forces 13 101 9 [1,0,0,4,6,0,7,8,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step30507 : Forces 13 101 9 [1,0,0,4,6,0,7,0,8,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0x32629264b41c99062883106962882),(588,p 0x3262924c941c78e62873105922082),(883,p 0xa1082)] ?_
  decide +kernel

theorem step30508 : Forces 13 101 9 [1,0,0,4,6,0,7,0,0,8,2,3] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step14002 : Forces 13 101 8 [1,0,0,4,6,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30503⟩, step30504⟩, True.intro⟩, True.intro⟩, step30505⟩, True.intro⟩, step30506⟩, step30507⟩, step30508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14003 : Forces 13 101 8 [1,0,0,4,6,0,0,7,0,0,2,3] [] Required := by
  refine priced 9999 [(202,p 0x65931283299062883106962882),(572,p 0x65931282689062883106962882),(202,p 0x65931282689062883105962882),(34,p 0x65931282688e62863105962882),(34,p 0x324a5244631848a1082),(33,p 0xc92948839c48a1082),(34,p 0x324a5220e70a1082)] ?_
  decide +kernel

theorem step30509 : Forces 13 101 9 [1,0,0,4,6,0,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step30510 : Forces 13 101 9 [1,8,0,4,6,0,0,0,7,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x3262926534c8314398834518828c2),(1,p 0x326292653447314398834518828c2),(2,p 0xa52889e318c),(2,p 0x39ce)] ?_
  decide +kernel

theorem step30511 : Forces 13 101 9 [1,0,8,4,6,0,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step30512 : Forces 13 101 9 [1,0,0,4,6,8,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(846,p 0x32629265324e61072883906962882),(149,p 0x3262924d11ce60e72873905922082),(249,p 0xc98a4913c739848a1082),(298,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step30513 : Forces 13 101 9 [1,0,0,4,6,0,8,0,7,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0x32629264b41c99062883106962882),(588,p 0x3262924c941c78e62873105922082),(883,p 0xa1082)] ?_
  decide +kernel

theorem step30514 : Forces 13 101 9 [1,0,0,4,6,0,0,8,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step30515 : Forces 13 101 9 [1,0,0,4,6,0,0,0,7,8,2,3] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step14004 : Forces 13 101 8 [1,0,0,4,6,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30510⟩, step30511⟩, True.intro⟩, True.intro⟩, step30512⟩, step30513⟩, step30514⟩, True.intro⟩, step30515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14005 : Forces 13 101 8 [1,0,0,4,6,0,0,0,0,7,2,3] [] Required := by
  refine priced 9998 [(204,p 0x32caa89062883106962882),(102,p 0x32caa89062873106962882),(306,p 0x32caa89062873105962882),(204,p 0x32ba689062873105962882),(102,p 0x329a289062873105962882),(204,p 0x329a288e62873105922082),(715,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step6717 : Forces 13 101 7 [1,0,0,4,6,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13999⟩, step14000⟩, True.intro⟩, True.intro⟩, step14001⟩, step14002⟩, step14003⟩, step14004⟩, step14005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14006 : Forces 13 101 8 [1,0,0,4,0,6,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

end Pure13L101
