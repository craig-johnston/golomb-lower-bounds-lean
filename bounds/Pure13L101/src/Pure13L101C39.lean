import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22473 : Forces 13 101 9 [1,2,0,0,0,0,6,0,0,4,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22474 : Forces 13 101 9 [1,2,8,0,0,0,6,0,0,4,7,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step50501 : Forces 13 101 10 [1,2,0,8,0,0,6,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50502 : Forces 13 101 10 [1,2,9,8,0,0,6,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101120 : Forces 13 101 11 [1,2,0,8,9,0,6,0,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101121 : Forces 13 101 11 [1,2,10,8,9,0,6,0,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101122 : Forces 13 101 11 [1,2,0,8,9,10,6,0,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101123 : Forces 13 101 11 [1,2,0,8,9,0,6,10,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101124 : Forces 13 101 11 [1,2,0,8,9,0,6,0,10,4,7,5] [] Required := by
  refine priced 10000 [(247,p 0x325a0e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2),(741,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step50503 : Forces 13 101 10 [1,2,0,8,9,0,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step101120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101121⟩, True.intro⟩, True.intro⟩, step101122⟩, True.intro⟩, step101123⟩, step101124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101125 : Forces 13 101 11 [1,2,0,8,0,9,6,0,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101126 : Forces 13 101 11 [1,2,10,8,0,9,6,0,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349199 : Forces 13 101 14 [1,2,0,8,10,9,6,0,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349200 : Forces 13 101 14 [1,2,13,8,10,9,6,0,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349201 : Forces 13 101 14 [1,2,0,8,10,9,6,13,0,4,7,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step349202 : Forces 13 101 14 [1,2,0,8,10,9,6,0,13,4,7,5] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step253314 : Forces 13 101 13 [1,2,0,8,10,9,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step349199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349201⟩, step349202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165977 : Forces 13 101 12 [1,2,0,8,10,9,6,0,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253314
  decide +kernel

theorem step101127 : Forces 13 101 11 [1,2,0,8,10,9,6,0,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165977
  decide +kernel

theorem step101128 : Forces 13 101 11 [1,2,0,8,0,9,6,10,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101129 : Forces 13 101 11 [1,2,0,8,0,9,6,0,10,4,7,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50504 : Forces 13 101 10 [1,2,0,8,0,9,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step101125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101126⟩, True.intro⟩, step101127⟩, True.intro⟩, True.intro⟩, step101128⟩, step101129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101130 : Forces 13 101 11 [1,2,0,8,0,0,6,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101131 : Forces 13 101 11 [1,2,10,8,0,0,6,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101132 : Forces 13 101 11 [1,2,0,8,10,0,6,9,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step101133 : Forces 13 101 11 [1,2,0,8,0,10,6,9,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101134 : Forces 13 101 11 [1,2,0,8,0,0,6,9,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50505 : Forces 13 101 10 [1,2,0,8,0,0,6,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step101130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101131⟩, True.intro⟩, step101132⟩, step101133⟩, True.intro⟩, True.intro⟩, step101134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50506 : Forces 13 101 10 [1,2,0,8,0,0,6,0,9,4,7,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22475 : Forces 13 101 9 [1,2,0,8,0,0,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50502⟩, True.intro⟩, step50503⟩, step50504⟩, True.intro⟩, step50505⟩, step50506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50507 : Forces 13 101 10 [1,2,0,0,8,0,6,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50508 : Forces 13 101 10 [1,2,9,0,8,0,6,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101135 : Forces 13 101 11 [1,2,0,9,8,0,6,0,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101136 : Forces 13 101 11 [1,2,10,9,8,0,6,0,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101137 : Forces 13 101 11 [1,2,0,9,8,10,6,0,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101138 : Forces 13 101 11 [1,2,0,9,8,0,6,10,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101139 : Forces 13 101 11 [1,2,0,9,8,0,6,0,10,4,7,5] [] Required := by
  refine priced 10000 [(247,p 0x325a0e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2),(741,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step50509 : Forces 13 101 10 [1,2,0,9,8,0,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step101135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101136⟩, True.intro⟩, True.intro⟩, step101137⟩, True.intro⟩, step101138⟩, step101139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50510 : Forces 13 101 10 [1,2,0,0,8,9,6,0,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101140 : Forces 13 101 11 [1,2,0,0,8,0,6,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101141 : Forces 13 101 11 [1,2,10,0,8,0,6,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101142 : Forces 13 101 11 [1,2,0,10,8,0,6,9,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step101143 : Forces 13 101 11 [1,2,0,0,8,10,6,9,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101144 : Forces 13 101 11 [1,2,0,0,8,0,6,9,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50511 : Forces 13 101 10 [1,2,0,0,8,0,6,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step101140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101141⟩, step101142⟩, True.intro⟩, step101143⟩, True.intro⟩, True.intro⟩, step101144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50512 : Forces 13 101 10 [1,2,0,0,8,0,6,0,9,4,7,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22476 : Forces 13 101 9 [1,2,0,0,8,0,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50508⟩, step50509⟩, True.intro⟩, step50510⟩, True.intro⟩, step50511⟩, step50512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50513 : Forces 13 101 10 [1,2,0,0,0,8,6,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step50514 : Forces 13 101 10 [1,2,9,0,0,8,6,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101145 : Forces 13 101 11 [1,2,0,9,0,8,6,0,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101146 : Forces 13 101 11 [1,2,10,9,0,8,6,0,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349203 : Forces 13 101 14 [1,2,0,9,10,8,6,0,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349204 : Forces 13 101 14 [1,2,13,9,10,8,6,0,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349205 : Forces 13 101 14 [1,2,0,9,10,8,6,13,0,4,7,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step349206 : Forces 13 101 14 [1,2,0,9,10,8,6,0,13,4,7,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step253315 : Forces 13 101 13 [1,2,0,9,10,8,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step349203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349205⟩, step349206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165978 : Forces 13 101 12 [1,2,0,9,10,8,6,0,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253315
  decide +kernel

theorem step101147 : Forces 13 101 11 [1,2,0,9,10,8,6,0,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165978
  decide +kernel

theorem step101148 : Forces 13 101 11 [1,2,0,9,0,8,6,10,0,4,7,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step101149 : Forces 13 101 11 [1,2,0,9,0,8,6,0,10,4,7,5] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step50515 : Forces 13 101 10 [1,2,0,9,0,8,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step101145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101146⟩, True.intro⟩, step101147⟩, True.intro⟩, True.intro⟩, step101148⟩, step101149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50516 : Forces 13 101 10 [1,2,0,0,9,8,6,0,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101150 : Forces 13 101 11 [1,2,0,0,0,8,6,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101151 : Forces 13 101 11 [1,2,10,0,0,8,6,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349207 : Forces 13 101 14 [1,2,0,10,0,8,6,9,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349208 : Forces 13 101 14 [1,2,13,10,0,8,6,9,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349209 : Forces 13 101 14 [1,2,0,10,13,8,6,9,0,4,7,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step349210 : Forces 13 101 14 [1,2,0,10,0,8,6,9,13,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step253316 : Forces 13 101 13 [1,2,0,10,0,8,6,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step349207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349208⟩, True.intro⟩, step349209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165979 : Forces 13 101 12 [1,2,0,10,0,8,6,9,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253316
  decide +kernel

theorem step101152 : Forces 13 101 11 [1,2,0,10,0,8,6,9,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165979
  decide +kernel

theorem step101153 : Forces 13 101 11 [1,2,0,0,10,8,6,9,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101154 : Forces 13 101 11 [1,2,0,0,0,8,6,9,10,4,7,5] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step50517 : Forces 13 101 10 [1,2,0,0,0,8,6,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step101150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101151⟩, step101152⟩, step101153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50518 : Forces 13 101 10 [1,2,0,0,0,8,6,0,9,4,7,5] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step22477 : Forces 13 101 9 [1,2,0,0,0,8,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50514⟩, step50515⟩, step50516⟩, True.intro⟩, True.intro⟩, step50517⟩, step50518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50519 : Forces 13 101 10 [1,2,0,0,0,0,6,8,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step50520 : Forces 13 101 10 [1,2,9,0,0,0,6,8,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step101155 : Forces 13 101 11 [1,2,0,9,0,0,6,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101156 : Forces 13 101 11 [1,2,10,9,0,0,6,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349211 : Forces 13 101 14 [1,2,0,9,10,0,6,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349212 : Forces 13 101 14 [1,2,13,9,10,0,6,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349213 : Forces 13 101 14 [1,2,0,9,10,13,6,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step349214 : Forces 13 101 14 [1,2,0,9,10,0,6,8,13,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step253317 : Forces 13 101 13 [1,2,0,9,10,0,6,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349212⟩, True.intro⟩, True.intro⟩, step349213⟩, True.intro⟩, True.intro⟩, step349214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165980 : Forces 13 101 12 [1,2,0,9,10,0,6,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253317
  decide +kernel

theorem step101157 : Forces 13 101 11 [1,2,0,9,10,0,6,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165980
  decide +kernel

theorem step101158 : Forces 13 101 11 [1,2,0,9,0,10,6,8,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101159 : Forces 13 101 11 [1,2,0,9,0,0,6,8,10,4,7,5] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step50521 : Forces 13 101 10 [1,2,0,9,0,0,6,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101156⟩, True.intro⟩, step101157⟩, step101158⟩, True.intro⟩, True.intro⟩, step101159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101160 : Forces 13 101 11 [1,2,0,0,9,0,6,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101161 : Forces 13 101 11 [1,2,10,0,9,0,6,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349215 : Forces 13 101 14 [1,2,0,10,9,0,6,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349216 : Forces 13 101 14 [1,2,13,10,9,0,6,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349217 : Forces 13 101 14 [1,2,0,10,9,13,6,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step349218 : Forces 13 101 14 [1,2,0,10,9,0,6,8,13,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step253318 : Forces 13 101 13 [1,2,0,10,9,0,6,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349216⟩, True.intro⟩, True.intro⟩, step349217⟩, True.intro⟩, True.intro⟩, step349218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165981 : Forces 13 101 12 [1,2,0,10,9,0,6,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253318
  decide +kernel

theorem step101162 : Forces 13 101 11 [1,2,0,10,9,0,6,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165981
  decide +kernel

theorem step101163 : Forces 13 101 11 [1,2,0,0,9,10,6,8,0,4,7,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step101164 : Forces 13 101 11 [1,2,0,0,9,0,6,8,10,4,7,5] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step50522 : Forces 13 101 10 [1,2,0,0,9,0,6,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101161⟩, step101162⟩, True.intro⟩, step101163⟩, True.intro⟩, True.intro⟩, step101164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101165 : Forces 13 101 11 [1,2,0,0,0,9,6,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step101166 : Forces 13 101 11 [1,2,10,0,0,9,6,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step349219 : Forces 13 101 14 [1,2,0,10,0,9,6,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349220 : Forces 13 101 14 [1,2,13,10,0,9,6,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349221 : Forces 13 101 14 [1,2,0,10,13,9,6,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step349222 : Forces 13 101 14 [1,2,0,10,0,9,6,8,13,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step253319 : Forces 13 101 13 [1,2,0,10,0,9,6,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349220⟩, True.intro⟩, step349221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165982 : Forces 13 101 12 [1,2,0,10,0,9,6,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253319
  decide +kernel

theorem step101167 : Forces 13 101 11 [1,2,0,10,0,9,6,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165982
  decide +kernel

theorem step101168 : Forces 13 101 11 [1,2,0,0,10,9,6,8,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101169 : Forces 13 101 11 [1,2,0,0,0,9,6,8,10,4,7,5] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step50523 : Forces 13 101 10 [1,2,0,0,0,9,6,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101166⟩, step101167⟩, step101168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50524 : Forces 13 101 10 [1,2,0,0,0,0,6,8,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step22478 : Forces 13 101 9 [1,2,0,0,0,0,6,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step50519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50520⟩, step50521⟩, step50522⟩, step50523⟩, True.intro⟩, True.intro⟩, step50524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22479 : Forces 13 101 9 [1,2,0,0,0,0,6,0,8,4,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10524 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step22473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22474⟩, step22475⟩, step22476⟩, step22477⟩, True.intro⟩, step22478⟩, step22479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10525 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,4,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step10526 : Forces 13 101 8 [1,2,7,0,0,0,0,6,0,4,0,5] [] Required := by
  refine priced 9999 [(526,p 0xc98b51931282a9a268a41852082902),(1053,p 0xc98b51529282289a58841842082102),(526,p 0xb5ac89a294a),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22480 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22481 : Forces 13 101 9 [1,2,8,7,0,0,0,6,0,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step22482 : Forces 13 101 9 [1,2,0,7,8,0,0,6,0,4,0,5] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step22483 : Forces 13 101 9 [1,2,0,7,0,8,0,6,0,4,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step50525 : Forces 13 101 10 [1,2,0,7,0,0,8,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50526 : Forces 13 101 10 [1,2,9,7,0,0,8,6,0,4,0,5] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step50527 : Forces 13 101 10 [1,2,0,7,9,0,8,6,0,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50528 : Forces 13 101 10 [1,2,0,7,0,9,8,6,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50529 : Forces 13 101 10 [1,2,0,7,0,0,8,6,9,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step50530 : Forces 13 101 10 [1,2,0,7,0,0,8,6,0,4,9,5] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step22484 : Forces 13 101 9 [1,2,0,7,0,0,8,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50526⟩, True.intro⟩, step50527⟩, step50528⟩, True.intro⟩, True.intro⟩, step50529⟩, True.intro⟩, step50530⟩, True.intro⟩
  decide +kernel

theorem step22485 : Forces 13 101 9 [1,2,0,7,0,0,0,6,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step50531 : Forces 13 101 10 [1,2,0,7,0,0,0,6,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50532 : Forces 13 101 10 [1,2,9,7,0,0,0,6,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50533 : Forces 13 101 10 [1,2,0,7,9,0,0,6,0,4,8,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step101170 : Forces 13 101 11 [1,2,0,7,0,9,0,6,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101171 : Forces 13 101 11 [1,2,10,7,0,9,0,6,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101172 : Forces 13 101 11 [1,2,0,7,10,9,0,6,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165983 : Forces 13 101 12 [1,2,0,7,0,9,10,6,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165984 : Forces 13 101 12 [1,2,11,7,0,9,10,6,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step404052 : Forces 13 101 15 [1,2,0,7,11,9,10,6,0,4,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404053 : Forces 13 101 15 [1,2,14,7,11,9,10,6,0,4,8,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404054 : Forces 13 101 15 [1,2,0,7,11,9,10,6,14,4,8,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step349223 : Forces 13 101 14 [1,2,0,7,11,9,10,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step404052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253320 : Forces 13 101 13 [1,2,0,7,11,9,10,6,0,4,8,5] [] Required := by
  refine advance 10 12 ?_ step349223
  decide +kernel

theorem step165985 : Forces 13 101 12 [1,2,0,7,11,9,10,6,0,4,8,5] [] Required := by
  refine advance 9 11 ?_ step253320
  decide +kernel

theorem step165986 : Forces 13 101 12 [1,2,0,7,0,9,10,6,11,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step101173 : Forces 13 101 11 [1,2,0,7,0,9,10,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step165983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165984⟩, True.intro⟩, step165985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101174 : Forces 13 101 11 [1,2,0,7,0,9,0,6,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50534 : Forces 13 101 10 [1,2,0,7,0,9,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step101170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101171⟩, True.intro⟩, step101172⟩, True.intro⟩, step101173⟩, True.intro⟩, step101174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101175 : Forces 13 101 11 [1,2,0,7,0,0,9,6,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101176 : Forces 13 101 11 [1,2,10,7,0,0,9,6,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101177 : Forces 13 101 11 [1,2,0,7,10,0,9,6,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165987 : Forces 13 101 12 [1,2,0,7,0,10,9,6,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165988 : Forces 13 101 12 [1,2,11,7,0,10,9,6,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step404055 : Forces 13 101 15 [1,2,0,7,11,10,9,6,0,4,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404056 : Forces 13 101 15 [1,2,14,7,11,10,9,6,0,4,8,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404057 : Forces 13 101 15 [1,2,0,7,11,10,9,6,14,4,8,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step349224 : Forces 13 101 14 [1,2,0,7,11,10,9,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step404055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253321 : Forces 13 101 13 [1,2,0,7,11,10,9,6,0,4,8,5] [] Required := by
  refine advance 10 12 ?_ step349224
  decide +kernel

theorem step165989 : Forces 13 101 12 [1,2,0,7,11,10,9,6,0,4,8,5] [] Required := by
  refine advance 9 11 ?_ step253321
  decide +kernel

theorem step165990 : Forces 13 101 12 [1,2,0,7,0,10,9,6,11,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step101178 : Forces 13 101 11 [1,2,0,7,0,10,9,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step165987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165988⟩, True.intro⟩, step165989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101179 : Forces 13 101 11 [1,2,0,7,0,0,9,6,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50535 : Forces 13 101 10 [1,2,0,7,0,0,9,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step101175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101176⟩, True.intro⟩, step101177⟩, step101178⟩, True.intro⟩, True.intro⟩, step101179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50536 : Forces 13 101 10 [1,2,0,7,0,0,0,6,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22486 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step50531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50532⟩, True.intro⟩, step50533⟩, step50534⟩, step50535⟩, True.intro⟩, step50536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10527 : Forces 13 101 8 [1,2,0,7,0,0,0,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step22480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22481⟩, True.intro⟩, step22482⟩, step22483⟩, step22484⟩, True.intro⟩, step22485⟩, True.intro⟩, step22486⟩, True.intro⟩
  decide +kernel

theorem step22487 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22488 : Forces 13 101 9 [1,2,8,0,7,0,0,6,0,4,0,5] [] Required := by
  refine priced 10003 [(208,p 0x64c5a8c9894154c831468a41852082902),(834,p 0x64c5a8c94941544831468a41852082902),(416,p 0x19316a1494913c63142108),(209,p 0x19316a12948f3463142108),(833,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22489 : Forces 13 101 9 [1,2,0,8,7,0,0,6,0,4,0,5] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step50537 : Forces 13 101 10 [1,2,0,0,7,8,0,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50538 : Forces 13 101 10 [1,2,9,0,7,8,0,6,0,4,0,5] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a92730839478c41862083102),(666,p 0x19316a2a4a504473982108),(667,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50539 : Forces 13 101 10 [1,2,0,9,7,8,0,6,0,4,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50540 : Forces 13 101 10 [1,2,0,0,7,8,9,6,0,4,0,5] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step50541 : Forces 13 101 10 [1,2,0,0,7,8,0,6,9,4,0,5] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step101180 : Forces 13 101 11 [1,2,0,0,7,8,0,6,0,4,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101181 : Forces 13 101 11 [1,2,10,0,7,8,0,6,0,4,9,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step101182 : Forces 13 101 11 [1,2,0,10,7,8,0,6,0,4,9,5] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step101183 : Forces 13 101 11 [1,2,0,0,7,8,10,6,0,4,9,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step101184 : Forces 13 101 11 [1,2,0,0,7,8,0,6,10,4,9,5] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step50542 : Forces 13 101 10 [1,2,0,0,7,8,0,6,0,4,9,5] [] Required := by
  refine splitGap ?_ step101180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101181⟩, step101182⟩, True.intro⟩, True.intro⟩, step101183⟩, True.intro⟩, step101184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22490 : Forces 13 101 9 [1,2,0,0,7,8,0,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50538⟩, step50539⟩, True.intro⟩, True.intro⟩, step50540⟩, True.intro⟩, step50541⟩, True.intro⟩, step50542⟩, True.intro⟩
  decide +kernel

theorem step50543 : Forces 13 101 10 [1,2,0,0,7,0,8,6,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50544 : Forces 13 101 10 [1,2,9,0,7,0,8,6,0,4,0,5] [] Required := by
  refine priced 10000 [(1020,p 0x3262d464a4a0524e44831468a41852082902),(613,p 0x19316a2a4a503c63142108),(204,p 0xc96b5063182108),(816,p 0xb5ac318c)] ?_
  decide +kernel

theorem step50545 : Forces 13 101 10 [1,2,0,9,7,0,8,6,0,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50546 : Forces 13 101 10 [1,2,0,0,7,9,8,6,0,4,0,5] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step50547 : Forces 13 101 10 [1,2,0,0,7,0,8,6,9,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step50548 : Forces 13 101 10 [1,2,0,0,7,0,8,6,0,4,9,5] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step22491 : Forces 13 101 9 [1,2,0,0,7,0,8,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step50543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50544⟩, step50545⟩, True.intro⟩, step50546⟩, True.intro⟩, True.intro⟩, step50547⟩, True.intro⟩, step50548⟩, True.intro⟩
  decide +kernel

theorem step22492 : Forces 13 101 9 [1,2,0,0,7,0,0,6,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step50549 : Forces 13 101 10 [1,2,0,0,7,0,0,6,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50550 : Forces 13 101 10 [1,2,9,0,7,0,0,6,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50551 : Forces 13 101 10 [1,2,0,9,7,0,0,6,0,4,8,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step101185 : Forces 13 101 11 [1,2,0,0,7,9,0,6,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101186 : Forces 13 101 11 [1,2,10,0,7,9,0,6,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101187 : Forces 13 101 11 [1,2,0,10,7,9,0,6,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step101188 : Forces 13 101 11 [1,2,0,0,7,9,10,6,0,4,8,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step101189 : Forces 13 101 11 [1,2,0,0,7,9,0,6,10,4,8,5] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step50552 : Forces 13 101 10 [1,2,0,0,7,9,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step101185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101186⟩, step101187⟩, True.intro⟩, True.intro⟩, step101188⟩, True.intro⟩, step101189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101190 : Forces 13 101 11 [1,2,0,0,7,0,9,6,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101191 : Forces 13 101 11 [1,2,10,0,7,0,9,6,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101192 : Forces 13 101 11 [1,2,0,10,7,0,9,6,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step101193 : Forces 13 101 11 [1,2,0,0,7,10,9,6,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step101194 : Forces 13 101 11 [1,2,0,0,7,0,9,6,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50553 : Forces 13 101 10 [1,2,0,0,7,0,9,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step101190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101191⟩, step101192⟩, True.intro⟩, step101193⟩, True.intro⟩, True.intro⟩, step101194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50554 : Forces 13 101 10 [1,2,0,0,7,0,0,6,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22493 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,4,8,5] [] Required := by
  refine splitGap ?_ step50549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50550⟩, step50551⟩, True.intro⟩, step50552⟩, step50553⟩, True.intro⟩, step50554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10528 : Forces 13 101 8 [1,2,0,0,7,0,0,6,0,4,0,5] [] Required := by
  refine splitGap ?_ step22487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22488⟩, step22489⟩, True.intro⟩, step22490⟩, step22491⟩, True.intro⟩, step22492⟩, True.intro⟩, step22493⟩, True.intro⟩
  decide +kernel

end Pure13L101
