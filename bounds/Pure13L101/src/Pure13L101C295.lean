import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step109492 : Forces 13 101 11 [1,5,0,9,2,0,8,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109493 : Forces 13 101 11 [1,5,10,9,2,0,8,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step109494 : Forces 13 101 11 [1,5,0,9,2,10,8,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xcb2a928388418420a34518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step264114 : Forces 13 101 13 [1,5,0,9,2,0,8,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step264115 : Forces 13 101 13 [1,5,12,9,2,0,8,10,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step264116 : Forces 13 101 13 [1,5,0,9,2,12,8,10,0,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step354190 : Forces 13 101 14 [1,5,0,9,2,0,8,10,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354191 : Forces 13 101 14 [1,5,13,9,2,0,8,10,12,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step406454 : Forces 13 101 15 [1,5,0,9,2,13,8,10,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406455 : Forces 13 101 15 [1,5,14,9,2,13,8,10,12,0,4,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step406456 : Forces 13 101 15 [1,5,0,9,2,13,8,10,12,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354192 : Forces 13 101 14 [1,5,0,9,2,13,8,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step406454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406457 : Forces 13 101 15 [1,5,0,9,2,0,8,10,12,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406458 : Forces 13 101 15 [1,5,14,9,2,0,8,10,12,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step406459 : Forces 13 101 15 [1,5,0,9,2,14,8,10,12,13,4,3] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step354193 : Forces 13 101 14 [1,5,0,9,2,0,8,10,12,13,4,3] [] Required := by
  refine splitGap ?_ step406457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406458⟩, True.intro⟩, True.intro⟩, step406459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264117 : Forces 13 101 13 [1,5,0,9,2,0,8,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step354190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354191⟩, True.intro⟩, True.intro⟩, step354192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354194 : Forces 13 101 14 [1,5,0,9,2,0,8,10,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step354195 : Forces 13 101 14 [1,5,13,9,2,0,8,10,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406460 : Forces 13 101 15 [1,5,0,9,2,13,8,10,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406461 : Forces 13 101 15 [1,5,14,9,2,13,8,10,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406462 : Forces 13 101 15 [1,5,0,9,2,13,8,10,14,12,4,3] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step354196 : Forces 13 101 14 [1,5,0,9,2,13,8,10,0,12,4,3] [] Required := by
  refine splitGap ?_ step406460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406463 : Forces 13 101 15 [1,5,0,9,2,0,8,10,13,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406464 : Forces 13 101 15 [1,5,14,9,2,0,8,10,13,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406465 : Forces 13 101 15 [1,5,0,9,2,14,8,10,13,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step354197 : Forces 13 101 14 [1,5,0,9,2,0,8,10,13,12,4,3] [] Required := by
  refine splitGap ?_ step406463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406464⟩, True.intro⟩, True.intro⟩, step406465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264118 : Forces 13 101 13 [1,5,0,9,2,0,8,10,0,12,4,3] [] Required := by
  refine splitGap ?_ step354194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354195⟩, True.intro⟩, True.intro⟩, step354196⟩, True.intro⟩, True.intro⟩, step354197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176201 : Forces 13 101 12 [1,5,0,9,2,0,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step264114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264115⟩, True.intro⟩, True.intro⟩, step264116⟩, True.intro⟩, True.intro⟩, step264117⟩, step264118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109495 : Forces 13 101 11 [1,5,0,9,2,0,8,10,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step176201
  decide +kernel

theorem step264119 : Forces 13 101 13 [1,5,0,9,2,0,8,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step264120 : Forces 13 101 13 [1,5,12,9,2,0,8,0,10,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step264121 : Forces 13 101 13 [1,5,0,9,2,12,8,0,10,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step354198 : Forces 13 101 14 [1,5,0,9,2,0,8,12,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354199 : Forces 13 101 14 [1,5,13,9,2,0,8,12,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step406466 : Forces 13 101 15 [1,5,0,9,2,13,8,12,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406467 : Forces 13 101 15 [1,5,14,9,2,13,8,12,10,0,4,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step406468 : Forces 13 101 15 [1,5,0,9,2,13,8,12,10,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354200 : Forces 13 101 14 [1,5,0,9,2,13,8,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step406466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354201 : Forces 13 101 14 [1,5,0,9,2,0,8,12,10,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264122 : Forces 13 101 13 [1,5,0,9,2,0,8,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step354198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354199⟩, True.intro⟩, True.intro⟩, step354200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354202 : Forces 13 101 14 [1,5,0,9,2,0,8,0,10,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354203 : Forces 13 101 14 [1,5,13,9,2,0,8,0,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406469 : Forces 13 101 15 [1,5,0,9,2,13,8,0,10,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step406470 : Forces 13 101 15 [1,5,14,9,2,13,8,0,10,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406471 : Forces 13 101 15 [1,5,0,9,2,13,8,14,10,12,4,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step354204 : Forces 13 101 14 [1,5,0,9,2,13,8,0,10,12,4,3] [] Required := by
  refine splitGap ?_ step406469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406472 : Forces 13 101 15 [1,5,0,9,2,0,8,13,10,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406473 : Forces 13 101 15 [1,5,14,9,2,0,8,13,10,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406474 : Forces 13 101 15 [1,5,0,9,2,14,8,13,10,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step354205 : Forces 13 101 14 [1,5,0,9,2,0,8,13,10,12,4,3] [] Required := by
  refine splitGap ?_ step406472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406473⟩, True.intro⟩, True.intro⟩, step406474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264123 : Forces 13 101 13 [1,5,0,9,2,0,8,0,10,12,4,3] [] Required := by
  refine splitGap ?_ step354202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354203⟩, True.intro⟩, True.intro⟩, step354204⟩, True.intro⟩, step354205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176202 : Forces 13 101 12 [1,5,0,9,2,0,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step264119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264120⟩, True.intro⟩, True.intro⟩, step264121⟩, True.intro⟩, step264122⟩, True.intro⟩, step264123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109496 : Forces 13 101 11 [1,5,0,9,2,0,8,0,10,0,4,3] [] Required := by
  refine advance 3 5 ?_ step176202
  decide +kernel

theorem step264124 : Forces 13 101 13 [1,5,0,9,2,0,8,0,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step264125 : Forces 13 101 13 [1,5,12,9,2,0,8,0,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264126 : Forces 13 101 13 [1,5,0,9,2,12,8,0,0,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step354206 : Forces 13 101 14 [1,5,0,9,2,0,8,12,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step354207 : Forces 13 101 14 [1,5,13,9,2,0,8,12,0,10,4,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a04a4e4483143988)] ?_
  decide +kernel

theorem step354208 : Forces 13 101 14 [1,5,0,9,2,13,8,12,0,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step433195 : Forces 13 101 16 [1,5,0,9,2,0,8,12,13,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433196 : Forces 13 101 16 [1,5,15,9,2,0,8,12,13,10,4,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step433197 : Forces 13 101 16 [1,5,0,9,2,15,8,12,13,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406475 : Forces 13 101 15 [1,5,0,9,2,0,8,12,13,10,4,3] [] Required := by
  refine splitGap ?_ step433195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433196⟩, True.intro⟩, True.intro⟩, step433197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354209 : Forces 13 101 14 [1,5,0,9,2,0,8,12,13,10,4,3] [] Required := by
  refine advance 9 11 ?_ step406475
  decide +kernel

theorem step264127 : Forces 13 101 13 [1,5,0,9,2,0,8,12,0,10,4,3] [] Required := by
  refine splitGap ?_ step354206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354207⟩, True.intro⟩, True.intro⟩, step354208⟩, True.intro⟩, True.intro⟩, step354209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354210 : Forces 13 101 14 [1,5,0,9,2,0,8,0,12,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354211 : Forces 13 101 14 [1,5,13,9,2,0,8,0,12,10,4,3] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step354212 : Forces 13 101 14 [1,5,0,9,2,13,8,0,12,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step433198 : Forces 13 101 16 [1,5,0,9,2,0,8,13,12,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433199 : Forces 13 101 16 [1,5,15,9,2,0,8,13,12,10,4,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step433200 : Forces 13 101 16 [1,5,0,9,2,15,8,13,12,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406476 : Forces 13 101 15 [1,5,0,9,2,0,8,13,12,10,4,3] [] Required := by
  refine splitGap ?_ step433198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433199⟩, True.intro⟩, True.intro⟩, step433200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354213 : Forces 13 101 14 [1,5,0,9,2,0,8,13,12,10,4,3] [] Required := by
  refine advance 9 11 ?_ step406476
  decide +kernel

theorem step264128 : Forces 13 101 13 [1,5,0,9,2,0,8,0,12,10,4,3] [] Required := by
  refine splitGap ?_ step354210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354211⟩, True.intro⟩, True.intro⟩, step354212⟩, True.intro⟩, step354213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176203 : Forces 13 101 12 [1,5,0,9,2,0,8,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step264124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264125⟩, True.intro⟩, True.intro⟩, step264126⟩, True.intro⟩, step264127⟩, step264128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109497 : Forces 13 101 11 [1,5,0,9,2,0,8,0,0,10,4,3] [] Required := by
  refine advance 3 5 ?_ step176203
  decide +kernel

theorem step57357 : Forces 13 101 10 [1,5,0,9,2,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step109492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109493⟩, True.intro⟩, True.intro⟩, step109494⟩, True.intro⟩, step109495⟩, step109496⟩, step109497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109498 : Forces 13 101 11 [1,5,0,0,2,9,8,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step109499 : Forces 13 101 11 [1,5,10,0,2,9,8,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5d344841c2908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step109500 : Forces 13 101 11 [1,5,0,10,2,9,8,0,0,0,4,3] [] Required := by
  refine priced 10001 [(556,p 0x19659290712830941442083c618830c2),(277,p 0xcb29928388418420a34518828c2),(1111,p 0xba64210),(556,p 0x2a4a52)] ?_
  decide +kernel

theorem step264129 : Forces 13 101 13 [1,5,0,0,2,9,8,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264130 : Forces 13 101 13 [1,5,12,0,2,9,8,10,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step354214 : Forces 13 101 14 [1,5,0,12,2,9,8,10,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354215 : Forces 13 101 14 [1,5,13,12,2,9,8,10,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step354216 : Forces 13 101 14 [1,5,0,12,2,9,8,10,13,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step354217 : Forces 13 101 14 [1,5,0,12,2,9,8,10,0,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step264131 : Forces 13 101 13 [1,5,0,12,2,9,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step354214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354216⟩, step354217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354218 : Forces 13 101 14 [1,5,0,0,2,9,8,10,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354219 : Forces 13 101 14 [1,5,13,0,2,9,8,10,12,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step406477 : Forces 13 101 15 [1,5,0,13,2,9,8,10,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406478 : Forces 13 101 15 [1,5,14,13,2,9,8,10,12,0,4,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step406479 : Forces 13 101 15 [1,5,0,13,2,9,8,10,12,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step354220 : Forces 13 101 14 [1,5,0,13,2,9,8,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step406477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354221 : Forces 13 101 14 [1,5,0,0,2,9,8,10,12,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step264132 : Forces 13 101 13 [1,5,0,0,2,9,8,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step354218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354219⟩, step354220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264133 : Forces 13 101 13 [1,5,0,0,2,9,8,10,0,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step176204 : Forces 13 101 12 [1,5,0,0,2,9,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step264129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264130⟩, step264131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264132⟩, step264133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109501 : Forces 13 101 11 [1,5,0,0,2,9,8,10,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176204
  decide +kernel

theorem step264134 : Forces 13 101 13 [1,5,0,0,2,9,8,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step264135 : Forces 13 101 13 [1,5,12,0,2,9,8,0,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step354222 : Forces 13 101 14 [1,5,0,12,2,9,8,0,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354223 : Forces 13 101 14 [1,5,13,12,2,9,8,0,10,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step354224 : Forces 13 101 14 [1,5,0,12,2,9,8,13,10,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step354225 : Forces 13 101 14 [1,5,0,12,2,9,8,0,10,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step264136 : Forces 13 101 13 [1,5,0,12,2,9,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step354222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354224⟩, True.intro⟩, step354225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354226 : Forces 13 101 14 [1,5,0,0,2,9,8,12,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354227 : Forces 13 101 14 [1,5,13,0,2,9,8,12,10,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step406480 : Forces 13 101 15 [1,5,0,13,2,9,8,12,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406481 : Forces 13 101 15 [1,5,14,13,2,9,8,12,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step406482 : Forces 13 101 15 [1,5,0,13,2,9,8,12,10,14,4,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step354228 : Forces 13 101 14 [1,5,0,13,2,9,8,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step406480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354229 : Forces 13 101 14 [1,5,0,0,2,9,8,12,10,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264137 : Forces 13 101 13 [1,5,0,0,2,9,8,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step354226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354227⟩, step354228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264138 : Forces 13 101 13 [1,5,0,0,2,9,8,0,10,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step176205 : Forces 13 101 12 [1,5,0,0,2,9,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step264134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264135⟩, step264136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264137⟩, True.intro⟩, step264138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109502 : Forces 13 101 11 [1,5,0,0,2,9,8,0,10,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176205
  decide +kernel

theorem step109503 : Forces 13 101 11 [1,5,0,0,2,9,8,0,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step57358 : Forces 13 101 10 [1,5,0,0,2,9,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step109498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109499⟩, step109500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109501⟩, step109502⟩, step109503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109504 : Forces 13 101 11 [1,5,0,0,2,0,8,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176206 : Forces 13 101 12 [1,5,10,0,2,0,8,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176207 : Forces 13 101 12 [1,5,10,11,2,0,8,9,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step264139 : Forces 13 101 13 [1,5,10,0,2,11,8,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step264140 : Forces 13 101 13 [1,5,10,12,2,11,8,9,0,0,4,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step264141 : Forces 13 101 13 [1,5,10,0,2,11,8,9,12,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264142 : Forces 13 101 13 [1,5,10,0,2,11,8,9,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176208 : Forces 13 101 12 [1,5,10,0,2,11,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step264139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264141⟩, step264142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264143 : Forces 13 101 13 [1,5,10,0,2,0,8,9,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264144 : Forces 13 101 13 [1,5,10,12,2,0,8,9,11,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step264145 : Forces 13 101 13 [1,5,10,0,2,12,8,9,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step264146 : Forces 13 101 13 [1,5,10,0,2,0,8,9,11,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176209 : Forces 13 101 12 [1,5,10,0,2,0,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step264143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264144⟩, True.intro⟩, step264145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176210 : Forces 13 101 12 [1,5,10,0,2,0,8,9,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109505 : Forces 13 101 11 [1,5,10,0,2,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step176206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176207⟩, True.intro⟩, step176208⟩, True.intro⟩, True.intro⟩, step176209⟩, step176210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176211 : Forces 13 101 12 [1,5,0,10,2,0,8,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step176212 : Forces 13 101 12 [1,5,11,10,2,0,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step406483 : Forces 13 101 15 [1,5,0,10,2,11,8,9,0,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step406484 : Forces 13 101 15 [1,5,14,10,2,11,8,9,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step406485 : Forces 13 101 15 [1,5,0,10,2,11,8,9,14,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step406486 : Forces 13 101 15 [1,5,0,10,2,11,8,9,0,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354230 : Forces 13 101 14 [1,5,0,10,2,11,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step406483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406485⟩, step406486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264147 : Forces 13 101 13 [1,5,0,10,2,11,8,9,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354230
  decide +kernel

theorem step176213 : Forces 13 101 12 [1,5,0,10,2,11,8,9,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264147
  decide +kernel

theorem step354231 : Forces 13 101 14 [1,5,0,10,2,0,8,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354232 : Forces 13 101 14 [1,5,13,10,2,0,8,9,11,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step354233 : Forces 13 101 14 [1,5,0,10,2,13,8,9,11,0,4,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354234 : Forces 13 101 14 [1,5,0,10,2,0,8,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264148 : Forces 13 101 13 [1,5,0,10,2,0,8,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step354231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354232⟩, True.intro⟩, True.intro⟩, step354233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176214 : Forces 13 101 12 [1,5,0,10,2,0,8,9,11,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264148
  decide +kernel

theorem step354235 : Forces 13 101 14 [1,5,0,10,2,0,8,9,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step354236 : Forces 13 101 14 [1,5,13,10,2,0,8,9,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354237 : Forces 13 101 14 [1,5,0,10,2,13,8,9,0,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step406487 : Forces 13 101 15 [1,5,0,10,2,0,8,9,13,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406488 : Forces 13 101 15 [1,5,14,10,2,0,8,9,13,11,4,3] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step406489 : Forces 13 101 15 [1,5,0,10,2,14,8,9,13,11,4,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step354238 : Forces 13 101 14 [1,5,0,10,2,0,8,9,13,11,4,3] [] Required := by
  refine splitGap ?_ step406487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406488⟩, True.intro⟩, True.intro⟩, step406489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264149 : Forces 13 101 13 [1,5,0,10,2,0,8,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step354235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354236⟩, True.intro⟩, True.intro⟩, step354237⟩, True.intro⟩, True.intro⟩, step354238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176215 : Forces 13 101 12 [1,5,0,10,2,0,8,9,0,11,4,3] [] Required := by
  refine advance 3 5 ?_ step264149
  decide +kernel

theorem step109506 : Forces 13 101 11 [1,5,0,10,2,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step176211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176212⟩, True.intro⟩, True.intro⟩, step176213⟩, True.intro⟩, True.intro⟩, step176214⟩, step176215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176216 : Forces 13 101 12 [1,5,0,0,2,10,8,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step176217 : Forces 13 101 12 [1,5,11,0,2,10,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step406490 : Forces 13 101 15 [1,5,0,11,2,10,8,9,0,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step406491 : Forces 13 101 15 [1,5,14,11,2,10,8,9,0,0,4,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step406492 : Forces 13 101 15 [1,5,0,11,2,10,8,9,14,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step406493 : Forces 13 101 15 [1,5,0,11,2,10,8,9,0,14,4,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step354239 : Forces 13 101 14 [1,5,0,11,2,10,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step406490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406492⟩, step406493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264150 : Forces 13 101 13 [1,5,0,11,2,10,8,9,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step354239
  decide +kernel

theorem step176218 : Forces 13 101 12 [1,5,0,11,2,10,8,9,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264150
  decide +kernel

theorem step176219 : Forces 13 101 12 [1,5,0,0,2,10,8,9,11,0,4,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step176220 : Forces 13 101 12 [1,5,0,0,2,10,8,9,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step109507 : Forces 13 101 11 [1,5,0,0,2,10,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step176216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176217⟩, step176218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176219⟩, step176220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176221 : Forces 13 101 12 [1,5,0,0,2,0,8,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step176222 : Forces 13 101 12 [1,5,11,0,2,0,8,9,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step264151 : Forces 13 101 13 [1,5,0,11,2,0,8,9,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step264152 : Forces 13 101 13 [1,5,12,11,2,0,8,9,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step264153 : Forces 13 101 13 [1,5,0,11,2,12,8,9,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264154 : Forces 13 101 13 [1,5,0,11,2,0,8,9,10,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176223 : Forces 13 101 12 [1,5,0,11,2,0,8,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step264151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264152⟩, True.intro⟩, True.intro⟩, step264153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176224 : Forces 13 101 12 [1,5,0,0,2,11,8,9,10,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step264155 : Forces 13 101 13 [1,5,0,0,2,0,8,9,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step264156 : Forces 13 101 13 [1,5,12,0,2,0,8,9,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step264157 : Forces 13 101 13 [1,5,0,12,2,0,8,9,10,11,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step264158 : Forces 13 101 13 [1,5,0,0,2,12,8,9,10,11,4,3] [] Required := by
  refine priced 11 [(2,p 0xd24318818c2),(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step176225 : Forces 13 101 12 [1,5,0,0,2,0,8,9,10,11,4,3] [] Required := by
  refine splitGap ?_ step264155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264156⟩, step264157⟩, True.intro⟩, step264158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109508 : Forces 13 101 11 [1,5,0,0,2,0,8,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step176221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176222⟩, step176223⟩, True.intro⟩, step176224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109509 : Forces 13 101 11 [1,5,0,0,2,0,8,9,0,10,4,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step57359 : Forces 13 101 10 [1,5,0,0,2,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step109504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109505⟩, step109506⟩, True.intro⟩, step109507⟩, True.intro⟩, True.intro⟩, step109508⟩, step109509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109510 : Forces 13 101 11 [1,5,0,0,2,0,8,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176226 : Forces 13 101 12 [1,5,10,0,2,0,8,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176227 : Forces 13 101 12 [1,5,10,11,2,0,8,0,9,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step264159 : Forces 13 101 13 [1,5,10,0,2,11,8,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264160 : Forces 13 101 13 [1,5,10,12,2,11,8,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step264161 : Forces 13 101 13 [1,5,10,0,2,11,8,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264162 : Forces 13 101 13 [1,5,10,0,2,11,8,0,9,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176228 : Forces 13 101 12 [1,5,10,0,2,11,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step264159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264161⟩, True.intro⟩, step264162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264163 : Forces 13 101 13 [1,5,10,0,2,0,8,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264164 : Forces 13 101 13 [1,5,10,12,2,0,8,11,9,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step264165 : Forces 13 101 13 [1,5,10,0,2,12,8,11,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step264166 : Forces 13 101 13 [1,5,10,0,2,0,8,11,9,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176229 : Forces 13 101 12 [1,5,10,0,2,0,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step264163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264164⟩, True.intro⟩, step264165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176230 : Forces 13 101 12 [1,5,10,0,2,0,8,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109511 : Forces 13 101 11 [1,5,10,0,2,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step176226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176227⟩, True.intro⟩, step176228⟩, True.intro⟩, step176229⟩, True.intro⟩, step176230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176231 : Forces 13 101 12 [1,5,0,10,2,0,8,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step176232 : Forces 13 101 12 [1,5,11,10,2,0,8,0,9,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step406494 : Forces 13 101 15 [1,5,0,10,2,11,8,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406495 : Forces 13 101 15 [1,5,14,10,2,11,8,0,9,0,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step406496 : Forces 13 101 15 [1,5,0,10,2,11,8,14,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step406497 : Forces 13 101 15 [1,5,0,10,2,11,8,0,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354240 : Forces 13 101 14 [1,5,0,10,2,11,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step406494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406496⟩, True.intro⟩, step406497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264167 : Forces 13 101 13 [1,5,0,10,2,11,8,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354240
  decide +kernel

theorem step176233 : Forces 13 101 12 [1,5,0,10,2,11,8,0,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264167
  decide +kernel

theorem step354241 : Forces 13 101 14 [1,5,0,10,2,0,8,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354242 : Forces 13 101 14 [1,5,13,10,2,0,8,11,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step406498 : Forces 13 101 15 [1,5,0,10,2,13,8,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406499 : Forces 13 101 15 [1,5,14,10,2,13,8,11,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406500 : Forces 13 101 15 [1,5,0,10,2,13,8,11,9,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354243 : Forces 13 101 14 [1,5,0,10,2,13,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step406498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354244 : Forces 13 101 14 [1,5,0,10,2,0,8,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264168 : Forces 13 101 13 [1,5,0,10,2,0,8,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step354241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354242⟩, True.intro⟩, True.intro⟩, step354243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176234 : Forces 13 101 12 [1,5,0,10,2,0,8,11,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264168
  decide +kernel

theorem step354245 : Forces 13 101 14 [1,5,0,10,2,0,8,0,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354246 : Forces 13 101 14 [1,5,13,10,2,0,8,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354247 : Forces 13 101 14 [1,5,0,10,2,13,8,0,9,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step406501 : Forces 13 101 15 [1,5,0,10,2,0,8,13,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406502 : Forces 13 101 15 [1,5,14,10,2,0,8,13,9,11,4,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step406503 : Forces 13 101 15 [1,5,0,10,2,14,8,13,9,11,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step354248 : Forces 13 101 14 [1,5,0,10,2,0,8,13,9,11,4,3] [] Required := by
  refine splitGap ?_ step406501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406502⟩, True.intro⟩, True.intro⟩, step406503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264169 : Forces 13 101 13 [1,5,0,10,2,0,8,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step354245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354246⟩, True.intro⟩, True.intro⟩, step354247⟩, True.intro⟩, step354248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176235 : Forces 13 101 12 [1,5,0,10,2,0,8,0,9,11,4,3] [] Required := by
  refine advance 3 5 ?_ step264169
  decide +kernel

theorem step109512 : Forces 13 101 11 [1,5,0,10,2,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step176231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176232⟩, True.intro⟩, True.intro⟩, step176233⟩, True.intro⟩, step176234⟩, True.intro⟩, step176235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176236 : Forces 13 101 12 [1,5,0,0,2,10,8,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354249 : Forces 13 101 14 [1,5,11,0,2,10,8,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354250 : Forces 13 101 14 [1,5,11,13,2,10,8,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step406504 : Forces 13 101 15 [1,5,11,0,2,10,8,13,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406505 : Forces 13 101 15 [1,5,11,14,2,10,8,13,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step406506 : Forces 13 101 15 [1,5,11,0,2,10,8,13,9,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step354251 : Forces 13 101 14 [1,5,11,0,2,10,8,13,9,0,4,3] [] Required := by
  refine splitGap ?_ step406504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354252 : Forces 13 101 14 [1,5,11,0,2,10,8,0,9,13,4,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step264170 : Forces 13 101 13 [1,5,11,0,2,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step354249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354251⟩, True.intro⟩, step354252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176237 : Forces 13 101 12 [1,5,11,0,2,10,8,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264170
  decide +kernel

theorem step406507 : Forces 13 101 15 [1,5,0,11,2,10,8,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406508 : Forces 13 101 15 [1,5,14,11,2,10,8,0,9,0,4,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step406509 : Forces 13 101 15 [1,5,0,11,2,10,8,14,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step406510 : Forces 13 101 15 [1,5,0,11,2,10,8,0,9,14,4,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step354253 : Forces 13 101 14 [1,5,0,11,2,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step406507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406509⟩, True.intro⟩, step406510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264171 : Forces 13 101 13 [1,5,0,11,2,10,8,0,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step354253
  decide +kernel

theorem step176238 : Forces 13 101 12 [1,5,0,11,2,10,8,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264171
  decide +kernel

theorem step176239 : Forces 13 101 12 [1,5,0,0,2,10,8,11,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step176240 : Forces 13 101 12 [1,5,0,0,2,10,8,0,9,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step109513 : Forces 13 101 11 [1,5,0,0,2,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step176236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176237⟩, step176238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176239⟩, True.intro⟩, step176240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176241 : Forces 13 101 12 [1,5,0,0,2,0,8,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step264172 : Forces 13 101 13 [1,5,11,0,2,0,8,10,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264173 : Forces 13 101 13 [1,5,11,12,2,0,8,10,9,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x64c52452904483143188)] ?_
  decide +kernel

theorem step354254 : Forces 13 101 14 [1,5,11,0,2,12,8,10,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step354255 : Forces 13 101 14 [1,5,11,13,2,12,8,10,9,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step354256 : Forces 13 101 14 [1,5,11,0,2,12,8,10,9,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step264174 : Forces 13 101 13 [1,5,11,0,2,12,8,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step354254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264175 : Forces 13 101 13 [1,5,11,0,2,0,8,10,9,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176242 : Forces 13 101 12 [1,5,11,0,2,0,8,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step264172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264173⟩, True.intro⟩, step264174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264176 : Forces 13 101 13 [1,5,0,11,2,0,8,10,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step264177 : Forces 13 101 13 [1,5,12,11,2,0,8,10,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step264178 : Forces 13 101 13 [1,5,0,11,2,12,8,10,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264179 : Forces 13 101 13 [1,5,0,11,2,0,8,10,9,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176243 : Forces 13 101 12 [1,5,0,11,2,0,8,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step264176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264177⟩, True.intro⟩, True.intro⟩, step264178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176244 : Forces 13 101 12 [1,5,0,0,2,11,8,10,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step176245 : Forces 13 101 12 [1,5,0,0,2,0,8,10,9,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step109514 : Forces 13 101 11 [1,5,0,0,2,0,8,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step176241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176242⟩, step176243⟩, True.intro⟩, step176244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176246 : Forces 13 101 12 [1,5,0,0,2,0,8,0,9,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176247 : Forces 13 101 12 [1,5,11,0,2,0,8,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step264180 : Forces 13 101 13 [1,5,0,11,2,0,8,0,9,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step264181 : Forces 13 101 13 [1,5,12,11,2,0,8,0,9,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264182 : Forces 13 101 13 [1,5,0,11,2,12,8,0,9,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step433201 : Forces 13 101 16 [1,5,0,11,2,0,8,12,9,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433202 : Forces 13 101 16 [1,5,15,11,2,0,8,12,9,10,4,3] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step433203 : Forces 13 101 16 [1,5,0,11,2,15,8,12,9,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406511 : Forces 13 101 15 [1,5,0,11,2,0,8,12,9,10,4,3] [] Required := by
  refine splitGap ?_ step433201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433202⟩, True.intro⟩, True.intro⟩, step433203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354257 : Forces 13 101 14 [1,5,0,11,2,0,8,12,9,10,4,3] [] Required := by
  refine advance 9 11 ?_ step406511
  decide +kernel

theorem step264183 : Forces 13 101 13 [1,5,0,11,2,0,8,12,9,10,4,3] [] Required := by
  refine advance 3 5 ?_ step354257
  decide +kernel

theorem step176248 : Forces 13 101 12 [1,5,0,11,2,0,8,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step264180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264181⟩, True.intro⟩, True.intro⟩, step264182⟩, True.intro⟩, step264183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176249 : Forces 13 101 12 [1,5,0,0,2,11,8,0,9,10,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step176250 : Forces 13 101 12 [1,5,0,0,2,0,8,11,9,10,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109515 : Forces 13 101 11 [1,5,0,0,2,0,8,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step176246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176247⟩, step176248⟩, True.intro⟩, step176249⟩, True.intro⟩, step176250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57360 : Forces 13 101 10 [1,5,0,0,2,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step109510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109511⟩, step109512⟩, True.intro⟩, step109513⟩, True.intro⟩, step109514⟩, True.intro⟩, step109515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109516 : Forces 13 101 11 [1,5,0,0,2,0,8,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109517 : Forces 13 101 11 [1,5,10,0,2,0,8,0,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step176251 : Forces 13 101 12 [1,5,0,10,2,0,8,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step176252 : Forces 13 101 12 [1,5,11,10,2,0,8,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176253 : Forces 13 101 12 [1,5,0,10,2,11,8,0,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step406512 : Forces 13 101 15 [1,5,0,10,2,0,8,11,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406513 : Forces 13 101 15 [1,5,14,10,2,0,8,11,0,9,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406514 : Forces 13 101 15 [1,5,0,10,2,14,8,11,0,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433204 : Forces 13 101 16 [1,5,0,10,2,0,8,11,14,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433205 : Forces 13 101 16 [1,5,15,10,2,0,8,11,14,9,4,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step433206 : Forces 13 101 16 [1,5,0,10,2,15,8,11,14,9,4,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step406515 : Forces 13 101 15 [1,5,0,10,2,0,8,11,14,9,4,3] [] Required := by
  refine splitGap ?_ step433204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433205⟩, True.intro⟩, True.intro⟩, step433206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354258 : Forces 13 101 14 [1,5,0,10,2,0,8,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step406512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406513⟩, True.intro⟩, True.intro⟩, step406514⟩, True.intro⟩, True.intro⟩, step406515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264184 : Forces 13 101 13 [1,5,0,10,2,0,8,11,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step354258
  decide +kernel

theorem step176254 : Forces 13 101 12 [1,5,0,10,2,0,8,11,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step264184
  decide +kernel

theorem step406516 : Forces 13 101 15 [1,5,0,10,2,0,8,0,11,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step406517 : Forces 13 101 15 [1,5,14,10,2,0,8,0,11,9,4,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step406518 : Forces 13 101 15 [1,5,0,10,2,14,8,0,11,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433207 : Forces 13 101 16 [1,5,0,10,2,0,8,14,11,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433208 : Forces 13 101 16 [1,5,15,10,2,0,8,14,11,9,4,3] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step433209 : Forces 13 101 16 [1,5,0,10,2,15,8,14,11,9,4,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step406519 : Forces 13 101 15 [1,5,0,10,2,0,8,14,11,9,4,3] [] Required := by
  refine splitGap ?_ step433207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433208⟩, True.intro⟩, True.intro⟩, step433209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354259 : Forces 13 101 14 [1,5,0,10,2,0,8,0,11,9,4,3] [] Required := by
  refine splitGap ?_ step406516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406517⟩, True.intro⟩, True.intro⟩, step406518⟩, True.intro⟩, step406519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264185 : Forces 13 101 13 [1,5,0,10,2,0,8,0,11,9,4,3] [] Required := by
  refine advance 9 11 ?_ step354259
  decide +kernel

theorem step176255 : Forces 13 101 12 [1,5,0,10,2,0,8,0,11,9,4,3] [] Required := by
  refine advance 3 5 ?_ step264185
  decide +kernel

theorem step109518 : Forces 13 101 11 [1,5,0,10,2,0,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step176251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176252⟩, True.intro⟩, True.intro⟩, step176253⟩, True.intro⟩, step176254⟩, step176255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109519 : Forces 13 101 11 [1,5,0,0,2,10,8,0,0,9,4,3] [] Required := by
  refine priced 8 [(1,p 0x2e990838b1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4d121071618c6),(1,p 0x1321081618c6)] ?_
  decide +kernel

theorem step176256 : Forces 13 101 12 [1,5,0,0,2,0,8,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176257 : Forces 13 101 12 [1,5,11,0,2,0,8,10,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176258 : Forces 13 101 12 [1,5,0,11,2,0,8,10,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176259 : Forces 13 101 12 [1,5,0,0,2,11,8,10,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step264186 : Forces 13 101 13 [1,5,0,0,2,0,8,10,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step264187 : Forces 13 101 13 [1,5,12,0,2,0,8,10,11,9,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step433210 : Forces 13 101 16 [1,5,0,12,2,0,8,10,11,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433211 : Forces 13 101 16 [1,5,15,12,2,0,8,10,11,9,4,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step433212 : Forces 13 101 16 [1,5,0,12,2,15,8,10,11,9,4,3] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step406520 : Forces 13 101 15 [1,5,0,12,2,0,8,10,11,9,4,3] [] Required := by
  refine splitGap ?_ step433210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433211⟩, True.intro⟩, True.intro⟩, step433212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354260 : Forces 13 101 14 [1,5,0,12,2,0,8,10,11,9,4,3] [] Required := by
  refine advance 3 5 ?_ step406520
  decide +kernel

theorem step264188 : Forces 13 101 13 [1,5,0,12,2,0,8,10,11,9,4,3] [] Required := by
  refine advance 9 11 ?_ step354260
  decide +kernel

theorem step264189 : Forces 13 101 13 [1,5,0,0,2,12,8,10,11,9,4,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step176260 : Forces 13 101 12 [1,5,0,0,2,0,8,10,11,9,4,3] [] Required := by
  refine splitGap ?_ step264186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264187⟩, step264188⟩, True.intro⟩, step264189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109520 : Forces 13 101 11 [1,5,0,0,2,0,8,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step176256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176257⟩, step176258⟩, True.intro⟩, step176259⟩, True.intro⟩, True.intro⟩, step176260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176261 : Forces 13 101 12 [1,5,0,0,2,0,8,0,10,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176262 : Forces 13 101 12 [1,5,11,0,2,0,8,0,10,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176263 : Forces 13 101 12 [1,5,0,11,2,0,8,0,10,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176264 : Forces 13 101 12 [1,5,0,0,2,11,8,0,10,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176265 : Forces 13 101 12 [1,5,0,0,2,0,8,11,10,9,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109521 : Forces 13 101 11 [1,5,0,0,2,0,8,0,10,9,4,3] [] Required := by
  refine splitGap ?_ step176261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176262⟩, step176263⟩, True.intro⟩, step176264⟩, True.intro⟩, step176265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57361 : Forces 13 101 10 [1,5,0,0,2,0,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step109516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109517⟩, step109518⟩, True.intro⟩, step109519⟩, True.intro⟩, step109520⟩, step109521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57362 : Forces 13 101 10 [1,5,0,0,2,0,0,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
