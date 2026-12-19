import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24503 : Forces 13 101 9 [1,2,0,7,6,0,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step24504 : Forces 13 101 9 [1,2,8,7,6,0,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step106239 : Forces 13 101 11 [1,2,0,7,6,8,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step106240 : Forces 13 101 11 [1,2,10,7,6,8,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step106241 : Forces 13 101 11 [1,2,0,7,6,8,10,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step106242 : Forces 13 101 11 [1,2,0,7,6,8,0,10,0,0,5,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step106243 : Forces 13 101 11 [1,2,0,7,6,8,0,0,10,0,5,4] [] Required := by
  refine priced 9997 [(476,p 0x19314932992730839439c834618830c2),(476,p 0x1931492a990730739439c82c518828c2),(2381,p 0x294a2239ce)] ?_
  decide +kernel

theorem step106244 : Forces 13 101 11 [1,2,0,7,6,8,0,0,0,10,5,4] [] Required := by
  refine priced 9998 [(833,p 0xcae990730839439c834618830c2),(3334,p 0x9a239ce)] ?_
  decide +kernel

theorem step54957 : Forces 13 101 10 [1,2,0,7,6,8,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106241⟩, step106242⟩, step106243⟩, step106244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24505 : Forces 13 101 9 [1,2,0,7,6,8,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54957
  decide +kernel

theorem step106245 : Forces 13 101 11 [1,2,0,7,6,0,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step106246 : Forces 13 101 11 [1,2,10,7,6,0,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step171629 : Forces 13 101 12 [1,2,0,7,6,10,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171630 : Forces 13 101 12 [1,2,11,7,6,10,8,0,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step259369 : Forces 13 101 13 [1,2,0,7,6,10,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259370 : Forces 13 101 13 [1,2,12,7,6,10,8,11,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step259371 : Forces 13 101 13 [1,2,0,7,6,10,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step405174 : Forces 13 101 15 [1,2,0,7,6,10,8,11,0,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405175 : Forces 13 101 15 [1,2,14,7,6,10,8,11,0,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step405176 : Forces 13 101 15 [1,2,0,7,6,10,8,11,14,12,5,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step351798 : Forces 13 101 14 [1,2,0,7,6,10,8,11,0,12,5,4] [] Required := by
  refine splitGap ?_ step405174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259372 : Forces 13 101 13 [1,2,0,7,6,10,8,11,0,12,5,4] [] Required := by
  refine advance 3 5 ?_ step351798
  decide +kernel

theorem step171631 : Forces 13 101 12 [1,2,0,7,6,10,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step259369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259371⟩, step259372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259373 : Forces 13 101 13 [1,2,0,7,6,10,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259374 : Forces 13 101 13 [1,2,12,7,6,10,8,0,11,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step259375 : Forces 13 101 13 [1,2,0,7,6,10,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step259376 : Forces 13 101 13 [1,2,0,7,6,10,8,0,11,12,5,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step171632 : Forces 13 101 12 [1,2,0,7,6,10,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259375⟩, True.intro⟩, step259376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171633 : Forces 13 101 12 [1,2,0,7,6,10,8,0,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106247 : Forces 13 101 11 [1,2,0,7,6,10,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171631⟩, step171632⟩, step171633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171634 : Forces 13 101 12 [1,2,0,7,6,0,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171635 : Forces 13 101 12 [1,2,11,7,6,0,8,10,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259377 : Forces 13 101 13 [1,2,0,7,6,11,8,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259378 : Forces 13 101 13 [1,2,12,7,6,11,8,10,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step405177 : Forces 13 101 15 [1,2,0,7,6,11,8,10,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405178 : Forces 13 101 15 [1,2,14,7,6,11,8,10,12,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step405179 : Forces 13 101 15 [1,2,0,7,6,11,8,10,12,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step351799 : Forces 13 101 14 [1,2,0,7,6,11,8,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step405177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259379 : Forces 13 101 13 [1,2,0,7,6,11,8,10,12,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351799
  decide +kernel

theorem step259380 : Forces 13 101 13 [1,2,0,7,6,11,8,10,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171636 : Forces 13 101 12 [1,2,0,7,6,11,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step259377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259379⟩, step259380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259381 : Forces 13 101 13 [1,2,0,7,6,0,8,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259382 : Forces 13 101 13 [1,2,12,7,6,0,8,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step259383 : Forces 13 101 13 [1,2,0,7,6,12,8,10,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259384 : Forces 13 101 13 [1,2,0,7,6,0,8,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171637 : Forces 13 101 12 [1,2,0,7,6,0,8,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step259381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259382⟩, True.intro⟩, True.intro⟩, step259383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259385 : Forces 13 101 13 [1,2,0,7,6,0,8,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259386 : Forces 13 101 13 [1,2,12,7,6,0,8,10,0,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step259387 : Forces 13 101 13 [1,2,0,7,6,12,8,10,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step405180 : Forces 13 101 15 [1,2,0,7,6,0,8,10,12,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405181 : Forces 13 101 15 [1,2,14,7,6,0,8,10,12,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405182 : Forces 13 101 15 [1,2,0,7,6,14,8,10,12,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351800 : Forces 13 101 14 [1,2,0,7,6,0,8,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step405180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405181⟩, True.intro⟩, True.intro⟩, step405182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259388 : Forces 13 101 13 [1,2,0,7,6,0,8,10,12,11,5,4] [] Required := by
  refine advance 3 5 ?_ step351800
  decide +kernel

theorem step171638 : Forces 13 101 12 [1,2,0,7,6,0,8,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step259385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259386⟩, True.intro⟩, True.intro⟩, step259387⟩, True.intro⟩, True.intro⟩, step259388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106248 : Forces 13 101 11 [1,2,0,7,6,0,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171635⟩, True.intro⟩, True.intro⟩, step171636⟩, True.intro⟩, True.intro⟩, step171637⟩, step171638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171639 : Forces 13 101 12 [1,2,0,7,6,0,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171640 : Forces 13 101 12 [1,2,11,7,6,0,8,0,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step259389 : Forces 13 101 13 [1,2,0,7,6,11,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259390 : Forces 13 101 13 [1,2,12,7,6,11,8,0,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step405183 : Forces 13 101 15 [1,2,0,7,6,11,8,12,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405184 : Forces 13 101 15 [1,2,14,7,6,11,8,12,10,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step405185 : Forces 13 101 15 [1,2,0,7,6,11,8,12,10,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step351801 : Forces 13 101 14 [1,2,0,7,6,11,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step405183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259391 : Forces 13 101 13 [1,2,0,7,6,11,8,12,10,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351801
  decide +kernel

theorem step259392 : Forces 13 101 13 [1,2,0,7,6,11,8,0,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171641 : Forces 13 101 12 [1,2,0,7,6,11,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259391⟩, True.intro⟩, step259392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259393 : Forces 13 101 13 [1,2,0,7,6,0,8,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259394 : Forces 13 101 13 [1,2,12,7,6,0,8,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step405186 : Forces 13 101 15 [1,2,0,7,6,12,8,11,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405187 : Forces 13 101 15 [1,2,14,7,6,12,8,11,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step405188 : Forces 13 101 15 [1,2,0,7,6,12,8,11,10,14,5,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step351802 : Forces 13 101 14 [1,2,0,7,6,12,8,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step405186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259395 : Forces 13 101 13 [1,2,0,7,6,12,8,11,10,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351802
  decide +kernel

theorem step259396 : Forces 13 101 13 [1,2,0,7,6,0,8,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171642 : Forces 13 101 12 [1,2,0,7,6,0,8,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step259393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259394⟩, True.intro⟩, True.intro⟩, step259395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259397 : Forces 13 101 13 [1,2,0,7,6,0,8,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259398 : Forces 13 101 13 [1,2,12,7,6,0,8,0,10,11,5,4] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step259399 : Forces 13 101 13 [1,2,0,7,6,12,8,0,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step259400 : Forces 13 101 13 [1,2,0,7,6,0,8,12,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step171643 : Forces 13 101 12 [1,2,0,7,6,0,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step259397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259398⟩, True.intro⟩, True.intro⟩, step259399⟩, True.intro⟩, step259400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106249 : Forces 13 101 11 [1,2,0,7,6,0,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171640⟩, True.intro⟩, True.intro⟩, step171641⟩, True.intro⟩, step171642⟩, True.intro⟩, step171643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171644 : Forces 13 101 12 [1,2,0,7,6,0,8,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171645 : Forces 13 101 12 [1,2,11,7,6,0,8,0,0,10,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step171646 : Forces 13 101 12 [1,2,0,7,6,11,8,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step171647 : Forces 13 101 12 [1,2,0,7,6,0,8,11,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step259401 : Forces 13 101 13 [1,2,0,7,6,0,8,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259402 : Forces 13 101 13 [1,2,12,7,6,0,8,0,11,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step259403 : Forces 13 101 13 [1,2,0,7,6,12,8,0,11,10,5,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step405189 : Forces 13 101 15 [1,2,0,7,6,0,8,12,11,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405190 : Forces 13 101 15 [1,2,14,7,6,0,8,12,11,10,5,4] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step405191 : Forces 13 101 15 [1,2,0,7,6,14,8,12,11,10,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step351803 : Forces 13 101 14 [1,2,0,7,6,0,8,12,11,10,5,4] [] Required := by
  refine splitGap ?_ step405189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405190⟩, True.intro⟩, True.intro⟩, step405191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259404 : Forces 13 101 13 [1,2,0,7,6,0,8,12,11,10,5,4] [] Required := by
  refine advance 3 5 ?_ step351803
  decide +kernel

theorem step171648 : Forces 13 101 12 [1,2,0,7,6,0,8,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step259401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259402⟩, True.intro⟩, True.intro⟩, step259403⟩, True.intro⟩, step259404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106250 : Forces 13 101 11 [1,2,0,7,6,0,8,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step171644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171645⟩, True.intro⟩, True.intro⟩, step171646⟩, True.intro⟩, step171647⟩, step171648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54958 : Forces 13 101 10 [1,2,0,7,6,0,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106246⟩, True.intro⟩, True.intro⟩, step106247⟩, True.intro⟩, step106248⟩, step106249⟩, step106250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24506 : Forces 13 101 9 [1,2,0,7,6,0,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54958
  decide +kernel

theorem step106251 : Forces 13 101 11 [1,2,0,7,6,0,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106252 : Forces 13 101 11 [1,2,10,7,6,0,0,8,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step171649 : Forces 13 101 12 [1,2,0,7,6,10,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171650 : Forces 13 101 12 [1,2,11,7,6,10,0,8,0,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step259405 : Forces 13 101 13 [1,2,0,7,6,10,11,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259406 : Forces 13 101 13 [1,2,12,7,6,10,11,8,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step259407 : Forces 13 101 13 [1,2,0,7,6,10,11,8,12,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step259408 : Forces 13 101 13 [1,2,0,7,6,10,11,8,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171651 : Forces 13 101 12 [1,2,0,7,6,10,11,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step259405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259407⟩, step259408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259409 : Forces 13 101 13 [1,2,0,7,6,10,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259410 : Forces 13 101 13 [1,2,12,7,6,10,0,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step259411 : Forces 13 101 13 [1,2,0,7,6,10,12,8,11,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step259412 : Forces 13 101 13 [1,2,0,7,6,10,0,8,11,12,5,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step171652 : Forces 13 101 12 [1,2,0,7,6,10,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259411⟩, True.intro⟩, True.intro⟩, step259412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171653 : Forces 13 101 12 [1,2,0,7,6,10,0,8,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106253 : Forces 13 101 11 [1,2,0,7,6,10,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171651⟩, True.intro⟩, step171652⟩, step171653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171654 : Forces 13 101 12 [1,2,0,7,6,0,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171655 : Forces 13 101 12 [1,2,11,7,6,0,10,8,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259413 : Forces 13 101 13 [1,2,0,7,6,11,10,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259414 : Forces 13 101 13 [1,2,12,7,6,11,10,8,0,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step405192 : Forces 13 101 15 [1,2,0,7,6,11,10,8,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405193 : Forces 13 101 15 [1,2,14,7,6,11,10,8,12,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step405194 : Forces 13 101 15 [1,2,0,7,6,11,10,8,12,14,5,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step351804 : Forces 13 101 14 [1,2,0,7,6,11,10,8,12,0,5,4] [] Required := by
  refine splitGap ?_ step405192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259415 : Forces 13 101 13 [1,2,0,7,6,11,10,8,12,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351804
  decide +kernel

theorem step259416 : Forces 13 101 13 [1,2,0,7,6,11,10,8,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171656 : Forces 13 101 12 [1,2,0,7,6,11,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step259413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259415⟩, step259416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259417 : Forces 13 101 13 [1,2,0,7,6,0,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259418 : Forces 13 101 13 [1,2,12,7,6,0,10,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step259419 : Forces 13 101 13 [1,2,0,7,6,12,10,8,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step405195 : Forces 13 101 15 [1,2,0,7,6,0,10,8,11,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405196 : Forces 13 101 15 [1,2,14,7,6,0,10,8,11,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step405197 : Forces 13 101 15 [1,2,0,7,6,14,10,8,11,12,5,4] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step351805 : Forces 13 101 14 [1,2,0,7,6,0,10,8,11,12,5,4] [] Required := by
  refine splitGap ?_ step405195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405196⟩, True.intro⟩, True.intro⟩, step405197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259420 : Forces 13 101 13 [1,2,0,7,6,0,10,8,11,12,5,4] [] Required := by
  refine advance 3 5 ?_ step351805
  decide +kernel

theorem step171657 : Forces 13 101 12 [1,2,0,7,6,0,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259418⟩, True.intro⟩, True.intro⟩, step259419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259421 : Forces 13 101 13 [1,2,0,7,6,0,10,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259422 : Forces 13 101 13 [1,2,12,7,6,0,10,8,0,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step259423 : Forces 13 101 13 [1,2,0,7,6,12,10,8,0,11,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259424 : Forces 13 101 13 [1,2,0,7,6,0,10,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171658 : Forces 13 101 12 [1,2,0,7,6,0,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step259421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259422⟩, True.intro⟩, True.intro⟩, step259423⟩, True.intro⟩, True.intro⟩, step259424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106254 : Forces 13 101 11 [1,2,0,7,6,0,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171655⟩, True.intro⟩, True.intro⟩, step171656⟩, True.intro⟩, True.intro⟩, step171657⟩, step171658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171659 : Forces 13 101 12 [1,2,0,7,6,0,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171660 : Forces 13 101 12 [1,2,11,7,6,0,0,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step259425 : Forces 13 101 13 [1,2,0,7,6,11,0,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259426 : Forces 13 101 13 [1,2,12,7,6,11,0,8,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step405198 : Forces 13 101 15 [1,2,0,7,6,11,12,8,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405199 : Forces 13 101 15 [1,2,14,7,6,11,12,8,10,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step405200 : Forces 13 101 15 [1,2,0,7,6,11,12,8,10,14,5,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step351806 : Forces 13 101 14 [1,2,0,7,6,11,12,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step405198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259427 : Forces 13 101 13 [1,2,0,7,6,11,12,8,10,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351806
  decide +kernel

theorem step259428 : Forces 13 101 13 [1,2,0,7,6,11,0,8,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171661 : Forces 13 101 12 [1,2,0,7,6,11,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step259425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259427⟩, True.intro⟩, True.intro⟩, step259428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259429 : Forces 13 101 13 [1,2,0,7,6,0,11,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259430 : Forces 13 101 13 [1,2,12,7,6,0,11,8,10,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step259431 : Forces 13 101 13 [1,2,0,7,6,12,11,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259432 : Forces 13 101 13 [1,2,0,7,6,0,11,8,10,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step171662 : Forces 13 101 12 [1,2,0,7,6,0,11,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step259429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259430⟩, True.intro⟩, True.intro⟩, step259431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171663 : Forces 13 101 12 [1,2,0,7,6,0,0,8,10,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step106255 : Forces 13 101 11 [1,2,0,7,6,0,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step171659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171660⟩, True.intro⟩, True.intro⟩, step171661⟩, step171662⟩, True.intro⟩, True.intro⟩, step171663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171664 : Forces 13 101 12 [1,2,0,7,6,0,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step171665 : Forces 13 101 12 [1,2,11,7,6,0,0,8,0,10,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step259433 : Forces 13 101 13 [1,2,0,7,6,11,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259434 : Forces 13 101 13 [1,2,12,7,6,11,0,8,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step405201 : Forces 13 101 15 [1,2,0,7,6,11,12,8,0,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405202 : Forces 13 101 15 [1,2,14,7,6,11,12,8,0,10,5,4] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step405203 : Forces 13 101 15 [1,2,0,7,6,11,12,8,14,10,5,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step351807 : Forces 13 101 14 [1,2,0,7,6,11,12,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step405201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259435 : Forces 13 101 13 [1,2,0,7,6,11,12,8,0,10,5,4] [] Required := by
  refine advance 3 5 ?_ step351807
  decide +kernel

theorem step405204 : Forces 13 101 15 [1,2,0,7,6,11,0,8,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405205 : Forces 13 101 15 [1,2,14,7,6,11,0,8,12,10,5,4] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step405206 : Forces 13 101 15 [1,2,0,7,6,11,14,8,12,10,5,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step351808 : Forces 13 101 14 [1,2,0,7,6,11,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step405204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259436 : Forces 13 101 13 [1,2,0,7,6,11,0,8,12,10,5,4] [] Required := by
  refine advance 3 5 ?_ step351808
  decide +kernel

theorem step171666 : Forces 13 101 12 [1,2,0,7,6,11,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step259433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259435⟩, True.intro⟩, step259436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171667 : Forces 13 101 12 [1,2,0,7,6,0,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171668 : Forces 13 101 12 [1,2,0,7,6,0,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106256 : Forces 13 101 11 [1,2,0,7,6,0,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step171664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171665⟩, True.intro⟩, True.intro⟩, step171666⟩, step171667⟩, True.intro⟩, step171668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54959 : Forces 13 101 10 [1,2,0,7,6,0,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106252⟩, True.intro⟩, True.intro⟩, step106253⟩, step106254⟩, True.intro⟩, step106255⟩, step106256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24507 : Forces 13 101 9 [1,2,0,7,6,0,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54959
  decide +kernel

theorem step106257 : Forces 13 101 11 [1,2,0,7,6,0,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step106258 : Forces 13 101 11 [1,2,10,7,6,0,0,0,8,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step171669 : Forces 13 101 12 [1,2,0,7,6,10,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171670 : Forces 13 101 12 [1,2,11,7,6,10,0,0,8,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step259437 : Forces 13 101 13 [1,2,0,7,6,10,11,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259438 : Forces 13 101 13 [1,2,12,7,6,10,11,0,8,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step259439 : Forces 13 101 13 [1,2,0,7,6,10,11,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step259440 : Forces 13 101 13 [1,2,0,7,6,10,11,0,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171671 : Forces 13 101 12 [1,2,0,7,6,10,11,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259439⟩, True.intro⟩, step259440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259441 : Forces 13 101 13 [1,2,0,7,6,10,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259442 : Forces 13 101 13 [1,2,12,7,6,10,0,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step259443 : Forces 13 101 13 [1,2,0,7,6,10,12,11,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step405207 : Forces 13 101 15 [1,2,0,7,6,10,0,11,8,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405208 : Forces 13 101 15 [1,2,14,7,6,10,0,11,8,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step405209 : Forces 13 101 15 [1,2,0,7,6,10,14,11,8,12,5,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step351809 : Forces 13 101 14 [1,2,0,7,6,10,0,11,8,12,5,4] [] Required := by
  refine splitGap ?_ step405207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259444 : Forces 13 101 13 [1,2,0,7,6,10,0,11,8,12,5,4] [] Required := by
  refine advance 3 5 ?_ step351809
  decide +kernel

theorem step171672 : Forces 13 101 12 [1,2,0,7,6,10,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259443⟩, True.intro⟩, True.intro⟩, step259444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171673 : Forces 13 101 12 [1,2,0,7,6,10,0,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106259 : Forces 13 101 11 [1,2,0,7,6,10,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171671⟩, step171672⟩, True.intro⟩, step171673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171674 : Forces 13 101 12 [1,2,0,7,6,0,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171675 : Forces 13 101 12 [1,2,11,7,6,0,10,0,8,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step259445 : Forces 13 101 13 [1,2,0,7,6,11,10,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259446 : Forces 13 101 13 [1,2,12,7,6,11,10,0,8,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step405210 : Forces 13 101 15 [1,2,0,7,6,11,10,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405211 : Forces 13 101 15 [1,2,14,7,6,11,10,12,8,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step405212 : Forces 13 101 15 [1,2,0,7,6,11,10,12,8,14,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step351810 : Forces 13 101 14 [1,2,0,7,6,11,10,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step405210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259447 : Forces 13 101 13 [1,2,0,7,6,11,10,12,8,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351810
  decide +kernel

theorem step259448 : Forces 13 101 13 [1,2,0,7,6,11,10,0,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171676 : Forces 13 101 12 [1,2,0,7,6,11,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259447⟩, True.intro⟩, step259448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259449 : Forces 13 101 13 [1,2,0,7,6,0,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259450 : Forces 13 101 13 [1,2,12,7,6,0,10,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step405213 : Forces 13 101 15 [1,2,0,7,6,12,10,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405214 : Forces 13 101 15 [1,2,14,7,6,12,10,11,8,0,5,4] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step405215 : Forces 13 101 15 [1,2,0,7,6,12,10,11,8,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step351811 : Forces 13 101 14 [1,2,0,7,6,12,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step405213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259451 : Forces 13 101 13 [1,2,0,7,6,12,10,11,8,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351811
  decide +kernel

theorem step259452 : Forces 13 101 13 [1,2,0,7,6,0,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171677 : Forces 13 101 12 [1,2,0,7,6,0,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259450⟩, True.intro⟩, True.intro⟩, step259451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259453 : Forces 13 101 13 [1,2,0,7,6,0,10,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259454 : Forces 13 101 13 [1,2,12,7,6,0,10,0,8,11,5,4] [] Required := by
  refine collision 0 5 8 12 28 ?_
  decide +kernel

theorem step259455 : Forces 13 101 13 [1,2,0,7,6,12,10,0,8,11,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step259456 : Forces 13 101 13 [1,2,0,7,6,0,10,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171678 : Forces 13 101 12 [1,2,0,7,6,0,10,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step259453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259454⟩, True.intro⟩, True.intro⟩, step259455⟩, True.intro⟩, step259456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106260 : Forces 13 101 11 [1,2,0,7,6,0,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171675⟩, True.intro⟩, True.intro⟩, step171676⟩, True.intro⟩, step171677⟩, True.intro⟩, step171678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171679 : Forces 13 101 12 [1,2,0,7,6,0,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171680 : Forces 13 101 12 [1,2,11,7,6,0,0,10,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step259457 : Forces 13 101 13 [1,2,0,7,6,11,0,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259458 : Forces 13 101 13 [1,2,12,7,6,11,0,10,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step405216 : Forces 13 101 15 [1,2,0,7,6,11,12,10,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405217 : Forces 13 101 15 [1,2,14,7,6,11,12,10,8,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step405218 : Forces 13 101 15 [1,2,0,7,6,11,12,10,8,14,5,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step351812 : Forces 13 101 14 [1,2,0,7,6,11,12,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step405216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259459 : Forces 13 101 13 [1,2,0,7,6,11,12,10,8,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351812
  decide +kernel

theorem step259460 : Forces 13 101 13 [1,2,0,7,6,11,0,10,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171681 : Forces 13 101 12 [1,2,0,7,6,11,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step259457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259459⟩, True.intro⟩, True.intro⟩, step259460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259461 : Forces 13 101 13 [1,2,0,7,6,0,11,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259462 : Forces 13 101 13 [1,2,12,7,6,0,11,10,8,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step259463 : Forces 13 101 13 [1,2,0,7,6,12,11,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259464 : Forces 13 101 13 [1,2,0,7,6,0,11,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171682 : Forces 13 101 12 [1,2,0,7,6,0,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step259461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259462⟩, True.intro⟩, True.intro⟩, step259463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171683 : Forces 13 101 12 [1,2,0,7,6,0,0,10,8,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step106261 : Forces 13 101 11 [1,2,0,7,6,0,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step171679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171680⟩, True.intro⟩, True.intro⟩, step171681⟩, step171682⟩, True.intro⟩, True.intro⟩, step171683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106262 : Forces 13 101 11 [1,2,0,7,6,0,0,0,8,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step54960 : Forces 13 101 10 [1,2,0,7,6,0,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106258⟩, True.intro⟩, True.intro⟩, step106259⟩, step106260⟩, step106261⟩, True.intro⟩, step106262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24508 : Forces 13 101 9 [1,2,0,7,6,0,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54960
  decide +kernel

theorem step24509 : Forces 13 101 9 [1,2,0,7,6,0,0,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step11047 : Forces 13 101 8 [1,2,0,7,6,0,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24504⟩, True.intro⟩, True.intro⟩, step24505⟩, step24506⟩, step24507⟩, step24508⟩, step24509⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
