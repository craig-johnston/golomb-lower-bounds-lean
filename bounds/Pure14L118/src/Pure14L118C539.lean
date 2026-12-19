import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33198 : Forces 14 118 11 [1,3,0,0,0,0,8,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step63516 : Forces 14 118 12 [1,3,10,0,0,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step63517 : Forces 14 118 12 [1,3,10,11,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(833,p 0x366ad45ca4a0524e44f18a40a51852882942),(417,p 0x6cd5a8a94940949c89e3148),(417,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step110415 : Forces 14 118 13 [1,3,10,0,11,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110416 : Forces 14 118 13 [1,3,10,12,11,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step177327 : Forces 14 118 16 [1,3,10,0,11,12,8,9,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177328 : Forces 14 118 16 [1,3,10,15,11,12,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step183066 : Forces 14 118 17 [1,3,10,0,11,12,8,9,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183067 : Forces 14 118 17 [1,3,10,16,11,12,8,9,15,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183068 : Forces 14 118 17 [1,3,10,0,11,12,8,9,15,6,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step177329 : Forces 14 118 16 [1,3,10,0,11,12,8,9,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step183066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177330 : Forces 14 118 16 [1,3,10,0,11,12,8,9,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167541 : Forces 14 118 15 [1,3,10,0,11,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177329⟩, True.intro⟩, step177330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149191 : Forces 14 118 14 [1,3,10,0,11,12,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167541
  decide +kernel

theorem step110417 : Forces 14 118 13 [1,3,10,0,11,12,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149191
  decide +kernel

theorem step110418 : Forces 14 118 13 [1,3,10,0,11,0,8,9,12,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x6cd5a85ad244731458a41842082102),(1428,p 0x63182108),(1429,p 0x318c)] ?_
  decide +kernel

theorem step110419 : Forces 14 118 13 [1,3,10,0,11,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63518 : Forces 14 118 12 [1,3,10,0,11,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110416⟩, True.intro⟩, step110417⟩, True.intro⟩, True.intro⟩, step110418⟩, True.intro⟩, step110419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110420 : Forces 14 118 13 [1,3,10,0,0,11,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110421 : Forces 14 118 13 [1,3,10,12,0,11,8,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step177331 : Forces 14 118 16 [1,3,10,0,12,11,8,9,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177332 : Forces 14 118 16 [1,3,10,15,12,11,8,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step183069 : Forces 14 118 17 [1,3,10,0,12,11,8,9,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183070 : Forces 14 118 17 [1,3,10,16,12,11,8,9,15,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183071 : Forces 14 118 17 [1,3,10,0,12,11,8,9,15,6,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step177333 : Forces 14 118 16 [1,3,10,0,12,11,8,9,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step183069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177334 : Forces 14 118 16 [1,3,10,0,12,11,8,9,0,6,15,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step167542 : Forces 14 118 15 [1,3,10,0,12,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177333⟩, True.intro⟩, step177334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149192 : Forces 14 118 14 [1,3,10,0,12,11,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167542
  decide +kernel

theorem step110422 : Forces 14 118 13 [1,3,10,0,12,11,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149192
  decide +kernel

theorem step110423 : Forces 14 118 13 [1,3,10,0,0,11,8,9,12,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step110424 : Forces 14 118 13 [1,3,10,0,0,11,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63519 : Forces 14 118 12 [1,3,10,0,0,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110421⟩, step110422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110423⟩, True.intro⟩, step110424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63520 : Forces 14 118 12 [1,3,10,0,0,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63521 : Forces 14 118 12 [1,3,10,0,0,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step33199 : Forces 14 118 11 [1,3,10,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63517⟩, step63518⟩, step63519⟩, True.intro⟩, True.intro⟩, step63520⟩, True.intro⟩, step63521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63522 : Forces 14 118 12 [1,3,0,10,0,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63523 : Forces 14 118 12 [1,3,11,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1053,p 0x366ad45ca4a0524e44f18a40a51852882942),(526,p 0x6cc5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step110425 : Forces 14 118 13 [1,3,0,10,11,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110426 : Forces 14 118 13 [1,3,12,10,11,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149193 : Forces 14 118 14 [1,3,0,10,11,12,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149194 : Forces 14 118 14 [1,3,13,10,11,12,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step167543 : Forces 14 118 15 [1,3,0,10,11,12,8,9,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167544 : Forces 14 118 15 [1,3,14,10,11,12,8,9,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step167545 : Forces 14 118 15 [1,3,0,10,11,12,8,9,13,6,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step149195 : Forces 14 118 14 [1,3,0,10,11,12,8,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149196 : Forces 14 118 14 [1,3,0,10,11,12,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110427 : Forces 14 118 13 [1,3,0,10,11,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149195⟩, True.intro⟩, step149196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110428 : Forces 14 118 13 [1,3,0,10,11,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step110429 : Forces 14 118 13 [1,3,0,10,11,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63524 : Forces 14 118 12 [1,3,0,10,11,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110426⟩, True.intro⟩, True.intro⟩, step110427⟩, True.intro⟩, True.intro⟩, step110428⟩, True.intro⟩, step110429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110430 : Forces 14 118 13 [1,3,0,10,0,11,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step149197 : Forces 14 118 14 [1,3,12,10,0,11,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step149198 : Forces 14 118 14 [1,3,12,10,13,11,8,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149199 : Forces 14 118 14 [1,3,12,10,0,11,8,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149200 : Forces 14 118 14 [1,3,12,10,0,11,8,9,0,6,13,5,2] [] Required := by
  refine collision 0 4 9 13 26 ?_
  decide +kernel

theorem step110431 : Forces 14 118 13 [1,3,12,10,0,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149199⟩, True.intro⟩, step149200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149201 : Forces 14 118 14 [1,3,0,10,12,11,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149202 : Forces 14 118 14 [1,3,13,10,12,11,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149203 : Forces 14 118 14 [1,3,0,10,12,11,8,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149204 : Forces 14 118 14 [1,3,0,10,12,11,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110432 : Forces 14 118 13 [1,3,0,10,12,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149203⟩, True.intro⟩, step149204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149205 : Forces 14 118 14 [1,3,0,10,0,11,8,9,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149206 : Forces 14 118 14 [1,3,13,10,0,11,8,9,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step167546 : Forces 14 118 15 [1,3,0,10,13,11,8,9,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167547 : Forces 14 118 15 [1,3,14,10,13,11,8,9,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167548 : Forces 14 118 15 [1,3,0,10,13,11,8,9,12,6,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step149207 : Forces 14 118 14 [1,3,0,10,13,11,8,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149208 : Forces 14 118 14 [1,3,0,10,0,11,8,9,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110433 : Forces 14 118 13 [1,3,0,10,0,11,8,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149206⟩, True.intro⟩, step149207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110434 : Forces 14 118 13 [1,3,0,10,0,11,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63525 : Forces 14 118 12 [1,3,0,10,0,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110431⟩, True.intro⟩, step110432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110433⟩, True.intro⟩, step110434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63526 : Forces 14 118 12 [1,3,0,10,0,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63527 : Forces 14 118 12 [1,3,0,10,0,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step33200 : Forces 14 118 11 [1,3,0,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63523⟩, True.intro⟩, step63524⟩, step63525⟩, True.intro⟩, True.intro⟩, step63526⟩, True.intro⟩, step63527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63528 : Forces 14 118 12 [1,3,0,0,10,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step110435 : Forces 14 118 13 [1,3,11,0,10,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110436 : Forces 14 118 13 [1,3,11,12,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149209 : Forces 14 118 14 [1,3,11,0,10,12,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149210 : Forces 14 118 14 [1,3,11,13,10,12,8,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149211 : Forces 14 118 14 [1,3,11,0,10,12,8,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step149212 : Forces 14 118 14 [1,3,11,0,10,12,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110437 : Forces 14 118 13 [1,3,11,0,10,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149211⟩, True.intro⟩, step149212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149213 : Forces 14 118 14 [1,3,11,0,10,0,8,9,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149214 : Forces 14 118 14 [1,3,11,13,10,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step149215 : Forces 14 118 14 [1,3,11,0,10,13,8,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step149216 : Forces 14 118 14 [1,3,11,0,10,0,8,9,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110438 : Forces 14 118 13 [1,3,11,0,10,0,8,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149214⟩, True.intro⟩, step149215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110439 : Forces 14 118 13 [1,3,11,0,10,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63529 : Forces 14 118 12 [1,3,11,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110436⟩, True.intro⟩, step110437⟩, True.intro⟩, True.intro⟩, step110438⟩, True.intro⟩, step110439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110440 : Forces 14 118 13 [1,3,0,11,10,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110441 : Forces 14 118 13 [1,3,12,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149217 : Forces 14 118 14 [1,3,0,11,10,12,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149218 : Forces 14 118 14 [1,3,13,11,10,12,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149219 : Forces 14 118 14 [1,3,0,11,10,12,8,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step149220 : Forces 14 118 14 [1,3,0,11,10,12,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110442 : Forces 14 118 13 [1,3,0,11,10,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149219⟩, True.intro⟩, step149220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110443 : Forces 14 118 13 [1,3,0,11,10,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step110444 : Forces 14 118 13 [1,3,0,11,10,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63530 : Forces 14 118 12 [1,3,0,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110441⟩, True.intro⟩, True.intro⟩, step110442⟩, True.intro⟩, True.intro⟩, step110443⟩, True.intro⟩, step110444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110445 : Forces 14 118 13 [1,3,0,0,10,11,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149221 : Forces 14 118 14 [1,3,12,0,10,11,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149222 : Forces 14 118 14 [1,3,12,13,10,11,8,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step149223 : Forces 14 118 14 [1,3,12,0,10,11,8,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149224 : Forces 14 118 14 [1,3,12,0,10,11,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110446 : Forces 14 118 13 [1,3,12,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149223⟩, True.intro⟩, step149224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149225 : Forces 14 118 14 [1,3,0,12,10,11,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149226 : Forces 14 118 14 [1,3,13,12,10,11,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149227 : Forces 14 118 14 [1,3,0,12,10,11,8,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149228 : Forces 14 118 14 [1,3,0,12,10,11,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110447 : Forces 14 118 13 [1,3,0,12,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149227⟩, True.intro⟩, step149228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110448 : Forces 14 118 13 [1,3,0,0,10,11,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step110449 : Forces 14 118 13 [1,3,0,0,10,11,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63531 : Forces 14 118 12 [1,3,0,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110446⟩, step110447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110448⟩, True.intro⟩, step110449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63532 : Forces 14 118 12 [1,3,0,0,10,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63533 : Forces 14 118 12 [1,3,0,0,10,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step33201 : Forces 14 118 11 [1,3,0,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63529⟩, step63530⟩, True.intro⟩, step63531⟩, True.intro⟩, True.intro⟩, step63532⟩, True.intro⟩, step63533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63534 : Forces 14 118 12 [1,3,0,0,0,10,8,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step110450 : Forces 14 118 13 [1,3,11,0,0,10,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110451 : Forces 14 118 13 [1,3,11,12,0,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149229 : Forces 14 118 14 [1,3,11,0,12,10,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149230 : Forces 14 118 14 [1,3,11,13,12,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step149231 : Forces 14 118 14 [1,3,11,0,12,10,8,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step149232 : Forces 14 118 14 [1,3,11,0,12,10,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110452 : Forces 14 118 13 [1,3,11,0,12,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149231⟩, True.intro⟩, step149232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110453 : Forces 14 118 13 [1,3,11,0,0,10,8,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110454 : Forces 14 118 13 [1,3,11,0,0,10,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63535 : Forces 14 118 12 [1,3,11,0,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110451⟩, step110452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110453⟩, True.intro⟩, step110454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110455 : Forces 14 118 13 [1,3,0,11,0,10,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110456 : Forces 14 118 13 [1,3,12,11,0,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149233 : Forces 14 118 14 [1,3,0,11,12,10,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149234 : Forces 14 118 14 [1,3,13,11,12,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149235 : Forces 14 118 14 [1,3,0,11,12,10,8,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step149236 : Forces 14 118 14 [1,3,0,11,12,10,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110457 : Forces 14 118 13 [1,3,0,11,12,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149235⟩, True.intro⟩, step149236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110458 : Forces 14 118 13 [1,3,0,11,0,10,8,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110459 : Forces 14 118 13 [1,3,0,11,0,10,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63536 : Forces 14 118 12 [1,3,0,11,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110456⟩, True.intro⟩, step110457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110458⟩, True.intro⟩, step110459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110460 : Forces 14 118 13 [1,3,0,0,11,10,8,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149237 : Forces 14 118 14 [1,3,12,0,11,10,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149238 : Forces 14 118 14 [1,3,12,13,11,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step167549 : Forces 14 118 15 [1,3,12,0,11,10,8,9,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167550 : Forces 14 118 15 [1,3,12,14,11,10,8,9,13,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step167551 : Forces 14 118 15 [1,3,12,0,11,10,8,9,13,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149239 : Forces 14 118 14 [1,3,12,0,11,10,8,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149240 : Forces 14 118 14 [1,3,12,0,11,10,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110461 : Forces 14 118 13 [1,3,12,0,11,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149239⟩, True.intro⟩, step149240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149241 : Forces 14 118 14 [1,3,0,12,11,10,8,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149242 : Forces 14 118 14 [1,3,13,12,11,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step167552 : Forces 14 118 15 [1,3,0,12,11,10,8,9,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167553 : Forces 14 118 15 [1,3,14,12,11,10,8,9,13,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step167554 : Forces 14 118 15 [1,3,0,12,11,10,8,9,13,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149243 : Forces 14 118 14 [1,3,0,12,11,10,8,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149244 : Forces 14 118 14 [1,3,0,12,11,10,8,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110462 : Forces 14 118 13 [1,3,0,12,11,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149243⟩, True.intro⟩, step149244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110463 : Forces 14 118 13 [1,3,0,0,11,10,8,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110464 : Forces 14 118 13 [1,3,0,0,11,10,8,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63537 : Forces 14 118 12 [1,3,0,0,11,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110461⟩, step110462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110463⟩, True.intro⟩, step110464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63538 : Forces 14 118 12 [1,3,0,0,0,10,8,9,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63539 : Forces 14 118 12 [1,3,0,0,0,10,8,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33202 : Forces 14 118 11 [1,3,0,0,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63535⟩, step63536⟩, step63537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63538⟩, True.intro⟩, step63539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63540 : Forces 14 118 12 [1,3,0,0,0,0,8,9,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step63541 : Forces 14 118 12 [1,3,11,0,0,0,8,9,10,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xd9ab50b5a489e58841842082102),(2857,p 0x6962108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step63542 : Forces 14 118 12 [1,3,0,11,0,0,8,9,10,6,0,5,2] [] Required := by
  refine priced 10002 [(877,p 0x1b356a1ab48b5a0aa239482c518828c2),(88,p 0xd9ab50c5a499e31482c518828c2),(88,p 0x6cd5a889a294824418820c2),(263,p 0x1a294a1c318818c2)] ?_
  decide +kernel

theorem step110465 : Forces 14 118 13 [1,3,0,0,11,0,8,9,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step110466 : Forces 14 118 13 [1,3,12,0,11,0,8,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110467 : Forces 14 118 13 [1,3,0,12,11,0,8,9,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step110468 : Forces 14 118 13 [1,3,0,0,11,12,8,9,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step110469 : Forces 14 118 13 [1,3,0,0,11,0,8,9,10,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63543 : Forces 14 118 12 [1,3,0,0,11,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110466⟩, step110467⟩, True.intro⟩, step110468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63544 : Forces 14 118 12 [1,3,0,0,0,11,8,9,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step63545 : Forces 14 118 12 [1,3,0,0,0,0,8,9,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33203 : Forces 14 118 11 [1,3,0,0,0,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63541⟩, step63542⟩, step63543⟩, step63544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33204 : Forces 14 118 11 [1,3,0,0,0,0,8,9,0,6,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17621 : Forces 14 118 10 [1,3,0,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33199⟩, step33200⟩, step33201⟩, step33202⟩, True.intro⟩, True.intro⟩, step33203⟩, True.intro⟩, step33204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33205 : Forces 14 118 11 [1,3,0,0,0,0,8,0,9,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step33206 : Forces 14 118 11 [1,3,10,0,0,0,8,0,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884206962108)] ?_
  decide +kernel

theorem step63546 : Forces 14 118 12 [1,3,0,10,0,0,8,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step63547 : Forces 14 118 12 [1,3,11,10,0,0,8,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63548 : Forces 14 118 12 [1,3,0,10,11,0,8,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step110470 : Forces 14 118 13 [1,3,0,10,0,11,8,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110471 : Forces 14 118 13 [1,3,12,10,0,11,8,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110472 : Forces 14 118 13 [1,3,0,10,12,11,8,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step149245 : Forces 14 118 14 [1,3,0,10,0,11,8,12,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149246 : Forces 14 118 14 [1,3,13,10,0,11,8,12,9,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step149247 : Forces 14 118 14 [1,3,0,10,13,11,8,12,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149248 : Forces 14 118 14 [1,3,0,10,0,11,8,12,9,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110473 : Forces 14 118 13 [1,3,0,10,0,11,8,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149246⟩, True.intro⟩, step149247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110474 : Forces 14 118 13 [1,3,0,10,0,11,8,0,9,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63549 : Forces 14 118 12 [1,3,0,10,0,11,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110471⟩, True.intro⟩, step110472⟩, True.intro⟩, True.intro⟩, step110473⟩, True.intro⟩, True.intro⟩, step110474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63550 : Forces 14 118 12 [1,3,0,10,0,0,8,11,9,6,0,5,2] [] Required := by
  refine priced 10002 [(877,p 0x1b356a1ab48b5a0aa239482c518828c2),(88,p 0xd9ab50c5a499e31482c518828c2),(88,p 0x6cd5a889a294824418820c2),(263,p 0x1a294a1c318818c2)] ?_
  decide +kernel

theorem step63551 : Forces 14 118 12 [1,3,0,10,0,0,8,0,9,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33207 : Forces 14 118 11 [1,3,0,10,0,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63547⟩, True.intro⟩, step63548⟩, step63549⟩, True.intro⟩, step63550⟩, True.intro⟩, True.intro⟩, step63551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63552 : Forces 14 118 12 [1,3,0,0,10,0,8,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63553 : Forces 14 118 12 [1,3,11,0,10,0,8,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63554 : Forces 14 118 12 [1,3,0,11,10,0,8,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step110475 : Forces 14 118 13 [1,3,0,0,10,11,8,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110476 : Forces 14 118 13 [1,3,12,0,10,11,8,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110477 : Forces 14 118 13 [1,3,0,12,10,11,8,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110478 : Forces 14 118 13 [1,3,0,0,10,11,8,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step110479 : Forces 14 118 13 [1,3,0,0,10,11,8,0,9,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63555 : Forces 14 118 12 [1,3,0,0,10,11,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110476⟩, step110477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110478⟩, True.intro⟩, True.intro⟩, step110479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110480 : Forces 14 118 13 [1,3,0,0,10,0,8,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step110481 : Forces 14 118 13 [1,3,12,0,10,0,8,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110482 : Forces 14 118 13 [1,3,0,12,10,0,8,11,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step110483 : Forces 14 118 13 [1,3,0,0,10,12,8,11,9,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110484 : Forces 14 118 13 [1,3,0,0,10,0,8,11,9,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63556 : Forces 14 118 12 [1,3,0,0,10,0,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110481⟩, step110482⟩, True.intro⟩, step110483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63557 : Forces 14 118 12 [1,3,0,0,10,0,8,0,9,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33208 : Forces 14 118 11 [1,3,0,0,10,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63553⟩, step63554⟩, True.intro⟩, step63555⟩, True.intro⟩, step63556⟩, True.intro⟩, True.intro⟩, step63557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63558 : Forces 14 118 12 [1,3,0,0,0,10,8,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step63559 : Forces 14 118 12 [1,3,11,0,0,10,8,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step110485 : Forces 14 118 13 [1,3,0,11,0,10,8,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110486 : Forces 14 118 13 [1,3,12,11,0,10,8,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110487 : Forces 14 118 13 [1,3,0,11,12,10,8,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step149249 : Forces 14 118 14 [1,3,0,11,0,10,8,12,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149250 : Forces 14 118 14 [1,3,13,11,0,10,8,12,9,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step149251 : Forces 14 118 14 [1,3,0,11,13,10,8,12,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149252 : Forces 14 118 14 [1,3,0,11,0,10,8,12,9,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110488 : Forces 14 118 13 [1,3,0,11,0,10,8,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149250⟩, True.intro⟩, step149251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110489 : Forces 14 118 13 [1,3,0,11,0,10,8,0,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step63560 : Forces 14 118 12 [1,3,0,11,0,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110486⟩, True.intro⟩, step110487⟩, True.intro⟩, True.intro⟩, step110488⟩, True.intro⟩, True.intro⟩, step110489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110490 : Forces 14 118 13 [1,3,0,0,11,10,8,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110491 : Forces 14 118 13 [1,3,12,0,11,10,8,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110492 : Forces 14 118 13 [1,3,0,12,11,10,8,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110493 : Forces 14 118 13 [1,3,0,0,11,10,8,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step110494 : Forces 14 118 13 [1,3,0,0,11,10,8,0,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step63561 : Forces 14 118 12 [1,3,0,0,11,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110491⟩, step110492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110493⟩, True.intro⟩, True.intro⟩, step110494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110495 : Forces 14 118 13 [1,3,0,0,0,10,8,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step110496 : Forces 14 118 13 [1,3,12,0,0,10,8,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110497 : Forces 14 118 13 [1,3,0,12,0,10,8,11,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad22d682239482c518828c2)] ?_
  decide +kernel

theorem step110498 : Forces 14 118 13 [1,3,0,0,12,10,8,11,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step110499 : Forces 14 118 13 [1,3,0,0,0,10,8,11,9,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63562 : Forces 14 118 12 [1,3,0,0,0,10,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110496⟩, step110497⟩, step110498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63563 : Forces 14 118 12 [1,3,0,0,0,10,8,0,9,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33209 : Forces 14 118 11 [1,3,0,0,0,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63559⟩, step63560⟩, step63561⟩, True.intro⟩, True.intro⟩, step63562⟩, True.intro⟩, True.intro⟩, step63563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33210 : Forces 14 118 11 [1,3,0,0,0,0,8,10,9,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step33211 : Forces 14 118 11 [1,3,0,0,0,0,8,0,9,6,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17622 : Forces 14 118 10 [1,3,0,0,0,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step33205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33206⟩, step33207⟩, step33208⟩, step33209⟩, True.intro⟩, step33210⟩, True.intro⟩, True.intro⟩, step33211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17623 : Forces 14 118 10 [1,3,0,0,0,0,8,0,0,6,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step17624 : Forces 14 118 10 [1,3,0,0,0,0,0,8,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
