import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34905 : Forces 13 101 9 [1,5,0,3,0,4,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34906 : Forces 13 101 9 [1,5,8,3,0,4,0,0,0,7,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step34907 : Forces 13 101 9 [1,5,0,3,8,4,0,0,0,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step74530 : Forces 13 101 10 [1,5,0,3,0,4,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74531 : Forces 13 101 10 [1,5,9,3,0,4,8,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74532 : Forces 13 101 10 [1,5,0,3,9,4,8,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step134392 : Forces 13 101 11 [1,5,0,3,0,4,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134393 : Forces 13 101 11 [1,5,10,3,0,4,8,9,0,7,0,2] [] Required := by
  refine priced 10003 [(132,p 0x19316a326250292714931120a40e51862883142),(1315,p 0x19316a2a525025271a3148),(921,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step134394 : Forces 13 101 11 [1,5,0,3,10,4,8,9,0,7,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step134395 : Forces 13 101 11 [1,5,0,3,0,4,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step134396 : Forces 13 101 11 [1,5,0,3,0,4,8,9,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step74533 : Forces 13 101 10 [1,5,0,3,0,4,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step134392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134393⟩, True.intro⟩, step134394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134395⟩, True.intro⟩, step134396⟩, True.intro⟩
  decide +kernel

theorem step74534 : Forces 13 101 10 [1,5,0,3,0,4,8,0,9,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134397 : Forces 13 101 11 [1,5,0,3,0,4,8,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134398 : Forces 13 101 11 [1,5,10,3,0,4,8,0,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step134399 : Forces 13 101 11 [1,5,0,3,10,4,8,0,0,7,9,2] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e24418820c2),(1666,p 0x264210),(3334,p 0x4210)] ?_
  decide +kernel

theorem step134400 : Forces 13 101 11 [1,5,0,3,0,4,8,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step134401 : Forces 13 101 11 [1,5,0,3,0,4,8,0,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74535 : Forces 13 101 10 [1,5,0,3,0,4,8,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step134397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134398⟩, True.intro⟩, step134399⟩, True.intro⟩, True.intro⟩, step134400⟩, step134401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34908 : Forces 13 101 9 [1,5,0,3,0,4,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step74530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74531⟩, True.intro⟩, step74532⟩, True.intro⟩, True.intro⟩, step74533⟩, step74534⟩, True.intro⟩, step74535⟩, True.intro⟩
  decide +kernel

theorem step74536 : Forces 13 101 10 [1,5,0,3,0,4,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74537 : Forces 13 101 10 [1,5,9,3,0,4,0,8,0,7,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74538 : Forces 13 101 10 [1,5,0,3,9,4,0,8,0,7,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134402 : Forces 13 101 11 [1,5,0,3,0,4,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134403 : Forces 13 101 11 [1,5,10,3,0,4,9,8,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step134404 : Forces 13 101 11 [1,5,0,3,10,4,9,8,0,7,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step134405 : Forces 13 101 11 [1,5,0,3,0,4,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step134406 : Forces 13 101 11 [1,5,0,3,0,4,9,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step74539 : Forces 13 101 10 [1,5,0,3,0,4,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step134402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134403⟩, True.intro⟩, step134404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134405⟩, True.intro⟩, step134406⟩, True.intro⟩
  decide +kernel

theorem step74540 : Forces 13 101 10 [1,5,0,3,0,4,0,8,9,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134407 : Forces 13 101 11 [1,5,0,3,0,4,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134408 : Forces 13 101 11 [1,5,10,3,0,4,0,8,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step134409 : Forces 13 101 11 [1,5,0,3,10,4,0,8,0,7,9,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step134410 : Forces 13 101 11 [1,5,0,3,0,4,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step134411 : Forces 13 101 11 [1,5,0,3,0,4,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step74541 : Forces 13 101 10 [1,5,0,3,0,4,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step134407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134408⟩, True.intro⟩, step134409⟩, True.intro⟩, step134410⟩, True.intro⟩, step134411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34909 : Forces 13 101 9 [1,5,0,3,0,4,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step74536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74537⟩, True.intro⟩, step74538⟩, True.intro⟩, step74539⟩, True.intro⟩, step74540⟩, True.intro⟩, step74541⟩, True.intro⟩
  decide +kernel

theorem step74542 : Forces 13 101 10 [1,5,0,3,0,4,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74543 : Forces 13 101 10 [1,5,9,3,0,4,0,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step74544 : Forces 13 101 10 [1,5,0,3,9,4,0,0,8,7,0,2] [] Required := by
  refine priced 9997 [(588,p 0x3262d4316932a92730739439c834518828c2),(588,p 0x3262d431692a990730739439c82c418820c2),(589,p 0x316b2239ce)] ?_
  decide +kernel

theorem step74545 : Forces 13 101 10 [1,5,0,3,0,4,9,0,8,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74546 : Forces 13 101 10 [1,5,0,3,0,4,0,9,8,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134412 : Forces 13 101 11 [1,5,0,3,0,4,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134413 : Forces 13 101 11 [1,5,10,3,0,4,0,0,8,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step134414 : Forces 13 101 11 [1,5,0,3,10,4,0,0,8,7,9,2] [] Required := by
  refine priced 50 [(3,p 0x32a94730839441c834618830c2),(2,p 0x2a890730739439c82c418820c2),(1,p 0x89e39cc)] ?_
  decide +kernel

theorem step134415 : Forces 13 101 11 [1,5,0,3,0,4,10,0,8,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134416 : Forces 13 101 11 [1,5,0,3,0,4,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step74547 : Forces 13 101 10 [1,5,0,3,0,4,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step134412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134413⟩, True.intro⟩, step134414⟩, True.intro⟩, step134415⟩, step134416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34910 : Forces 13 101 9 [1,5,0,3,0,4,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step74542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74543⟩, True.intro⟩, step74544⟩, True.intro⟩, step74545⟩, step74546⟩, True.intro⟩, True.intro⟩, step74547⟩, True.intro⟩
  decide +kernel

theorem step74548 : Forces 13 101 10 [1,5,0,3,0,4,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74549 : Forces 13 101 10 [1,5,9,3,0,4,0,0,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step74550 : Forces 13 101 10 [1,5,0,3,9,4,0,0,0,7,8,2] [] Required := by
  refine priced 10000 [(682,p 0xcb2a92730839441c834618830c2),(151,p 0xcaa890730739439c834618830c2),(531,p 0x2a89e39cc),(530,p 0x9a239ce)] ?_
  decide +kernel

theorem step210652 : Forces 13 101 12 [1,5,0,3,0,4,9,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210653 : Forces 13 101 12 [1,5,11,3,0,4,9,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210654 : Forces 13 101 12 [1,5,0,3,11,4,9,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step303253 : Forces 13 101 13 [1,5,0,3,0,4,9,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303254 : Forces 13 101 13 [1,5,12,3,0,4,9,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303255 : Forces 13 101 13 [1,5,0,3,12,4,9,11,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303256 : Forces 13 101 13 [1,5,0,3,0,4,9,11,12,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step210655 : Forces 13 101 12 [1,5,0,3,0,4,9,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step303253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303254⟩, True.intro⟩, step303255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210656 : Forces 13 101 12 [1,5,0,3,0,4,9,0,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134417 : Forces 13 101 11 [1,5,0,3,0,4,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step210652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210653⟩, True.intro⟩, step210654⟩, True.intro⟩, True.intro⟩, step210655⟩, step210656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74551 : Forces 13 101 10 [1,5,0,3,0,4,9,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134417
  decide +kernel

theorem step210657 : Forces 13 101 12 [1,5,0,3,0,4,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210658 : Forces 13 101 12 [1,5,11,3,0,4,0,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210659 : Forces 13 101 12 [1,5,0,3,11,4,0,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step210660 : Forces 13 101 12 [1,5,0,3,0,4,11,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step303257 : Forces 13 101 13 [1,5,0,3,0,4,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303258 : Forces 13 101 13 [1,5,12,3,0,4,0,9,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303259 : Forces 13 101 13 [1,5,0,3,12,4,0,9,11,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303260 : Forces 13 101 13 [1,5,0,3,0,4,12,9,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step210661 : Forces 13 101 12 [1,5,0,3,0,4,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step303257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303258⟩, True.intro⟩, step303259⟩, True.intro⟩, step303260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134418 : Forces 13 101 11 [1,5,0,3,0,4,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step210657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210658⟩, True.intro⟩, step210659⟩, True.intro⟩, step210660⟩, True.intro⟩, step210661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74552 : Forces 13 101 10 [1,5,0,3,0,4,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134418
  decide +kernel

theorem step210662 : Forces 13 101 12 [1,5,0,3,0,4,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210663 : Forces 13 101 12 [1,5,11,3,0,4,0,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210664 : Forces 13 101 12 [1,5,0,3,11,4,0,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step210665 : Forces 13 101 12 [1,5,0,3,0,4,11,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step303261 : Forces 13 101 13 [1,5,0,3,0,4,0,11,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303262 : Forces 13 101 13 [1,5,12,3,0,4,0,11,9,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303263 : Forces 13 101 13 [1,5,0,3,12,4,0,11,9,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303264 : Forces 13 101 13 [1,5,0,3,0,4,12,11,9,7,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step210666 : Forces 13 101 12 [1,5,0,3,0,4,0,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step303261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303262⟩, True.intro⟩, step303263⟩, True.intro⟩, step303264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134419 : Forces 13 101 11 [1,5,0,3,0,4,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step210662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210663⟩, True.intro⟩, step210664⟩, True.intro⟩, step210665⟩, step210666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74553 : Forces 13 101 10 [1,5,0,3,0,4,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134419
  decide +kernel

theorem step34911 : Forces 13 101 9 [1,5,0,3,0,4,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step74548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74549⟩, True.intro⟩, step74550⟩, True.intro⟩, step74551⟩, step74552⟩, step74553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15522 : Forces 13 101 8 [1,5,0,3,0,4,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step34905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34906⟩, True.intro⟩, step34907⟩, True.intro⟩, step34908⟩, step34909⟩, step34910⟩, True.intro⟩, step34911⟩, True.intro⟩
  decide +kernel

theorem step34912 : Forces 13 101 9 [1,5,0,3,0,4,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34913 : Forces 13 101 9 [1,5,8,3,0,4,0,0,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step34914 : Forces 13 101 9 [1,5,0,3,8,4,0,0,0,0,7,2] [] Required := by
  refine priced 9999 [(417,p 0x32cb2992730839439c834618830c2),(416,p 0x32caa990730839439c834618830c2),(2917,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step134420 : Forces 13 101 11 [1,5,0,3,0,4,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134421 : Forces 13 101 11 [1,5,10,3,0,4,8,0,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x154c8420294a)] ?_
  decide +kernel

theorem step134422 : Forces 13 101 11 [1,5,0,3,10,4,8,0,0,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x6554c841c420c2c418820c2),(4285,p 0xaa64210)] ?_
  decide +kernel

theorem step210667 : Forces 13 101 12 [1,5,0,3,0,4,8,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210668 : Forces 13 101 12 [1,5,11,3,0,4,8,10,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step210669 : Forces 13 101 12 [1,5,0,3,11,4,8,10,0,0,7,2] [] Required := by
  refine collision 3 6 6 8 18 ?_
  decide +kernel

theorem step376960 : Forces 13 101 14 [1,5,0,3,0,4,8,10,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step376961 : Forces 13 101 14 [1,5,13,3,0,4,8,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step376962 : Forces 13 101 14 [1,5,0,3,13,4,8,10,11,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step376963 : Forces 13 101 14 [1,5,0,3,0,4,8,10,11,13,7,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step303265 : Forces 13 101 13 [1,5,0,3,0,4,8,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step376960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376961⟩, True.intro⟩, step376962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210670 : Forces 13 101 12 [1,5,0,3,0,4,8,10,11,0,7,2] [] Required := by
  refine advance 5 7 ?_ step303265
  decide +kernel

theorem step210671 : Forces 13 101 12 [1,5,0,3,0,4,8,10,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step134423 : Forces 13 101 11 [1,5,0,3,0,4,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step210667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210668⟩, True.intro⟩, step210669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210670⟩, step210671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210672 : Forces 13 101 12 [1,5,0,3,0,4,8,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210673 : Forces 13 101 12 [1,5,11,3,0,4,8,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x192949264a0e21061e3148),(1,p 0xc94a49321071a2948)] ?_
  decide +kernel

theorem step210674 : Forces 13 101 12 [1,5,0,3,11,4,8,0,10,0,7,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a4952507128308414420834618830c2),(833,p 0x3262924c941c420c24418820c2),(2083,p 0xa5284210)] ?_
  decide +kernel

theorem step376964 : Forces 13 101 14 [1,5,0,3,0,4,8,11,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step376965 : Forces 13 101 14 [1,5,13,3,0,4,8,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step376966 : Forces 13 101 14 [1,5,0,3,13,4,8,11,10,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step376967 : Forces 13 101 14 [1,5,0,3,0,4,8,11,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step303266 : Forces 13 101 13 [1,5,0,3,0,4,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step376964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376965⟩, True.intro⟩, step376966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210675 : Forces 13 101 12 [1,5,0,3,0,4,8,11,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step303266
  decide +kernel

theorem step376968 : Forces 13 101 14 [1,5,0,3,0,4,8,0,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step376969 : Forces 13 101 14 [1,5,13,3,0,4,8,0,10,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step376970 : Forces 13 101 14 [1,5,0,3,13,4,8,0,10,11,7,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step376971 : Forces 13 101 14 [1,5,0,3,0,4,8,13,10,11,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step303267 : Forces 13 101 13 [1,5,0,3,0,4,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step376968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376969⟩, True.intro⟩, step376970⟩, True.intro⟩, True.intro⟩, step376971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210676 : Forces 13 101 12 [1,5,0,3,0,4,8,0,10,11,7,2] [] Required := by
  refine advance 5 7 ?_ step303267
  decide +kernel

theorem step134424 : Forces 13 101 11 [1,5,0,3,0,4,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step210672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210673⟩, True.intro⟩, step210674⟩, True.intro⟩, True.intro⟩, step210675⟩, True.intro⟩, step210676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210677 : Forces 13 101 12 [1,5,0,3,0,4,8,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210678 : Forces 13 101 12 [1,5,11,3,0,4,8,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step210679 : Forces 13 101 12 [1,5,0,3,11,4,8,0,0,10,7,2] [] Required := by
  refine priced 10002 [(833,p 0x194c941c420c24418820c2),(834,p 0x154c841c420c24418820c2),(2500,p 0x264210)] ?_
  decide +kernel

theorem step210680 : Forces 13 101 12 [1,5,0,3,0,4,8,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step376972 : Forces 13 101 14 [1,5,0,3,0,4,8,0,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step376973 : Forces 13 101 14 [1,5,13,3,0,4,8,0,11,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step376974 : Forces 13 101 14 [1,5,0,3,13,4,8,0,11,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step376975 : Forces 13 101 14 [1,5,0,3,0,4,8,13,11,10,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step303268 : Forces 13 101 13 [1,5,0,3,0,4,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step376972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376973⟩, True.intro⟩, step376974⟩, True.intro⟩, True.intro⟩, step376975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210681 : Forces 13 101 12 [1,5,0,3,0,4,8,0,11,10,7,2] [] Required := by
  refine advance 5 7 ?_ step303268
  decide +kernel

theorem step134425 : Forces 13 101 11 [1,5,0,3,0,4,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step210677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210678⟩, True.intro⟩, step210679⟩, True.intro⟩, True.intro⟩, step210680⟩, step210681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74554 : Forces 13 101 10 [1,5,0,3,0,4,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step134420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134421⟩, True.intro⟩, step134422⟩, True.intro⟩, True.intro⟩, step134423⟩, step134424⟩, step134425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34915 : Forces 13 101 9 [1,5,0,3,0,4,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74554
  decide +kernel

theorem step134426 : Forces 13 101 11 [1,5,0,3,0,4,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134427 : Forces 13 101 11 [1,5,10,3,0,4,0,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step134428 : Forces 13 101 11 [1,5,0,3,10,4,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(417,p 0x1725291e39cc)] ?_
  decide +kernel

theorem step210682 : Forces 13 101 12 [1,5,0,3,0,4,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210683 : Forces 13 101 12 [1,5,11,3,0,4,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step210684 : Forces 13 101 12 [1,5,0,3,11,4,10,8,0,0,7,2] [] Required := by
  refine collision 3 6 6 8 18 ?_
  decide +kernel

theorem step303269 : Forces 13 101 13 [1,5,0,3,0,4,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303270 : Forces 13 101 13 [1,5,12,3,0,4,10,8,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step303271 : Forces 13 101 13 [1,5,0,3,12,4,10,8,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step303272 : Forces 13 101 13 [1,5,0,3,0,4,10,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step210685 : Forces 13 101 12 [1,5,0,3,0,4,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step303269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303270⟩, True.intro⟩, step303271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210686 : Forces 13 101 12 [1,5,0,3,0,4,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step134429 : Forces 13 101 11 [1,5,0,3,0,4,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step210682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210683⟩, True.intro⟩, step210684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210685⟩, step210686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210687 : Forces 13 101 12 [1,5,0,3,0,4,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210688 : Forces 13 101 12 [1,5,11,3,0,4,0,8,10,0,7,2] [] Required := by
  refine priced 10000 [(476,p 0xc98a48c520992730f1ca40c51862883142),(1429,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step210689 : Forces 13 101 12 [1,5,0,3,11,4,0,8,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step303273 : Forces 13 101 13 [1,5,0,3,0,4,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303274 : Forces 13 101 13 [1,5,12,3,0,4,11,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step303275 : Forces 13 101 13 [1,5,0,3,12,4,11,8,10,0,7,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step303276 : Forces 13 101 13 [1,5,0,3,0,4,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step210690 : Forces 13 101 12 [1,5,0,3,0,4,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step303273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303274⟩, True.intro⟩, step303275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210691 : Forces 13 101 12 [1,5,0,3,0,4,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step134430 : Forces 13 101 11 [1,5,0,3,0,4,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step210687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210688⟩, True.intro⟩, step210689⟩, True.intro⟩, step210690⟩, True.intro⟩, True.intro⟩, step210691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210692 : Forces 13 101 12 [1,5,0,3,0,4,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210693 : Forces 13 101 12 [1,5,11,3,0,4,0,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step303277 : Forces 13 101 13 [1,5,0,3,11,4,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step303278 : Forces 13 101 13 [1,5,12,3,11,4,0,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376976 : Forces 13 101 14 [1,5,0,3,11,4,12,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376977 : Forces 13 101 14 [1,5,13,3,11,4,12,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step376978 : Forces 13 101 14 [1,5,0,3,11,4,12,8,13,10,7,2] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step303279 : Forces 13 101 13 [1,5,0,3,11,4,12,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step376976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376979 : Forces 13 101 14 [1,5,0,3,11,4,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376980 : Forces 13 101 14 [1,5,13,3,11,4,0,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step376981 : Forces 13 101 14 [1,5,0,3,11,4,13,8,12,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step303280 : Forces 13 101 13 [1,5,0,3,11,4,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step376979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210694 : Forces 13 101 12 [1,5,0,3,11,4,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step303277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303279⟩, True.intro⟩, step303280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210695 : Forces 13 101 12 [1,5,0,3,0,4,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210696 : Forces 13 101 12 [1,5,0,3,0,4,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134431 : Forces 13 101 11 [1,5,0,3,0,4,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step210692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210693⟩, True.intro⟩, step210694⟩, True.intro⟩, step210695⟩, True.intro⟩, step210696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74555 : Forces 13 101 10 [1,5,0,3,0,4,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step134426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134427⟩, True.intro⟩, step134428⟩, True.intro⟩, step134429⟩, True.intro⟩, step134430⟩, step134431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34916 : Forces 13 101 9 [1,5,0,3,0,4,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74555
  decide +kernel

theorem step134432 : Forces 13 101 11 [1,5,0,3,0,4,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134433 : Forces 13 101 11 [1,5,10,3,0,4,0,0,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a3148)] ?_
  decide +kernel

theorem step210697 : Forces 13 101 12 [1,5,0,3,10,4,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210698 : Forces 13 101 12 [1,5,11,3,10,4,0,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step303281 : Forces 13 101 13 [1,5,0,3,10,4,11,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303282 : Forces 13 101 13 [1,5,12,3,10,4,11,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step303283 : Forces 13 101 13 [1,5,0,3,10,4,11,12,8,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step446635 : Forces 13 101 17 [1,5,0,3,10,4,11,0,8,12,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step446636 : Forces 13 101 17 [1,5,16,3,10,4,11,0,8,12,7,2] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step446637 : Forces 13 101 17 [1,5,0,3,10,4,11,16,8,12,7,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step438469 : Forces 13 101 16 [1,5,0,3,10,4,11,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step446635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418190 : Forces 13 101 15 [1,5,0,3,10,4,11,0,8,12,7,2] [] Required := by
  refine advance 5 7 ?_ step438469
  decide +kernel

theorem step376982 : Forces 13 101 14 [1,5,0,3,10,4,11,0,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step418190
  decide +kernel

theorem step303284 : Forces 13 101 13 [1,5,0,3,10,4,11,0,8,12,7,2] [] Required := by
  refine advance 3 5 ?_ step376982
  decide +kernel

theorem step210699 : Forces 13 101 12 [1,5,0,3,10,4,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step303281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303283⟩, True.intro⟩, step303284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210700 : Forces 13 101 12 [1,5,0,3,10,4,0,11,8,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839441c834618830c2),(1667,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step303285 : Forces 13 101 13 [1,5,0,3,10,4,0,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step303286 : Forces 13 101 13 [1,5,12,3,10,4,0,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step303287 : Forces 13 101 13 [1,5,0,3,10,4,12,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step303288 : Forces 13 101 13 [1,5,0,3,10,4,0,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210701 : Forces 13 101 12 [1,5,0,3,10,4,0,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step303285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303287⟩, step303288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134434 : Forces 13 101 11 [1,5,0,3,10,4,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step210697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210699⟩, step210700⟩, True.intro⟩, step210701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210702 : Forces 13 101 12 [1,5,0,3,0,4,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210703 : Forces 13 101 12 [1,5,11,3,0,4,10,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step210704 : Forces 13 101 12 [1,5,0,3,11,4,10,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step303289 : Forces 13 101 13 [1,5,0,3,0,4,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303290 : Forces 13 101 13 [1,5,12,3,0,4,10,11,8,0,7,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step303291 : Forces 13 101 13 [1,5,0,3,12,4,10,11,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step303292 : Forces 13 101 13 [1,5,0,3,0,4,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step210705 : Forces 13 101 12 [1,5,0,3,0,4,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step303289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303290⟩, True.intro⟩, step303291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303293 : Forces 13 101 13 [1,5,0,3,0,4,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303294 : Forces 13 101 13 [1,5,12,3,0,4,10,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step303295 : Forces 13 101 13 [1,5,0,3,12,4,10,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step303296 : Forces 13 101 13 [1,5,0,3,0,4,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210706 : Forces 13 101 12 [1,5,0,3,0,4,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step303293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303294⟩, True.intro⟩, step303295⟩, True.intro⟩, True.intro⟩, step303296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134435 : Forces 13 101 11 [1,5,0,3,0,4,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step210702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210703⟩, True.intro⟩, step210704⟩, True.intro⟩, True.intro⟩, step210705⟩, True.intro⟩, step210706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210707 : Forces 13 101 12 [1,5,0,3,0,4,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210708 : Forces 13 101 12 [1,5,11,3,0,4,0,10,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step210709 : Forces 13 101 12 [1,5,0,3,11,4,0,10,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step303297 : Forces 13 101 13 [1,5,0,3,0,4,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303298 : Forces 13 101 13 [1,5,12,3,0,4,11,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step303299 : Forces 13 101 13 [1,5,0,3,12,4,11,10,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step303300 : Forces 13 101 13 [1,5,0,3,0,4,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step210710 : Forces 13 101 12 [1,5,0,3,0,4,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step303297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303298⟩, True.intro⟩, step303299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210711 : Forces 13 101 12 [1,5,0,3,0,4,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step134436 : Forces 13 101 11 [1,5,0,3,0,4,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step210707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210708⟩, True.intro⟩, step210709⟩, True.intro⟩, step210710⟩, True.intro⟩, True.intro⟩, step210711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210712 : Forces 13 101 12 [1,5,0,3,0,4,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210713 : Forces 13 101 12 [1,5,11,3,0,4,0,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step210714 : Forces 13 101 12 [1,5,0,3,11,4,0,0,8,10,7,2] [] Required := by
  refine collision 3 6 8 10 18 ?_
  decide +kernel

theorem step303301 : Forces 13 101 13 [1,5,0,3,0,4,11,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303302 : Forces 13 101 13 [1,5,12,3,0,4,11,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303303 : Forces 13 101 13 [1,5,0,3,12,4,11,0,8,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303304 : Forces 13 101 13 [1,5,0,3,0,4,11,12,8,10,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step210715 : Forces 13 101 12 [1,5,0,3,0,4,11,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step303301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303302⟩, True.intro⟩, step303303⟩, True.intro⟩, True.intro⟩, step303304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210716 : Forces 13 101 12 [1,5,0,3,0,4,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134437 : Forces 13 101 11 [1,5,0,3,0,4,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step210712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210713⟩, True.intro⟩, step210714⟩, True.intro⟩, step210715⟩, step210716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74556 : Forces 13 101 10 [1,5,0,3,0,4,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step134432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134433⟩, True.intro⟩, step134434⟩, True.intro⟩, step134435⟩, step134436⟩, True.intro⟩, step134437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34917 : Forces 13 101 9 [1,5,0,3,0,4,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74556
  decide +kernel

theorem step134438 : Forces 13 101 11 [1,5,0,3,0,4,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134439 : Forces 13 101 11 [1,5,10,3,0,4,0,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step134440 : Forces 13 101 11 [1,5,0,3,10,4,0,0,0,8,7,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step210717 : Forces 13 101 12 [1,5,0,3,0,4,10,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210718 : Forces 13 101 12 [1,5,11,3,0,4,10,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210719 : Forces 13 101 12 [1,5,0,3,11,4,10,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step303305 : Forces 13 101 13 [1,5,0,3,0,4,10,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303306 : Forces 13 101 13 [1,5,12,3,0,4,10,11,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303307 : Forces 13 101 13 [1,5,0,3,12,4,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step376983 : Forces 13 101 14 [1,5,0,3,0,4,10,11,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376984 : Forces 13 101 14 [1,5,13,3,0,4,10,11,12,8,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step376985 : Forces 13 101 14 [1,5,0,3,13,4,10,11,12,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step303308 : Forces 13 101 13 [1,5,0,3,0,4,10,11,12,8,7,2] [] Required := by
  refine splitGap ?_ step376983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376984⟩, True.intro⟩, step376985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210720 : Forces 13 101 12 [1,5,0,3,0,4,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step303305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303306⟩, True.intro⟩, step303307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303309 : Forces 13 101 13 [1,5,0,3,0,4,10,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303310 : Forces 13 101 13 [1,5,12,3,0,4,10,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303311 : Forces 13 101 13 [1,5,0,3,12,4,10,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303312 : Forces 13 101 13 [1,5,0,3,0,4,10,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step210721 : Forces 13 101 12 [1,5,0,3,0,4,10,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step303309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303310⟩, True.intro⟩, step303311⟩, True.intro⟩, True.intro⟩, step303312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134441 : Forces 13 101 11 [1,5,0,3,0,4,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step210717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210718⟩, True.intro⟩, step210719⟩, True.intro⟩, True.intro⟩, step210720⟩, step210721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210722 : Forces 13 101 12 [1,5,0,3,0,4,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210723 : Forces 13 101 12 [1,5,11,3,0,4,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210724 : Forces 13 101 12 [1,5,0,3,11,4,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step210725 : Forces 13 101 12 [1,5,0,3,0,4,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step303313 : Forces 13 101 13 [1,5,0,3,0,4,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303314 : Forces 13 101 13 [1,5,12,3,0,4,0,10,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303315 : Forces 13 101 13 [1,5,0,3,12,4,0,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303316 : Forces 13 101 13 [1,5,0,3,0,4,12,10,11,8,7,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step210726 : Forces 13 101 12 [1,5,0,3,0,4,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step303313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303314⟩, True.intro⟩, step303315⟩, True.intro⟩, step303316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134442 : Forces 13 101 11 [1,5,0,3,0,4,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step210722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210723⟩, True.intro⟩, step210724⟩, True.intro⟩, step210725⟩, True.intro⟩, step210726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210727 : Forces 13 101 12 [1,5,0,3,0,4,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210728 : Forces 13 101 12 [1,5,11,3,0,4,0,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step210729 : Forces 13 101 12 [1,5,0,3,11,4,0,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step210730 : Forces 13 101 12 [1,5,0,3,0,4,11,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step303317 : Forces 13 101 13 [1,5,0,3,0,4,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303318 : Forces 13 101 13 [1,5,12,3,0,4,0,11,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303319 : Forces 13 101 13 [1,5,0,3,12,4,0,11,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303320 : Forces 13 101 13 [1,5,0,3,0,4,12,11,10,8,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step210731 : Forces 13 101 12 [1,5,0,3,0,4,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step303317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303318⟩, True.intro⟩, step303319⟩, True.intro⟩, step303320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134443 : Forces 13 101 11 [1,5,0,3,0,4,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step210727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210728⟩, True.intro⟩, step210729⟩, True.intro⟩, step210730⟩, step210731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74557 : Forces 13 101 10 [1,5,0,3,0,4,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step134438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134439⟩, True.intro⟩, step134440⟩, True.intro⟩, step134441⟩, step134442⟩, step134443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34918 : Forces 13 101 9 [1,5,0,3,0,4,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step74557
  decide +kernel

theorem step15523 : Forces 13 101 8 [1,5,0,3,0,4,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step34912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34913⟩, True.intro⟩, step34914⟩, True.intro⟩, step34915⟩, step34916⟩, step34917⟩, step34918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2863 : Forces 13 101 6 [1,0,5,3,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x196595d324e61e314818a3122082),(417,p 0x196554d120e61e314818a3122082),(417,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step2864 : Forces 13 101 6 [1,0,0,3,5,4,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965965324e610728839069a3082),(417,p 0x6594d13c739839ca1ce40a1082),(417,p 0x1965321080a1082)] ?_
  decide +kernel

end Pure13L101
