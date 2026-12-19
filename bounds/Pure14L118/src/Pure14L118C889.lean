import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39700 : Forces 14 118 11 [1,6,0,0,8,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step75963 : Forces 14 118 12 [1,6,10,0,8,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step75964 : Forces 14 118 12 [1,6,10,11,8,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4c83143988),(869,p 0x36daa5250252722398a),(435,p 0x36baa4a50252722318a)] ?_
  decide +kernel

theorem step123757 : Forces 14 118 13 [1,6,10,0,8,11,9,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step123758 : Forces 14 118 13 [1,6,10,12,8,11,9,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123759 : Forces 14 118 13 [1,6,10,0,8,11,9,4,12,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step171492 : Forces 14 118 15 [1,6,10,0,8,11,9,4,0,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171493 : Forces 14 118 15 [1,6,10,14,8,11,9,4,0,12,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step179692 : Forces 14 118 16 [1,6,10,0,8,11,9,4,14,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179693 : Forces 14 118 16 [1,6,10,15,8,11,9,4,14,12,0,3,2] [] Required := by
  refine collision 1 5 6 10 39 ?_
  decide +kernel

theorem step179694 : Forces 14 118 16 [1,6,10,0,8,11,9,4,14,12,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step171494 : Forces 14 118 15 [1,6,10,0,8,11,9,4,14,12,0,3,2] [] Required := by
  refine splitGap ?_ step179692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171495 : Forces 14 118 15 [1,6,10,0,8,11,9,4,0,12,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step156105 : Forces 14 118 14 [1,6,10,0,8,11,9,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step171492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171494⟩, True.intro⟩, step171495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123760 : Forces 14 118 13 [1,6,10,0,8,11,9,4,0,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156105
  decide +kernel

theorem step123761 : Forces 14 118 13 [1,6,10,0,8,11,9,4,0,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75965 : Forces 14 118 12 [1,6,10,0,8,11,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123759⟩, step123760⟩, step123761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123762 : Forces 14 118 13 [1,6,10,0,8,0,9,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step123763 : Forces 14 118 13 [1,6,10,12,8,0,9,4,11,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x36d94a48a520528e4483143188),(477,p 0xdb65292294822398a),(476,p 0x6ca528398c)] ?_
  decide +kernel

theorem step123764 : Forces 14 118 13 [1,6,10,0,8,12,9,4,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step171496 : Forces 14 118 15 [1,6,10,0,8,0,9,4,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171497 : Forces 14 118 15 [1,6,10,14,8,0,9,4,11,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step171498 : Forces 14 118 15 [1,6,10,0,8,14,9,4,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step171499 : Forces 14 118 15 [1,6,10,0,8,0,9,4,11,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156106 : Forces 14 118 14 [1,6,10,0,8,0,9,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step171496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171497⟩, True.intro⟩, step171498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123765 : Forces 14 118 13 [1,6,10,0,8,0,9,4,11,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156106
  decide +kernel

theorem step123766 : Forces 14 118 13 [1,6,10,0,8,0,9,4,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75966 : Forces 14 118 12 [1,6,10,0,8,0,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123763⟩, True.intro⟩, step123764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123765⟩, step123766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123767 : Forces 14 118 13 [1,6,10,0,8,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123768 : Forces 14 118 13 [1,6,10,12,8,0,9,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c83143988),(869,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step171500 : Forces 14 118 15 [1,6,10,0,8,12,9,4,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171501 : Forces 14 118 15 [1,6,10,14,8,12,9,4,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step171502 : Forces 14 118 15 [1,6,10,0,8,12,9,4,14,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step171503 : Forces 14 118 15 [1,6,10,0,8,12,9,4,0,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156107 : Forces 14 118 14 [1,6,10,0,8,12,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step171500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171502⟩, True.intro⟩, step171503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123769 : Forces 14 118 13 [1,6,10,0,8,12,9,4,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156107
  decide +kernel

theorem step123770 : Forces 14 118 13 [1,6,10,0,8,0,9,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step123771 : Forces 14 118 13 [1,6,10,0,8,0,9,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75967 : Forces 14 118 12 [1,6,10,0,8,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123768⟩, True.intro⟩, step123769⟩, True.intro⟩, True.intro⟩, step123770⟩, True.intro⟩, step123771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75968 : Forces 14 118 12 [1,6,10,0,8,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39701 : Forces 14 118 11 [1,6,10,0,8,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75964⟩, True.intro⟩, step75965⟩, True.intro⟩, True.intro⟩, step75966⟩, step75967⟩, step75968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75969 : Forces 14 118 12 [1,6,0,10,8,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step75970 : Forces 14 118 12 [1,6,11,10,8,0,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step75971 : Forces 14 118 12 [1,6,0,10,8,11,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(317,p 0x1b6db35281493894984a4a34518828c2),(477,p 0xdb6a94940949c4a4c2c418820c2),(476,p 0x6db54a4a04a4e2c418820c2),(159,p 0x6d54c94a018c6)] ?_
  decide +kernel

theorem step123772 : Forces 14 118 13 [1,6,0,10,8,0,9,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123773 : Forces 14 118 13 [1,6,12,10,8,0,9,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123774 : Forces 14 118 13 [1,6,0,10,8,12,9,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step123775 : Forces 14 118 13 [1,6,0,10,8,0,9,4,11,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123776 : Forces 14 118 13 [1,6,0,10,8,0,9,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step75972 : Forces 14 118 12 [1,6,0,10,8,0,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123773⟩, True.intro⟩, True.intro⟩, step123774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123775⟩, step123776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123777 : Forces 14 118 13 [1,6,0,10,8,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123778 : Forces 14 118 13 [1,6,12,10,8,0,9,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step171504 : Forces 14 118 15 [1,6,0,10,8,12,9,4,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171505 : Forces 14 118 15 [1,6,14,10,8,12,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171506 : Forces 14 118 15 [1,6,0,10,8,12,9,4,14,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step171507 : Forces 14 118 15 [1,6,0,10,8,12,9,4,0,11,14,3,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step156108 : Forces 14 118 14 [1,6,0,10,8,12,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step171504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171506⟩, True.intro⟩, step171507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123779 : Forces 14 118 13 [1,6,0,10,8,12,9,4,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156108
  decide +kernel

theorem step123780 : Forces 14 118 13 [1,6,0,10,8,0,9,4,12,11,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step171508 : Forces 14 118 15 [1,6,0,10,8,0,9,4,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171509 : Forces 14 118 15 [1,6,14,10,8,0,9,4,0,11,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x54a4a04a4e4473143188),(1,p 0x2a5250252722318a)] ?_
  decide +kernel

theorem step171510 : Forces 14 118 15 [1,6,0,10,8,14,9,4,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step171511 : Forces 14 118 15 [1,6,0,10,8,0,9,4,14,11,12,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step156109 : Forces 14 118 14 [1,6,0,10,8,0,9,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step171508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171509⟩, True.intro⟩, True.intro⟩, step171510⟩, True.intro⟩, True.intro⟩, step171511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123781 : Forces 14 118 13 [1,6,0,10,8,0,9,4,0,11,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156109
  decide +kernel

theorem step75973 : Forces 14 118 12 [1,6,0,10,8,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123778⟩, True.intro⟩, True.intro⟩, step123779⟩, True.intro⟩, True.intro⟩, step123780⟩, True.intro⟩, step123781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123782 : Forces 14 118 13 [1,6,0,10,8,0,9,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123783 : Forces 14 118 13 [1,6,12,10,8,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123784 : Forces 14 118 13 [1,6,0,10,8,12,9,4,0,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b54a4a04a4e2c418820c2),(2,p 0x154c94a018c6),(1,p 0x5294)] ?_
  decide +kernel

theorem step123785 : Forces 14 118 13 [1,6,0,10,8,0,9,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step179695 : Forces 14 118 16 [1,6,0,10,8,0,9,4,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step186164 : Forces 14 118 18 [1,6,15,10,8,0,9,4,0,12,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c99062873103186),(2,p 0x54a4a04a4e4473143188),(2,p 0x1325281e318a)] ?_
  decide +kernel

theorem step186165 : Forces 14 118 18 [1,6,15,10,8,17,9,4,0,12,11,3,2] [] Required := by
  refine collision 5 7 9 12 26 ?_
  decide +kernel

theorem step186166 : Forces 14 118 18 [1,6,15,10,8,0,9,4,17,12,11,3,2] [] Required := by
  refine collision 0 5 8 11 40 ?_
  decide +kernel

theorem step184308 : Forces 14 118 17 [1,6,15,10,8,0,9,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step186164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186165⟩, True.intro⟩, True.intro⟩, step186166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179696 : Forces 14 118 16 [1,6,15,10,8,0,9,4,0,12,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184308
  decide +kernel

theorem step179697 : Forces 14 118 16 [1,6,0,10,8,15,9,4,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step179698 : Forces 14 118 16 [1,6,0,10,8,0,9,4,15,12,11,3,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step171512 : Forces 14 118 15 [1,6,0,10,8,0,9,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step179695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179696⟩, True.intro⟩, True.intro⟩, step179697⟩, True.intro⟩, True.intro⟩, step179698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156110 : Forces 14 118 14 [1,6,0,10,8,0,9,4,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171512
  decide +kernel

theorem step123786 : Forces 14 118 13 [1,6,0,10,8,0,9,4,0,12,11,3,2] [] Required := by
  refine advance 6 8 ?_ step156110
  decide +kernel

theorem step75974 : Forces 14 118 12 [1,6,0,10,8,0,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123783⟩, True.intro⟩, True.intro⟩, step123784⟩, True.intro⟩, True.intro⟩, step123785⟩, step123786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39702 : Forces 14 118 11 [1,6,0,10,8,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75970⟩, True.intro⟩, True.intro⟩, step75971⟩, True.intro⟩, True.intro⟩, step75972⟩, step75973⟩, step75974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75975 : Forces 14 118 12 [1,6,0,0,8,10,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step75976 : Forces 14 118 12 [1,6,11,0,8,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step75977 : Forces 14 118 12 [1,6,0,11,8,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step75978 : Forces 14 118 12 [1,6,0,0,8,10,9,4,11,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step123787 : Forces 14 118 13 [1,6,0,0,8,10,9,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step123788 : Forces 14 118 13 [1,6,12,0,8,10,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123789 : Forces 14 118 13 [1,6,0,12,8,10,9,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(244,p 0xd9ab51b312814938a4984a4a34518828c2),(244,p 0x6cd5a8a94940a49c4a4c2c418820c2),(975,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123790 : Forces 14 118 13 [1,6,0,0,8,10,9,4,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step123791 : Forces 14 118 13 [1,6,0,0,8,10,9,4,0,11,12,3,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step75979 : Forces 14 118 12 [1,6,0,0,8,10,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123788⟩, step123789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123790⟩, True.intro⟩, step123791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75980 : Forces 14 118 12 [1,6,0,0,8,10,9,4,0,0,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x6d5292812938d24418820c2),(1428,p 0x55325281218c6)] ?_
  decide +kernel

theorem step39703 : Forces 14 118 11 [1,6,0,0,8,10,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75976⟩, step75977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75978⟩, step75979⟩, step75980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75981 : Forces 14 118 12 [1,6,0,0,8,0,9,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step123792 : Forces 14 118 13 [1,6,11,0,8,0,9,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step123793 : Forces 14 118 13 [1,6,11,12,8,0,9,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step123794 : Forces 14 118 13 [1,6,11,0,8,12,9,4,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step179699 : Forces 14 118 16 [1,6,11,0,8,0,9,4,10,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step179700 : Forces 14 118 16 [1,6,11,15,8,0,9,4,10,12,0,3,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step179701 : Forces 14 118 16 [1,6,11,0,8,15,9,4,10,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step179702 : Forces 14 118 16 [1,6,11,0,8,0,9,4,10,12,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step171513 : Forces 14 118 15 [1,6,11,0,8,0,9,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step179699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179700⟩, True.intro⟩, step179701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156111 : Forces 14 118 14 [1,6,11,0,8,0,9,4,10,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step171513
  decide +kernel

theorem step123795 : Forces 14 118 13 [1,6,11,0,8,0,9,4,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156111
  decide +kernel

theorem step123796 : Forces 14 118 13 [1,6,11,0,8,0,9,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75982 : Forces 14 118 12 [1,6,11,0,8,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123793⟩, True.intro⟩, step123794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123795⟩, step123796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123797 : Forces 14 118 13 [1,6,0,11,8,0,9,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123798 : Forces 14 118 13 [1,6,12,11,8,0,9,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step123799 : Forces 14 118 13 [1,6,0,11,8,12,9,4,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step123800 : Forces 14 118 13 [1,6,0,11,8,0,9,4,10,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123801 : Forces 14 118 13 [1,6,0,11,8,0,9,4,10,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa48d5205a8e4c9314418834518828c2),(1,p 0x294a1e318a1c318818c2),(1,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step75983 : Forces 14 118 12 [1,6,0,11,8,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123798⟩, True.intro⟩, True.intro⟩, step123799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123800⟩, step123801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75984 : Forces 14 118 12 [1,6,0,0,8,11,9,4,10,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step75985 : Forces 14 118 12 [1,6,0,0,8,0,9,4,10,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step75986 : Forces 14 118 12 [1,6,0,0,8,0,9,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39704 : Forces 14 118 11 [1,6,0,0,8,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75982⟩, step75983⟩, True.intro⟩, step75984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75985⟩, step75986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75987 : Forces 14 118 12 [1,6,0,0,8,0,9,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123802 : Forces 14 118 13 [1,6,11,0,8,0,9,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123803 : Forces 14 118 13 [1,6,11,12,8,0,9,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step171514 : Forces 14 118 15 [1,6,11,0,8,12,9,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171515 : Forces 14 118 15 [1,6,11,14,8,12,9,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step171516 : Forces 14 118 15 [1,6,11,0,8,12,9,4,14,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step171517 : Forces 14 118 15 [1,6,11,0,8,12,9,4,0,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156112 : Forces 14 118 14 [1,6,11,0,8,12,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step171514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171516⟩, True.intro⟩, step171517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123804 : Forces 14 118 13 [1,6,11,0,8,12,9,4,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156112
  decide +kernel

theorem step171518 : Forces 14 118 15 [1,6,11,0,8,0,9,4,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171519 : Forces 14 118 15 [1,6,11,14,8,0,9,4,12,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step171520 : Forces 14 118 15 [1,6,11,0,8,14,9,4,12,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step171521 : Forces 14 118 15 [1,6,11,0,8,0,9,4,12,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156113 : Forces 14 118 14 [1,6,11,0,8,0,9,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step171518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171519⟩, True.intro⟩, step171520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123805 : Forces 14 118 13 [1,6,11,0,8,0,9,4,12,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156113
  decide +kernel

theorem step123806 : Forces 14 118 13 [1,6,11,0,8,0,9,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75988 : Forces 14 118 12 [1,6,11,0,8,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123803⟩, True.intro⟩, step123804⟩, True.intro⟩, True.intro⟩, step123805⟩, True.intro⟩, step123806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123807 : Forces 14 118 13 [1,6,0,11,8,0,9,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123808 : Forces 14 118 13 [1,6,12,11,8,0,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step171522 : Forces 14 118 15 [1,6,0,11,8,12,9,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171523 : Forces 14 118 15 [1,6,14,11,8,12,9,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step171524 : Forces 14 118 15 [1,6,0,11,8,12,9,4,14,10,0,3,2] [] Required := by
  refine priced 100 [(1,p 0xd9ab50d5a462d034618830c2),(4,p 0xd9ab50d5a45ad034518828c2),(1,p 0x6cd5a86ad234518828c2),(1,p 0x6cd5a86ad22c418820c2),(1,p 0x6cd5a85ad22c418820c2),(3,p 0x366ad424418820c2),(1,p 0x366ad424318818c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step171525 : Forces 14 118 15 [1,6,0,11,8,12,9,4,0,10,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156114 : Forces 14 118 14 [1,6,0,11,8,12,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step171522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171524⟩, True.intro⟩, step171525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123809 : Forces 14 118 13 [1,6,0,11,8,12,9,4,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156114
  decide +kernel

theorem step123810 : Forces 14 118 13 [1,6,0,11,8,0,9,4,12,10,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step171526 : Forces 14 118 15 [1,6,0,11,8,0,9,4,0,10,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171527 : Forces 14 118 15 [1,6,14,11,8,0,9,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step171528 : Forces 14 118 15 [1,6,0,11,8,14,9,4,0,10,12,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step171529 : Forces 14 118 15 [1,6,0,11,8,0,9,4,14,10,12,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step156115 : Forces 14 118 14 [1,6,0,11,8,0,9,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step171526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171527⟩, True.intro⟩, True.intro⟩, step171528⟩, True.intro⟩, True.intro⟩, step171529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123811 : Forces 14 118 13 [1,6,0,11,8,0,9,4,0,10,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156115
  decide +kernel

theorem step75989 : Forces 14 118 12 [1,6,0,11,8,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123808⟩, True.intro⟩, True.intro⟩, step123809⟩, True.intro⟩, True.intro⟩, step123810⟩, True.intro⟩, step123811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123812 : Forces 14 118 13 [1,6,0,0,8,11,9,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step123813 : Forces 14 118 13 [1,6,12,0,8,11,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123814 : Forces 14 118 13 [1,6,0,12,8,11,9,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123815 : Forces 14 118 13 [1,6,0,0,8,11,9,4,12,10,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step123816 : Forces 14 118 13 [1,6,0,0,8,11,9,4,0,10,12,3,2] [] Required := by
  refine priced 10000 [(1333,p 0x15292812938d24418820c2),(667,p 0x15292812938b1c318818c2)] ?_
  decide +kernel

theorem step75990 : Forces 14 118 12 [1,6,0,0,8,11,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123813⟩, step123814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123815⟩, True.intro⟩, step123816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75991 : Forces 14 118 12 [1,6,0,0,8,0,9,4,11,10,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step123817 : Forces 14 118 13 [1,6,0,0,8,0,9,4,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123818 : Forces 14 118 13 [1,6,12,0,8,0,9,4,0,10,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step179703 : Forces 14 118 16 [1,6,0,12,8,0,9,4,0,10,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179704 : Forces 14 118 16 [1,6,15,12,8,0,9,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step179705 : Forces 14 118 16 [1,6,0,12,8,15,9,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step179706 : Forces 14 118 16 [1,6,0,12,8,0,9,4,15,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step171530 : Forces 14 118 15 [1,6,0,12,8,0,9,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step179703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179704⟩, True.intro⟩, True.intro⟩, step179705⟩, True.intro⟩, True.intro⟩, step179706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156116 : Forces 14 118 14 [1,6,0,12,8,0,9,4,0,10,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171530
  decide +kernel

theorem step123819 : Forces 14 118 13 [1,6,0,12,8,0,9,4,0,10,11,3,2] [] Required := by
  refine advance 6 8 ?_ step156116
  decide +kernel

theorem step123820 : Forces 14 118 13 [1,6,0,0,8,12,9,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step123821 : Forces 14 118 13 [1,6,0,0,8,0,9,4,12,10,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step75992 : Forces 14 118 12 [1,6,0,0,8,0,9,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step123817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123818⟩, step123819⟩, True.intro⟩, step123820⟩, True.intro⟩, True.intro⟩, step123821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39705 : Forces 14 118 11 [1,6,0,0,8,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75988⟩, step75989⟩, True.intro⟩, step75990⟩, True.intro⟩, True.intro⟩, step75991⟩, True.intro⟩, step75992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39706 : Forces 14 118 11 [1,6,0,0,8,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21314 : Forces 14 118 10 [1,6,0,0,8,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39701⟩, step39702⟩, True.intro⟩, step39703⟩, True.intro⟩, True.intro⟩, step39704⟩, step39705⟩, step39706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39707 : Forces 14 118 11 [1,6,0,0,8,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step75993 : Forces 14 118 12 [1,6,10,0,8,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step75994 : Forces 14 118 12 [1,6,10,11,8,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step123822 : Forces 14 118 13 [1,6,10,0,8,11,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step123823 : Forces 14 118 13 [1,6,10,12,8,11,0,4,9,0,0,3,2] [] Required := by
  refine priced 84 [(6,p 0x36d9aa48d520a92730939441c8),(1,p 0x1b54a52452904c839839ca),(3,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step123824 : Forces 14 118 13 [1,6,10,0,8,11,12,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step123825 : Forces 14 118 13 [1,6,10,0,8,11,0,4,9,12,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step123826 : Forces 14 118 13 [1,6,10,0,8,11,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75995 : Forces 14 118 12 [1,6,10,0,8,11,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123823⟩, True.intro⟩, True.intro⟩, step123824⟩, True.intro⟩, True.intro⟩, step123825⟩, step123826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123827 : Forces 14 118 13 [1,6,10,0,8,0,11,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step123828 : Forces 14 118 13 [1,6,10,12,8,0,11,4,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step123829 : Forces 14 118 13 [1,6,10,0,8,12,11,4,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step171531 : Forces 14 118 15 [1,6,10,0,8,0,11,4,9,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171532 : Forces 14 118 15 [1,6,10,14,8,0,11,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step171533 : Forces 14 118 15 [1,6,10,0,8,14,11,4,9,12,0,3,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step171534 : Forces 14 118 15 [1,6,10,0,8,0,11,4,9,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156117 : Forces 14 118 14 [1,6,10,0,8,0,11,4,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step171531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171532⟩, True.intro⟩, step171533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123830 : Forces 14 118 13 [1,6,10,0,8,0,11,4,9,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step156117
  decide +kernel

theorem step123831 : Forces 14 118 13 [1,6,10,0,8,0,11,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75996 : Forces 14 118 12 [1,6,10,0,8,0,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123828⟩, True.intro⟩, step123829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123830⟩, step123831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123832 : Forces 14 118 13 [1,6,10,0,8,0,0,4,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step123833 : Forces 14 118 13 [1,6,10,12,8,0,0,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step123834 : Forces 14 118 13 [1,6,10,0,8,12,0,4,9,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step123835 : Forces 14 118 13 [1,6,10,0,8,0,12,4,9,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step123836 : Forces 14 118 13 [1,6,10,0,8,0,0,4,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75997 : Forces 14 118 12 [1,6,10,0,8,0,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step123832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123833⟩, True.intro⟩, step123834⟩, step123835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75998 : Forces 14 118 12 [1,6,10,0,8,0,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39708 : Forces 14 118 11 [1,6,10,0,8,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75994⟩, True.intro⟩, step75995⟩, step75996⟩, True.intro⟩, True.intro⟩, step75997⟩, step75998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75999 : Forces 14 118 12 [1,6,0,10,8,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step76000 : Forces 14 118 12 [1,6,11,10,8,0,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step76001 : Forces 14 118 12 [1,6,0,10,8,11,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123837 : Forces 14 118 13 [1,6,0,10,8,0,11,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123838 : Forces 14 118 13 [1,6,12,10,8,0,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123839 : Forces 14 118 13 [1,6,0,10,8,12,11,4,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123840 : Forces 14 118 13 [1,6,0,10,8,0,11,4,9,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123841 : Forces 14 118 13 [1,6,0,10,8,0,11,4,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76002 : Forces 14 118 12 [1,6,0,10,8,0,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123838⟩, True.intro⟩, True.intro⟩, step123839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123840⟩, step123841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76003 : Forces 14 118 12 [1,6,0,10,8,0,0,4,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step76004 : Forces 14 118 12 [1,6,0,10,8,0,0,4,9,0,11,3,2] [] Required := by
  refine priced 10004 [(517,p 0x1b35491aa4154c9314418834518828c2),(173,p 0x1b35491aa4154c8314398834518828c2),(1034,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step39709 : Forces 14 118 11 [1,6,0,10,8,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76000⟩, True.intro⟩, True.intro⟩, step76001⟩, step76002⟩, True.intro⟩, True.intro⟩, step76003⟩, step76004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76005 : Forces 14 118 12 [1,6,0,0,8,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step76006 : Forces 14 118 12 [1,6,11,0,8,10,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step76007 : Forces 14 118 12 [1,6,0,11,8,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step76008 : Forces 14 118 12 [1,6,0,0,8,10,11,4,9,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76009 : Forces 14 118 12 [1,6,0,0,8,10,0,4,9,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76010 : Forces 14 118 12 [1,6,0,0,8,10,0,4,9,0,11,3,2] [] Required := by
  refine priced 10004 [(517,p 0x1b35491aa41524e612729134518828c2),(173,p 0x1b35491aa41524e612728d34518828c2),(1034,p 0x294a10738b1c318818c2)] ?_
  decide +kernel

theorem step39710 : Forces 14 118 11 [1,6,0,0,8,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76006⟩, step76007⟩, True.intro⟩, True.intro⟩, step76008⟩, True.intro⟩, True.intro⟩, step76009⟩, step76010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76011 : Forces 14 118 12 [1,6,0,0,8,0,10,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step123842 : Forces 14 118 13 [1,6,11,0,8,0,10,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step123843 : Forces 14 118 13 [1,6,11,12,8,0,10,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step123844 : Forces 14 118 13 [1,6,11,0,8,12,10,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d52949162106),(3334,p 0x5294)] ?_
  decide +kernel

theorem step123845 : Forces 14 118 13 [1,6,11,0,8,0,10,4,9,12,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0xd9ab50d5a46ad054931488c41852082902),(213,p 0xd9ab50d5a462d04c831468a41852082902),(426,p 0x2108)] ?_
  decide +kernel

theorem step123846 : Forces 14 118 13 [1,6,11,0,8,0,10,4,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76012 : Forces 14 118 12 [1,6,11,0,8,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123843⟩, True.intro⟩, step123844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123845⟩, step123846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123847 : Forces 14 118 13 [1,6,0,11,8,0,10,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123848 : Forces 14 118 13 [1,6,12,11,8,0,10,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step123849 : Forces 14 118 13 [1,6,0,11,8,12,10,4,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123850 : Forces 14 118 13 [1,6,0,11,8,0,10,4,9,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123851 : Forces 14 118 13 [1,6,0,11,8,0,10,4,9,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa48d5205a8e4c9314418834518828c2),(1,p 0x294a1e318a1c318818c2),(1,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step76013 : Forces 14 118 12 [1,6,0,11,8,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123848⟩, True.intro⟩, True.intro⟩, step123849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123850⟩, step123851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76014 : Forces 14 118 12 [1,6,0,0,8,11,10,4,9,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76015 : Forces 14 118 12 [1,6,0,0,8,0,10,4,9,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76016 : Forces 14 118 12 [1,6,0,0,8,0,10,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39711 : Forces 14 118 11 [1,6,0,0,8,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76012⟩, step76013⟩, True.intro⟩, step76014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76015⟩, step76016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39712 : Forces 14 118 11 [1,6,0,0,8,0,0,4,9,10,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step39713 : Forces 14 118 11 [1,6,0,0,8,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21315 : Forces 14 118 10 [1,6,0,0,8,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39708⟩, step39709⟩, True.intro⟩, step39710⟩, step39711⟩, True.intro⟩, True.intro⟩, step39712⟩, step39713⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
