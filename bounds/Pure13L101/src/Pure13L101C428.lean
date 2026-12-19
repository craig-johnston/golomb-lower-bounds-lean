import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28031 : Forces 13 101 9 [1,4,0,7,0,0,0,2,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step28032 : Forces 13 101 9 [1,4,8,7,0,0,0,2,0,6,0,3] [] Required := by
  refine priced 4 [(1,p 0xc98b51529282289a2948)] ?_
  decide +kernel

theorem step28033 : Forces 13 101 9 [1,4,0,7,8,0,0,2,0,6,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step60145 : Forces 13 101 10 [1,4,0,7,0,8,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60146 : Forces 13 101 10 [1,4,9,7,0,8,0,2,0,6,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60147 : Forces 13 101 10 [1,4,0,7,9,8,0,2,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step112654 : Forces 13 101 11 [1,4,0,7,0,8,9,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step112655 : Forces 13 101 11 [1,4,10,7,0,8,9,2,0,6,0,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step112656 : Forces 13 101 11 [1,4,0,7,10,8,9,2,0,6,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step112657 : Forces 13 101 11 [1,4,0,7,0,8,9,2,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step112658 : Forces 13 101 11 [1,4,0,7,0,8,9,2,0,6,10,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step60148 : Forces 13 101 10 [1,4,0,7,0,8,9,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112655⟩, True.intro⟩, step112656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112657⟩, True.intro⟩, step112658⟩, True.intro⟩
  decide +kernel

theorem step60149 : Forces 13 101 10 [1,4,0,7,0,8,0,2,9,6,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step112659 : Forces 13 101 11 [1,4,0,7,0,8,0,2,0,6,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112660 : Forces 13 101 11 [1,4,10,7,0,8,0,2,0,6,9,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step112661 : Forces 13 101 11 [1,4,0,7,10,8,0,2,0,6,9,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step112662 : Forces 13 101 11 [1,4,0,7,0,8,10,2,0,6,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112663 : Forces 13 101 11 [1,4,0,7,0,8,0,2,10,6,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60150 : Forces 13 101 10 [1,4,0,7,0,8,0,2,0,6,9,3] [] Required := by
  refine splitGap ?_ step112659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112660⟩, True.intro⟩, step112661⟩, True.intro⟩, step112662⟩, True.intro⟩, step112663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28034 : Forces 13 101 9 [1,4,0,7,0,8,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60146⟩, True.intro⟩, step60147⟩, True.intro⟩, step60148⟩, True.intro⟩, step60149⟩, True.intro⟩, step60150⟩, True.intro⟩
  decide +kernel

theorem step60151 : Forces 13 101 10 [1,4,0,7,0,0,8,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step60152 : Forces 13 101 10 [1,4,9,7,0,0,8,2,0,6,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step60153 : Forces 13 101 10 [1,4,0,7,9,0,8,2,0,6,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60154 : Forces 13 101 10 [1,4,0,7,0,9,8,2,0,6,0,3] [] Required := by
  refine priced 9997 [(714,p 0x3262d464c4a0524e252622414834518828c2),(357,p 0x19316a2a525025271a294824418820c2),(119,p 0xc98b51525281a294824418820c2),(2381,p 0x5ad6)] ?_
  decide +kernel

theorem step60155 : Forces 13 101 10 [1,4,0,7,0,0,8,2,9,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step180228 : Forces 13 101 12 [1,4,0,7,0,0,8,2,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180229 : Forces 13 101 12 [1,4,11,7,0,0,8,2,0,6,9,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step180230 : Forces 13 101 12 [1,4,0,7,11,0,8,2,0,6,9,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step357710 : Forces 13 101 14 [1,4,0,7,0,11,8,2,0,6,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357711 : Forces 13 101 14 [1,4,13,7,0,11,8,2,0,6,9,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step408229 : Forces 13 101 15 [1,4,0,7,13,11,8,2,0,6,9,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408230 : Forces 13 101 15 [1,4,14,7,13,11,8,2,0,6,9,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408231 : Forces 13 101 15 [1,4,0,7,13,11,8,2,14,6,9,3] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step357712 : Forces 13 101 14 [1,4,0,7,13,11,8,2,0,6,9,3] [] Required := by
  refine splitGap ?_ step408229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357713 : Forces 13 101 14 [1,4,0,7,0,11,8,2,13,6,9,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268188 : Forces 13 101 13 [1,4,0,7,0,11,8,2,0,6,9,3] [] Required := by
  refine splitGap ?_ step357710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357711⟩, True.intro⟩, step357712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180231 : Forces 13 101 12 [1,4,0,7,0,11,8,2,0,6,9,3] [] Required := by
  refine advance 10 12 ?_ step268188
  decide +kernel

theorem step180232 : Forces 13 101 12 [1,4,0,7,0,0,8,2,11,6,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step112664 : Forces 13 101 11 [1,4,0,7,0,0,8,2,0,6,9,3] [] Required := by
  refine splitGap ?_ step180228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180229⟩, True.intro⟩, step180230⟩, step180231⟩, True.intro⟩, True.intro⟩, step180232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60156 : Forces 13 101 10 [1,4,0,7,0,0,8,2,0,6,9,3] [] Required := by
  refine advance 6 8 ?_ step112664
  decide +kernel

theorem step28035 : Forces 13 101 9 [1,4,0,7,0,0,8,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60152⟩, True.intro⟩, step60153⟩, step60154⟩, True.intro⟩, True.intro⟩, step60155⟩, True.intro⟩, step60156⟩, True.intro⟩
  decide +kernel

theorem step28036 : Forces 13 101 9 [1,4,0,7,0,0,0,2,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step60157 : Forces 13 101 10 [1,4,0,7,0,0,0,2,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60158 : Forces 13 101 10 [1,4,9,7,0,0,0,2,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step112665 : Forces 13 101 11 [1,4,0,7,9,0,0,2,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step112666 : Forces 13 101 11 [1,4,10,7,9,0,0,2,0,6,8,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step268189 : Forces 13 101 13 [1,4,0,7,9,10,0,2,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268190 : Forces 13 101 13 [1,4,12,7,9,10,0,2,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step268191 : Forces 13 101 13 [1,4,0,7,9,10,12,2,0,6,8,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268192 : Forces 13 101 13 [1,4,0,7,9,10,0,2,12,6,8,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180233 : Forces 13 101 12 [1,4,0,7,9,10,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step268189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268191⟩, True.intro⟩, step268192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112667 : Forces 13 101 11 [1,4,0,7,9,10,0,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180233
  decide +kernel

theorem step357714 : Forces 13 101 14 [1,4,0,7,9,0,10,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357715 : Forces 13 101 14 [1,4,13,7,9,0,10,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433869 : Forces 13 101 16 [1,4,0,7,9,13,10,2,0,6,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433870 : Forces 13 101 16 [1,4,15,7,9,13,10,2,0,6,8,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step433871 : Forces 13 101 16 [1,4,0,7,9,13,10,2,15,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408232 : Forces 13 101 15 [1,4,0,7,9,13,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step433869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357716 : Forces 13 101 14 [1,4,0,7,9,13,10,2,0,6,8,3] [] Required := by
  refine advance 9 11 ?_ step408232
  decide +kernel

theorem step357717 : Forces 13 101 14 [1,4,0,7,9,0,10,2,13,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268193 : Forces 13 101 13 [1,4,0,7,9,0,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357715⟩, True.intro⟩, True.intro⟩, step357716⟩, True.intro⟩, True.intro⟩, step357717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180234 : Forces 13 101 12 [1,4,0,7,9,0,10,2,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step268193
  decide +kernel

theorem step112668 : Forces 13 101 11 [1,4,0,7,9,0,10,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180234
  decide +kernel

theorem step112669 : Forces 13 101 11 [1,4,0,7,9,0,0,2,10,6,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step60159 : Forces 13 101 10 [1,4,0,7,9,0,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step112665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112666⟩, True.intro⟩, True.intro⟩, step112667⟩, step112668⟩, True.intro⟩, step112669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112670 : Forces 13 101 11 [1,4,0,7,0,9,0,2,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112671 : Forces 13 101 11 [1,4,10,7,0,9,0,2,0,6,8,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step112672 : Forces 13 101 11 [1,4,0,7,10,9,0,2,0,6,8,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step357718 : Forces 13 101 14 [1,4,0,7,0,9,10,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357719 : Forces 13 101 14 [1,4,13,7,0,9,10,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433872 : Forces 13 101 16 [1,4,0,7,13,9,10,2,0,6,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433873 : Forces 13 101 16 [1,4,15,7,13,9,10,2,0,6,8,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step433874 : Forces 13 101 16 [1,4,0,7,13,9,10,2,15,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408233 : Forces 13 101 15 [1,4,0,7,13,9,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step433872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357720 : Forces 13 101 14 [1,4,0,7,13,9,10,2,0,6,8,3] [] Required := by
  refine advance 9 11 ?_ step408233
  decide +kernel

theorem step357721 : Forces 13 101 14 [1,4,0,7,0,9,10,2,13,6,8,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step268194 : Forces 13 101 13 [1,4,0,7,0,9,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357719⟩, True.intro⟩, step357720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180235 : Forces 13 101 12 [1,4,0,7,0,9,10,2,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step268194
  decide +kernel

theorem step112673 : Forces 13 101 11 [1,4,0,7,0,9,10,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180235
  decide +kernel

theorem step112674 : Forces 13 101 11 [1,4,0,7,0,9,0,2,10,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60160 : Forces 13 101 10 [1,4,0,7,0,9,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step112670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112671⟩, True.intro⟩, step112672⟩, True.intro⟩, step112673⟩, True.intro⟩, step112674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60161 : Forces 13 101 10 [1,4,0,7,0,0,9,2,0,6,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60162 : Forces 13 101 10 [1,4,0,7,0,0,0,2,9,6,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28037 : Forces 13 101 9 [1,4,0,7,0,0,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step60157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60158⟩, True.intro⟩, step60159⟩, step60160⟩, step60161⟩, True.intro⟩, step60162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12786 : Forces 13 101 8 [1,4,0,7,0,0,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step28031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28032⟩, True.intro⟩, step28033⟩, step28034⟩, step28035⟩, True.intro⟩, step28036⟩, True.intro⟩, step28037⟩, True.intro⟩
  decide +kernel

theorem step28038 : Forces 13 101 9 [1,4,0,0,7,0,0,2,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60163 : Forces 13 101 10 [1,4,8,0,7,0,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60164 : Forces 13 101 10 [1,4,8,9,7,0,0,2,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step112675 : Forces 13 101 11 [1,4,8,0,7,9,0,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112676 : Forces 13 101 11 [1,4,8,10,7,9,0,2,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112677 : Forces 13 101 11 [1,4,8,0,7,9,10,2,0,6,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step112678 : Forces 13 101 11 [1,4,8,0,7,9,0,2,10,6,0,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step112679 : Forces 13 101 11 [1,4,8,0,7,9,0,2,0,6,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step60165 : Forces 13 101 10 [1,4,8,0,7,9,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112676⟩, True.intro⟩, True.intro⟩, step112677⟩, True.intro⟩, step112678⟩, True.intro⟩, step112679⟩, True.intro⟩
  decide +kernel

theorem step60166 : Forces 13 101 10 [1,4,8,0,7,0,9,2,0,6,0,3] [] Required := by
  refine priced 10001 [(290,p 0x3262d464c4a0524e4c831468a41852082902),(435,p 0x3262d464b4a0524e44831468a41852082902),(579,p 0x3262d454a4a04a4e44831458a41842082102),(1160,p 0xc5ac318c)] ?_
  decide +kernel

theorem step60167 : Forces 13 101 10 [1,4,8,0,7,0,0,2,9,6,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step60168 : Forces 13 101 10 [1,4,8,0,7,0,0,2,0,6,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28039 : Forces 13 101 9 [1,4,8,0,7,0,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60164⟩, True.intro⟩, step60165⟩, step60166⟩, True.intro⟩, step60167⟩, True.intro⟩, step60168⟩, True.intro⟩
  decide +kernel

theorem step28040 : Forces 13 101 9 [1,4,0,8,7,0,0,2,0,6,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step60169 : Forces 13 101 10 [1,4,0,0,7,8,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112680 : Forces 13 101 11 [1,4,9,0,7,8,0,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112681 : Forces 13 101 11 [1,4,9,10,7,8,0,2,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112682 : Forces 13 101 11 [1,4,9,0,7,8,10,2,0,6,0,3] [] Required := by
  refine priced 9996 [(526,p 0x19316a326250312714930949488e41862083102),(1053,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step112683 : Forces 13 101 11 [1,4,9,0,7,8,0,2,10,6,0,3] [] Required := by
  refine priced 10000 [(48,p 0x19316a18b48c5a0b94730939489041862083102),(104,p 0x19316a18b48c5a0b94730939478e41862083102),(48,p 0x19316a18b48c5a0b94730839478e41862083102),(19,p 0x19316a18b48c5a0b90730839478e41852082902),(200,p 0x19316a18b48c5a0b90730839468c41852082902),(200,p 0x19316a18b48c5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0890730739468a41852082902),(57,p 0x19316a18b48b5a0890730739458a41842082102),(38,p 0xc98b50c5a4890730739458a41842082102),(19,p 0x3262d444839858a41842082102),(915,p 0xc98b5111ce6122106)] ?_
  decide +kernel

theorem step112684 : Forces 13 101 11 [1,4,9,0,7,8,0,2,0,6,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60170 : Forces 13 101 10 [1,4,9,0,7,8,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112681⟩, True.intro⟩, True.intro⟩, step112682⟩, True.intro⟩, step112683⟩, True.intro⟩, step112684⟩, True.intro⟩
  decide +kernel

theorem step60171 : Forces 13 101 10 [1,4,0,9,7,8,0,2,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60172 : Forces 13 101 10 [1,4,0,0,7,8,9,2,0,6,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60173 : Forces 13 101 10 [1,4,0,0,7,8,0,2,9,6,0,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step60174 : Forces 13 101 10 [1,4,0,0,7,8,0,2,0,6,9,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step28041 : Forces 13 101 9 [1,4,0,0,7,8,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60170⟩, step60171⟩, True.intro⟩, True.intro⟩, step60172⟩, True.intro⟩, step60173⟩, True.intro⟩, step60174⟩, True.intro⟩
  decide +kernel

theorem step60175 : Forces 13 101 10 [1,4,0,0,7,0,8,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180236 : Forces 13 101 12 [1,4,9,0,7,0,8,2,0,6,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step180237 : Forces 13 101 12 [1,4,9,11,7,0,8,2,0,6,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d464a4a0524e4483143988),(294,p 0x3262d454a4a0524e4483143988),(589,p 0x19316a2a5250292722398a)] ?_
  decide +kernel

theorem step180238 : Forces 13 101 12 [1,4,9,0,7,11,8,2,0,6,0,3] [] Required := by
  refine priced 25 [(4,p 0x64c5a8a94940949c58a41842082102),(1,p 0x64c5a8a94940949c2108)] ?_
  decide +kernel

theorem step180239 : Forces 13 101 12 [1,4,9,0,7,0,8,2,11,6,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step180240 : Forces 13 101 12 [1,4,9,0,7,0,8,2,0,6,11,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step112685 : Forces 13 101 11 [1,4,9,0,7,0,8,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step180236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180237⟩, True.intro⟩, step180238⟩, True.intro⟩, True.intro⟩, step180239⟩, True.intro⟩, step180240⟩, True.intro⟩
  decide +kernel

theorem step60176 : Forces 13 101 10 [1,4,9,0,7,0,8,2,0,6,0,3] [] Required := by
  refine advance 6 8 ?_ step112685
  decide +kernel

theorem step60177 : Forces 13 101 10 [1,4,0,9,7,0,8,2,0,6,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60178 : Forces 13 101 10 [1,4,0,0,7,9,8,2,0,6,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60179 : Forces 13 101 10 [1,4,0,0,7,0,8,2,9,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180241 : Forces 13 101 12 [1,4,0,0,7,0,8,2,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180242 : Forces 13 101 12 [1,4,11,0,7,0,8,2,0,6,9,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step180243 : Forces 13 101 12 [1,4,0,11,7,0,8,2,0,6,9,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step180244 : Forces 13 101 12 [1,4,0,0,7,11,8,2,0,6,9,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step180245 : Forces 13 101 12 [1,4,0,0,7,0,8,2,11,6,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step112686 : Forces 13 101 11 [1,4,0,0,7,0,8,2,0,6,9,3] [] Required := by
  refine splitGap ?_ step180241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180242⟩, step180243⟩, True.intro⟩, step180244⟩, True.intro⟩, True.intro⟩, step180245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60180 : Forces 13 101 10 [1,4,0,0,7,0,8,2,0,6,9,3] [] Required := by
  refine advance 6 8 ?_ step112686
  decide +kernel

theorem step28042 : Forces 13 101 9 [1,4,0,0,7,0,8,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60176⟩, step60177⟩, True.intro⟩, step60178⟩, True.intro⟩, True.intro⟩, step60179⟩, True.intro⟩, step60180⟩, True.intro⟩
  decide +kernel

theorem step28043 : Forces 13 101 9 [1,4,0,0,7,0,0,2,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60181 : Forces 13 101 10 [1,4,0,0,7,0,0,2,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60182 : Forces 13 101 10 [1,4,9,0,7,0,0,2,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step112687 : Forces 13 101 11 [1,4,0,9,7,0,0,2,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step112688 : Forces 13 101 11 [1,4,10,9,7,0,0,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112689 : Forces 13 101 11 [1,4,0,9,7,10,0,2,0,6,8,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step357722 : Forces 13 101 14 [1,4,0,9,7,0,10,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357723 : Forces 13 101 14 [1,4,13,9,7,0,10,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433875 : Forces 13 101 16 [1,4,0,9,7,13,10,2,0,6,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433876 : Forces 13 101 16 [1,4,15,9,7,13,10,2,0,6,8,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step433877 : Forces 13 101 16 [1,4,0,9,7,13,10,2,15,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408234 : Forces 13 101 15 [1,4,0,9,7,13,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step433875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357724 : Forces 13 101 14 [1,4,0,9,7,13,10,2,0,6,8,3] [] Required := by
  refine advance 9 11 ?_ step408234
  decide +kernel

theorem step357725 : Forces 13 101 14 [1,4,0,9,7,0,10,2,13,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268195 : Forces 13 101 13 [1,4,0,9,7,0,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357723⟩, True.intro⟩, True.intro⟩, step357724⟩, True.intro⟩, True.intro⟩, step357725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180246 : Forces 13 101 12 [1,4,0,9,7,0,10,2,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step268195
  decide +kernel

theorem step112690 : Forces 13 101 11 [1,4,0,9,7,0,10,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180246
  decide +kernel

theorem step112691 : Forces 13 101 11 [1,4,0,9,7,0,0,2,10,6,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step60183 : Forces 13 101 10 [1,4,0,9,7,0,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step112687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112688⟩, True.intro⟩, True.intro⟩, step112689⟩, step112690⟩, True.intro⟩, step112691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112692 : Forces 13 101 11 [1,4,0,0,7,9,0,2,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112693 : Forces 13 101 11 [1,4,10,0,7,9,0,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112694 : Forces 13 101 11 [1,4,0,10,7,9,0,2,0,6,8,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step357726 : Forces 13 101 14 [1,4,0,0,7,9,10,2,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357727 : Forces 13 101 14 [1,4,13,0,7,9,10,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433878 : Forces 13 101 16 [1,4,0,13,7,9,10,2,0,6,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433879 : Forces 13 101 16 [1,4,15,13,7,9,10,2,0,6,8,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step433880 : Forces 13 101 16 [1,4,0,13,7,9,10,2,15,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408235 : Forces 13 101 15 [1,4,0,13,7,9,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step433878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357728 : Forces 13 101 14 [1,4,0,13,7,9,10,2,0,6,8,3] [] Required := by
  refine advance 9 11 ?_ step408235
  decide +kernel

theorem step357729 : Forces 13 101 14 [1,4,0,0,7,9,10,2,13,6,8,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step268196 : Forces 13 101 13 [1,4,0,0,7,9,10,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step357726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357727⟩, step357728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180247 : Forces 13 101 12 [1,4,0,0,7,9,10,2,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step268196
  decide +kernel

theorem step112695 : Forces 13 101 11 [1,4,0,0,7,9,10,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180247
  decide +kernel

theorem step112696 : Forces 13 101 11 [1,4,0,0,7,9,0,2,10,6,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step60184 : Forces 13 101 10 [1,4,0,0,7,9,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step112692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112693⟩, step112694⟩, True.intro⟩, True.intro⟩, step112695⟩, True.intro⟩, step112696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60185 : Forces 13 101 10 [1,4,0,0,7,0,9,2,0,6,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60186 : Forces 13 101 10 [1,4,0,0,7,0,0,2,9,6,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28044 : Forces 13 101 9 [1,4,0,0,7,0,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step60181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60182⟩, step60183⟩, True.intro⟩, step60184⟩, step60185⟩, True.intro⟩, step60186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12787 : Forces 13 101 8 [1,4,0,0,7,0,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step28038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28039⟩, step28040⟩, True.intro⟩, step28041⟩, step28042⟩, True.intro⟩, step28043⟩, True.intro⟩, step28044⟩, True.intro⟩
  decide +kernel

theorem step28045 : Forces 13 101 9 [1,4,0,0,0,7,0,2,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60187 : Forces 13 101 10 [1,4,8,0,0,7,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60188 : Forces 13 101 10 [1,4,8,9,0,7,0,2,0,6,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step112697 : Forces 13 101 11 [1,4,8,0,9,7,0,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112698 : Forces 13 101 11 [1,4,8,10,9,7,0,2,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112699 : Forces 13 101 11 [1,4,8,0,9,7,10,2,0,6,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step112700 : Forces 13 101 11 [1,4,8,0,9,7,0,2,10,6,0,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step112701 : Forces 13 101 11 [1,4,8,0,9,7,0,2,0,6,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step60189 : Forces 13 101 10 [1,4,8,0,9,7,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112698⟩, True.intro⟩, True.intro⟩, step112699⟩, True.intro⟩, step112700⟩, True.intro⟩, step112701⟩, True.intro⟩
  decide +kernel

theorem step60190 : Forces 13 101 10 [1,4,8,0,0,7,9,2,0,6,0,3] [] Required := by
  refine priced 5 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step60191 : Forces 13 101 10 [1,4,8,0,0,7,0,2,9,6,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step60192 : Forces 13 101 10 [1,4,8,0,0,7,0,2,0,6,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28046 : Forces 13 101 9 [1,4,8,0,0,7,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60188⟩, step60189⟩, True.intro⟩, step60190⟩, True.intro⟩, step60191⟩, True.intro⟩, step60192⟩, True.intro⟩
  decide +kernel

theorem step60193 : Forces 13 101 10 [1,4,0,8,0,7,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60194 : Forces 13 101 10 [1,4,9,8,0,7,0,2,0,6,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60195 : Forces 13 101 10 [1,4,0,8,9,7,0,2,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step112702 : Forces 13 101 11 [1,4,0,8,0,7,9,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step112703 : Forces 13 101 11 [1,4,10,8,0,7,9,2,0,6,0,3] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step112704 : Forces 13 101 11 [1,4,0,8,10,7,9,2,0,6,0,3] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step112705 : Forces 13 101 11 [1,4,0,8,0,7,9,2,10,6,0,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step112706 : Forces 13 101 11 [1,4,0,8,0,7,9,2,0,6,10,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step60196 : Forces 13 101 10 [1,4,0,8,0,7,9,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112703⟩, True.intro⟩, step112704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112705⟩, True.intro⟩, step112706⟩, True.intro⟩
  decide +kernel

theorem step60197 : Forces 13 101 10 [1,4,0,8,0,7,0,2,9,6,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step112707 : Forces 13 101 11 [1,4,0,8,0,7,0,2,0,6,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112708 : Forces 13 101 11 [1,4,10,8,0,7,0,2,0,6,9,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step112709 : Forces 13 101 11 [1,4,0,8,10,7,0,2,0,6,9,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step112710 : Forces 13 101 11 [1,4,0,8,0,7,10,2,0,6,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112711 : Forces 13 101 11 [1,4,0,8,0,7,0,2,10,6,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60198 : Forces 13 101 10 [1,4,0,8,0,7,0,2,0,6,9,3] [] Required := by
  refine splitGap ?_ step112707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112708⟩, True.intro⟩, step112709⟩, True.intro⟩, step112710⟩, True.intro⟩, step112711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28047 : Forces 13 101 9 [1,4,0,8,0,7,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60194⟩, True.intro⟩, step60195⟩, True.intro⟩, step60196⟩, True.intro⟩, step60197⟩, True.intro⟩, step60198⟩, True.intro⟩
  decide +kernel

theorem step60199 : Forces 13 101 10 [1,4,0,0,8,7,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112712 : Forces 13 101 11 [1,4,9,0,8,7,0,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112713 : Forces 13 101 11 [1,4,9,10,8,7,0,2,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112714 : Forces 13 101 11 [1,4,9,0,8,7,10,2,0,6,0,3] [] Required := by
  refine priced 9996 [(526,p 0x19316a326250312714930949488e41862083102),(1053,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step112715 : Forces 13 101 11 [1,4,9,0,8,7,0,2,10,6,0,3] [] Required := by
  refine priced 10000 [(48,p 0x19316a18b48c5a0b94730939489041862083102),(104,p 0x19316a18b48c5a0b94730939478e41862083102),(48,p 0x19316a18b48c5a0b94730839478e41862083102),(19,p 0x19316a18b48c5a0b90730839478e41852082902),(200,p 0x19316a18b48c5a0b90730839468c41852082902),(200,p 0x19316a18b48c5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0a90730839468c41852082902),(19,p 0x19316a18b48b5a0890730739468a41852082902),(57,p 0x19316a18b48b5a0890730739458a41842082102),(38,p 0xc98b50c5a4890730739458a41842082102),(19,p 0x3262d444839858a41842082102),(915,p 0xc98b5111ce6122106)] ?_
  decide +kernel

theorem step112716 : Forces 13 101 11 [1,4,9,0,8,7,0,2,0,6,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60200 : Forces 13 101 10 [1,4,9,0,8,7,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112713⟩, True.intro⟩, True.intro⟩, step112714⟩, True.intro⟩, step112715⟩, True.intro⟩, step112716⟩, True.intro⟩
  decide +kernel

theorem step60201 : Forces 13 101 10 [1,4,0,9,8,7,0,2,0,6,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60202 : Forces 13 101 10 [1,4,0,0,8,7,9,2,0,6,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60203 : Forces 13 101 10 [1,4,0,0,8,7,0,2,9,6,0,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step60204 : Forces 13 101 10 [1,4,0,0,8,7,0,2,0,6,9,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step28048 : Forces 13 101 9 [1,4,0,0,8,7,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60200⟩, step60201⟩, True.intro⟩, True.intro⟩, step60202⟩, True.intro⟩, step60203⟩, True.intro⟩, step60204⟩, True.intro⟩
  decide +kernel

theorem step60205 : Forces 13 101 10 [1,4,0,0,0,7,8,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step60206 : Forces 13 101 10 [1,4,9,0,0,7,8,2,0,6,0,3] [] Required := by
  refine priced 5 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step60207 : Forces 13 101 10 [1,4,0,9,0,7,8,2,0,6,0,3] [] Required := by
  refine priced 10002 [(357,p 0x3262d464c4a05a4e292622414834518828c2),(833,p 0x19316a2a5250252722314824418820c2),(239,p 0x19316a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step60208 : Forces 13 101 10 [1,4,0,0,9,7,8,2,0,6,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60209 : Forces 13 101 10 [1,4,0,0,0,7,8,2,9,6,0,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step60210 : Forces 13 101 10 [1,4,0,0,0,7,8,2,0,6,9,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step28049 : Forces 13 101 9 [1,4,0,0,0,7,8,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60206⟩, step60207⟩, step60208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60209⟩, True.intro⟩, step60210⟩, True.intro⟩
  decide +kernel

theorem step28050 : Forces 13 101 9 [1,4,0,0,0,7,0,2,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60211 : Forces 13 101 10 [1,4,0,0,0,7,0,2,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60212 : Forces 13 101 10 [1,4,9,0,0,7,0,2,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step112717 : Forces 13 101 11 [1,4,0,9,0,7,0,2,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112718 : Forces 13 101 11 [1,4,10,9,0,7,0,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112719 : Forces 13 101 11 [1,4,0,9,10,7,0,2,0,6,8,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step112720 : Forces 13 101 11 [1,4,0,9,0,7,10,2,0,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step112721 : Forces 13 101 11 [1,4,0,9,0,7,0,2,10,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60213 : Forces 13 101 10 [1,4,0,9,0,7,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step112717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112718⟩, True.intro⟩, step112719⟩, True.intro⟩, step112720⟩, True.intro⟩, step112721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112722 : Forces 13 101 11 [1,4,0,0,9,7,0,2,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112723 : Forces 13 101 11 [1,4,10,0,9,7,0,2,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step268197 : Forces 13 101 13 [1,4,0,10,9,7,0,2,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268198 : Forces 13 101 13 [1,4,12,10,9,7,0,2,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step268199 : Forces 13 101 13 [1,4,0,10,9,7,12,2,0,6,8,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268200 : Forces 13 101 13 [1,4,0,10,9,7,0,2,12,6,8,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180248 : Forces 13 101 12 [1,4,0,10,9,7,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step268197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268199⟩, True.intro⟩, step268200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112724 : Forces 13 101 11 [1,4,0,10,9,7,0,2,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step180248
  decide +kernel

theorem step112725 : Forces 13 101 11 [1,4,0,0,9,7,10,2,0,6,8,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step112726 : Forces 13 101 11 [1,4,0,0,9,7,0,2,10,6,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step60214 : Forces 13 101 10 [1,4,0,0,9,7,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step112722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112723⟩, step112724⟩, True.intro⟩, True.intro⟩, step112725⟩, True.intro⟩, step112726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60215 : Forces 13 101 10 [1,4,0,0,0,7,9,2,0,6,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60216 : Forces 13 101 10 [1,4,0,0,0,7,0,2,9,6,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28051 : Forces 13 101 9 [1,4,0,0,0,7,0,2,0,6,8,3] [] Required := by
  refine splitGap ?_ step60211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60212⟩, step60213⟩, step60214⟩, True.intro⟩, step60215⟩, True.intro⟩, step60216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12788 : Forces 13 101 8 [1,4,0,0,0,7,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step28045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28046⟩, step28047⟩, step28048⟩, True.intro⟩, step28049⟩, True.intro⟩, step28050⟩, True.intro⟩, step28051⟩, True.intro⟩
  decide +kernel

end Pure13L101
