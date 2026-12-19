import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46640 : Forces 13 101 9 [3,1,0,0,0,0,5,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step46641 : Forces 13 101 9 [3,1,8,0,0,0,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step95689 : Forces 13 101 10 [3,1,0,8,0,0,5,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95690 : Forces 13 101 10 [3,1,9,8,0,0,5,7,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step160174 : Forces 13 101 11 [3,1,0,8,9,0,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step160175 : Forces 13 101 11 [3,1,10,8,9,0,5,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step160176 : Forces 13 101 11 [3,1,0,8,9,10,5,7,0,6,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160177 : Forces 13 101 11 [3,1,0,8,9,0,5,7,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step160178 : Forces 13 101 11 [3,1,0,8,9,0,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95691 : Forces 13 101 10 [3,1,0,8,9,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step160174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160175⟩, True.intro⟩, True.intro⟩, step160176⟩, True.intro⟩, True.intro⟩, step160177⟩, True.intro⟩, step160178⟩, True.intro⟩
  decide +kernel

theorem step160179 : Forces 13 101 11 [3,1,0,8,0,9,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160180 : Forces 13 101 11 [3,1,10,8,0,9,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step160181 : Forces 13 101 11 [3,1,0,8,10,9,5,7,0,6,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160182 : Forces 13 101 11 [3,1,0,8,0,9,5,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160183 : Forces 13 101 11 [3,1,0,8,0,9,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95692 : Forces 13 101 10 [3,1,0,8,0,9,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step160179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160180⟩, True.intro⟩, step160181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160182⟩, True.intro⟩, step160183⟩, True.intro⟩
  decide +kernel

theorem step95693 : Forces 13 101 10 [3,1,0,8,0,0,5,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step160184 : Forces 13 101 11 [3,1,0,8,0,0,5,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160185 : Forces 13 101 11 [3,1,10,8,0,0,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399362 : Forces 13 101 14 [3,1,0,8,10,0,5,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399363 : Forces 13 101 14 [3,1,13,8,10,0,5,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399364 : Forces 13 101 14 [3,1,0,8,10,13,5,7,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step399365 : Forces 13 101 14 [3,1,0,8,10,0,5,7,13,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step340523 : Forces 13 101 13 [3,1,0,8,10,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step399362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399363⟩, True.intro⟩, True.intro⟩, step399364⟩, True.intro⟩, True.intro⟩, step399365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244477 : Forces 13 101 12 [3,1,0,8,10,0,5,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step340523
  decide +kernel

theorem step160186 : Forces 13 101 11 [3,1,0,8,10,0,5,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step244477
  decide +kernel

theorem step160187 : Forces 13 101 11 [3,1,0,8,0,10,5,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step160188 : Forces 13 101 11 [3,1,0,8,0,0,5,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95694 : Forces 13 101 10 [3,1,0,8,0,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step160184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160185⟩, True.intro⟩, step160186⟩, step160187⟩, True.intro⟩, True.intro⟩, step160188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46642 : Forces 13 101 9 [3,1,0,8,0,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step95689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95690⟩, True.intro⟩, step95691⟩, step95692⟩, True.intro⟩, True.intro⟩, step95693⟩, True.intro⟩, step95694⟩, True.intro⟩
  decide +kernel

theorem step95695 : Forces 13 101 10 [3,1,0,0,8,0,5,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95696 : Forces 13 101 10 [3,1,9,0,8,0,5,7,0,6,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d464a4a0524e44831468a41852082902),(228,p 0x3262d464a4a0524e44831458a41852082102),(1136,p 0x3262d454a4a04a4e44731458841842082102),(682,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step160189 : Forces 13 101 11 [3,1,0,9,8,0,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step160190 : Forces 13 101 11 [3,1,10,9,8,0,5,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step160191 : Forces 13 101 11 [3,1,0,9,8,10,5,7,0,6,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160192 : Forces 13 101 11 [3,1,0,9,8,0,5,7,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step160193 : Forces 13 101 11 [3,1,0,9,8,0,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95697 : Forces 13 101 10 [3,1,0,9,8,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step160189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160190⟩, True.intro⟩, True.intro⟩, step160191⟩, True.intro⟩, True.intro⟩, step160192⟩, True.intro⟩, step160193⟩, True.intro⟩
  decide +kernel

theorem step95698 : Forces 13 101 10 [3,1,0,0,8,9,5,7,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step95699 : Forces 13 101 10 [3,1,0,0,8,0,5,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step160194 : Forces 13 101 11 [3,1,0,0,8,0,5,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160195 : Forces 13 101 11 [3,1,10,0,8,0,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399366 : Forces 13 101 14 [3,1,0,10,8,0,5,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399367 : Forces 13 101 14 [3,1,13,10,8,0,5,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399368 : Forces 13 101 14 [3,1,0,10,8,13,5,7,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step399369 : Forces 13 101 14 [3,1,0,10,8,0,5,7,13,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step340524 : Forces 13 101 13 [3,1,0,10,8,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step399366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399367⟩, True.intro⟩, True.intro⟩, step399368⟩, True.intro⟩, True.intro⟩, step399369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244478 : Forces 13 101 12 [3,1,0,10,8,0,5,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step340524
  decide +kernel

theorem step160196 : Forces 13 101 11 [3,1,0,10,8,0,5,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step244478
  decide +kernel

theorem step160197 : Forces 13 101 11 [3,1,0,0,8,10,5,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step160198 : Forces 13 101 11 [3,1,0,0,8,0,5,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95700 : Forces 13 101 10 [3,1,0,0,8,0,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step160194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160195⟩, step160196⟩, True.intro⟩, step160197⟩, True.intro⟩, True.intro⟩, step160198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46643 : Forces 13 101 9 [3,1,0,0,8,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step95695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95696⟩, step95697⟩, True.intro⟩, step95698⟩, True.intro⟩, True.intro⟩, step95699⟩, True.intro⟩, step95700⟩, True.intro⟩
  decide +kernel

theorem step95701 : Forces 13 101 10 [3,1,0,0,0,8,5,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95702 : Forces 13 101 10 [3,1,9,0,0,8,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step160199 : Forces 13 101 11 [3,1,0,9,0,8,5,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160200 : Forces 13 101 11 [3,1,10,9,0,8,5,7,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step160201 : Forces 13 101 11 [3,1,0,9,10,8,5,7,0,6,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160202 : Forces 13 101 11 [3,1,0,9,0,8,5,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160203 : Forces 13 101 11 [3,1,0,9,0,8,5,7,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95703 : Forces 13 101 10 [3,1,0,9,0,8,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step160199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160200⟩, True.intro⟩, step160201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160202⟩, True.intro⟩, step160203⟩, True.intro⟩
  decide +kernel

theorem step95704 : Forces 13 101 10 [3,1,0,0,9,8,5,7,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95705 : Forces 13 101 10 [3,1,0,0,0,8,5,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step160204 : Forces 13 101 11 [3,1,0,0,0,8,5,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step160205 : Forces 13 101 11 [3,1,10,0,0,8,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step430372 : Forces 13 101 15 [3,1,0,10,0,8,5,7,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430373 : Forces 13 101 15 [3,1,14,10,0,8,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step449024 : Forces 13 101 17 [3,1,0,10,14,8,5,7,0,6,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449025 : Forces 13 101 17 [3,1,16,10,14,8,5,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449026 : Forces 13 101 17 [3,1,0,10,14,8,5,7,16,6,9,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step443683 : Forces 13 101 16 [3,1,0,10,14,8,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step449024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430374 : Forces 13 101 15 [3,1,0,10,14,8,5,7,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step443683
  decide +kernel

theorem step430375 : Forces 13 101 15 [3,1,0,10,0,8,5,7,14,6,9,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step399370 : Forces 13 101 14 [3,1,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step430372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430373⟩, True.intro⟩, step430374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340525 : Forces 13 101 13 [3,1,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine advance 5 7 ?_ step399370
  decide +kernel

theorem step244479 : Forces 13 101 12 [3,1,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step340525
  decide +kernel

theorem step160206 : Forces 13 101 11 [3,1,0,10,0,8,5,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step244479
  decide +kernel

theorem step160207 : Forces 13 101 11 [3,1,0,0,10,8,5,7,0,6,9,2] [] Required := by
  refine priced 9999 [(256,p 0x326250292714930f24418820c2),(1282,p 0xa92940b1c318818c2),(1539,p 0x1494891c318818c2),(4102,p 0x2108)] ?_
  decide +kernel

theorem step160208 : Forces 13 101 11 [3,1,0,0,0,8,5,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95706 : Forces 13 101 10 [3,1,0,0,0,8,5,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step160204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160205⟩, step160206⟩, step160207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46644 : Forces 13 101 9 [3,1,0,0,0,8,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step95701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95702⟩, step95703⟩, step95704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95705⟩, True.intro⟩, step95706⟩, True.intro⟩
  decide +kernel

theorem step46645 : Forces 13 101 9 [3,1,0,0,0,0,5,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step95707 : Forces 13 101 10 [3,1,0,0,0,0,5,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step95708 : Forces 13 101 10 [3,1,9,0,0,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step244480 : Forces 13 101 12 [3,1,0,9,0,0,5,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244481 : Forces 13 101 12 [3,1,11,9,0,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399371 : Forces 13 101 14 [3,1,0,9,11,0,5,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399372 : Forces 13 101 14 [3,1,13,9,11,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443684 : Forces 13 101 16 [3,1,0,9,11,13,5,7,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443685 : Forces 13 101 16 [3,1,15,9,11,13,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443686 : Forces 13 101 16 [3,1,0,9,11,13,5,7,15,6,8,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step430376 : Forces 13 101 15 [3,1,0,9,11,13,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step443684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399373 : Forces 13 101 14 [3,1,0,9,11,13,5,7,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step430376
  decide +kernel

theorem step399374 : Forces 13 101 14 [3,1,0,9,11,0,5,7,13,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step340526 : Forces 13 101 13 [3,1,0,9,11,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step399371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399372⟩, True.intro⟩, True.intro⟩, step399373⟩, True.intro⟩, True.intro⟩, step399374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244482 : Forces 13 101 12 [3,1,0,9,11,0,5,7,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step340526
  decide +kernel

theorem step244483 : Forces 13 101 12 [3,1,0,9,0,11,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step244484 : Forces 13 101 12 [3,1,0,9,0,0,5,7,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160209 : Forces 13 101 11 [3,1,0,9,0,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step244480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244481⟩, True.intro⟩, step244482⟩, step244483⟩, True.intro⟩, True.intro⟩, step244484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95709 : Forces 13 101 10 [3,1,0,9,0,0,5,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160209
  decide +kernel

theorem step244485 : Forces 13 101 12 [3,1,0,0,9,0,5,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244486 : Forces 13 101 12 [3,1,11,0,9,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399375 : Forces 13 101 14 [3,1,0,11,9,0,5,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399376 : Forces 13 101 14 [3,1,13,11,9,0,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443687 : Forces 13 101 16 [3,1,0,11,9,13,5,7,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443688 : Forces 13 101 16 [3,1,15,11,9,13,5,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443689 : Forces 13 101 16 [3,1,0,11,9,13,5,7,15,6,8,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step430377 : Forces 13 101 15 [3,1,0,11,9,13,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step443687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399377 : Forces 13 101 14 [3,1,0,11,9,13,5,7,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step430377
  decide +kernel

theorem step399378 : Forces 13 101 14 [3,1,0,11,9,0,5,7,13,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step340527 : Forces 13 101 13 [3,1,0,11,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step399375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399376⟩, True.intro⟩, True.intro⟩, step399377⟩, True.intro⟩, True.intro⟩, step399378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244487 : Forces 13 101 12 [3,1,0,11,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step340527
  decide +kernel

theorem step244488 : Forces 13 101 12 [3,1,0,0,9,11,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step244489 : Forces 13 101 12 [3,1,0,0,9,0,5,7,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160210 : Forces 13 101 11 [3,1,0,0,9,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step244485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244486⟩, step244487⟩, True.intro⟩, step244488⟩, True.intro⟩, True.intro⟩, step244489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95710 : Forces 13 101 10 [3,1,0,0,9,0,5,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160210
  decide +kernel

theorem step95711 : Forces 13 101 10 [3,1,0,0,0,9,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step95712 : Forces 13 101 10 [3,1,0,0,0,0,5,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step46646 : Forces 13 101 9 [3,1,0,0,0,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step95707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95708⟩, step95709⟩, step95710⟩, step95711⟩, True.intro⟩, True.intro⟩, step95712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20392 : Forces 13 101 8 [3,1,0,0,0,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step46640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46641⟩, step46642⟩, step46643⟩, step46644⟩, True.intro⟩, True.intro⟩, step46645⟩, True.intro⟩, step46646⟩, True.intro⟩
  decide +kernel

theorem step46647 : Forces 13 101 9 [3,1,0,0,0,0,5,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step46648 : Forces 13 101 9 [3,1,8,0,0,0,5,0,7,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c89e58a41852082102),(834,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step46649 : Forces 13 101 9 [3,1,0,8,0,0,5,0,7,6,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step95713 : Forces 13 101 10 [3,1,0,0,8,0,5,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95714 : Forces 13 101 10 [3,1,9,0,8,0,5,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step95715 : Forces 13 101 10 [3,1,0,9,8,0,5,0,7,6,0,2] [] Required := by
  refine priced 10003 [(476,p 0x3262d431692a520e44731439882c518828c2),(953,p 0x3262d431692a520e447314398824418820c2)] ?_
  decide +kernel

theorem step160211 : Forces 13 101 11 [3,1,0,0,8,9,5,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step160212 : Forces 13 101 11 [3,1,10,0,8,9,5,0,7,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step160213 : Forces 13 101 11 [3,1,0,10,8,9,5,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step160214 : Forces 13 101 11 [3,1,0,0,8,9,5,10,7,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step160215 : Forces 13 101 11 [3,1,0,0,8,9,5,0,7,6,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step95716 : Forces 13 101 10 [3,1,0,0,8,9,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step160211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160212⟩, step160213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160214⟩, True.intro⟩, True.intro⟩, step160215⟩, True.intro⟩
  decide +kernel

theorem step95717 : Forces 13 101 10 [3,1,0,0,8,0,5,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step95718 : Forces 13 101 10 [3,1,0,0,8,0,5,0,7,6,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step46650 : Forces 13 101 9 [3,1,0,0,8,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step95713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95714⟩, step95715⟩, True.intro⟩, step95716⟩, True.intro⟩, step95717⟩, True.intro⟩, True.intro⟩, step95718⟩, True.intro⟩
  decide +kernel

theorem step46651 : Forces 13 101 9 [3,1,0,0,0,8,5,0,7,6,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step46652 : Forces 13 101 9 [3,1,0,0,0,0,5,8,7,6,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step46653 : Forces 13 101 9 [3,1,0,0,0,0,5,0,7,6,8,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20393 : Forces 13 101 8 [3,1,0,0,0,0,5,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step46647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46648⟩, step46649⟩, step46650⟩, step46651⟩, True.intro⟩, step46652⟩, True.intro⟩, True.intro⟩, step46653⟩, True.intro⟩
  decide +kernel

theorem step46654 : Forces 13 101 9 [3,1,0,0,0,0,5,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step46655 : Forces 13 101 9 [3,1,8,0,0,0,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160216 : Forces 13 101 11 [3,1,0,8,0,0,5,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step160217 : Forces 13 101 11 [3,1,10,8,0,0,5,0,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x3299283913c52902946),(1,p 0x2a99283913c52902946)] ?_
  decide +kernel

theorem step244490 : Forces 13 101 12 [3,1,0,8,10,0,5,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244491 : Forces 13 101 12 [3,1,11,8,10,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340528 : Forces 13 101 13 [3,1,0,8,10,11,5,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step340529 : Forces 13 101 13 [3,1,12,8,10,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430378 : Forces 13 101 15 [3,1,0,8,10,11,5,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430379 : Forces 13 101 15 [3,1,14,8,10,11,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430380 : Forces 13 101 15 [3,1,0,8,10,11,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step399379 : Forces 13 101 14 [3,1,0,8,10,11,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step430378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340530 : Forces 13 101 13 [3,1,0,8,10,11,5,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step399379
  decide +kernel

theorem step340531 : Forces 13 101 13 [3,1,0,8,10,11,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step244492 : Forces 13 101 12 [3,1,0,8,10,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step340528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340530⟩, step340531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340532 : Forces 13 101 13 [3,1,0,8,10,0,5,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340533 : Forces 13 101 13 [3,1,12,8,10,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430381 : Forces 13 101 15 [3,1,0,8,10,12,5,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430382 : Forces 13 101 15 [3,1,14,8,10,12,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430383 : Forces 13 101 15 [3,1,0,8,10,12,5,11,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step399380 : Forces 13 101 14 [3,1,0,8,10,12,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step430381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340534 : Forces 13 101 13 [3,1,0,8,10,12,5,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step399380
  decide +kernel

theorem step340535 : Forces 13 101 13 [3,1,0,8,10,0,5,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step244493 : Forces 13 101 12 [3,1,0,8,10,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step340532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340533⟩, True.intro⟩, True.intro⟩, step340534⟩, True.intro⟩, True.intro⟩, step340535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340536 : Forces 13 101 13 [3,1,0,8,10,0,5,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340537 : Forces 13 101 13 [3,1,12,8,10,0,5,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340538 : Forces 13 101 13 [3,1,0,8,10,12,5,0,11,6,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step340539 : Forces 13 101 13 [3,1,0,8,10,0,5,12,11,6,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244494 : Forces 13 101 12 [3,1,0,8,10,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step340536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340537⟩, True.intro⟩, True.intro⟩, step340538⟩, True.intro⟩, step340539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160218 : Forces 13 101 11 [3,1,0,8,10,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step244490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244491⟩, True.intro⟩, True.intro⟩, step244492⟩, True.intro⟩, step244493⟩, step244494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160219 : Forces 13 101 11 [3,1,0,8,0,10,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step160220 : Forces 13 101 11 [3,1,0,8,0,0,5,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step244495 : Forces 13 101 12 [3,1,0,8,0,0,5,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244496 : Forces 13 101 12 [3,1,11,8,0,0,5,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340540 : Forces 13 101 13 [3,1,0,8,11,0,5,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340541 : Forces 13 101 13 [3,1,12,8,11,0,5,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340542 : Forces 13 101 13 [3,1,0,8,11,12,5,0,10,6,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step340543 : Forces 13 101 13 [3,1,0,8,11,0,5,12,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step244497 : Forces 13 101 12 [3,1,0,8,11,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step340540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340541⟩, True.intro⟩, True.intro⟩, step340542⟩, True.intro⟩, step340543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244498 : Forces 13 101 12 [3,1,0,8,0,11,5,0,10,6,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step244499 : Forces 13 101 12 [3,1,0,8,0,0,5,11,10,6,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step160221 : Forces 13 101 11 [3,1,0,8,0,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step244495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244496⟩, True.intro⟩, step244497⟩, step244498⟩, True.intro⟩, step244499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95719 : Forces 13 101 10 [3,1,0,8,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step160216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160217⟩, True.intro⟩, step160218⟩, step160219⟩, True.intro⟩, step160220⟩, step160221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46656 : Forces 13 101 9 [3,1,0,8,0,0,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step95719
  decide +kernel

theorem step160222 : Forces 13 101 11 [3,1,0,0,8,0,5,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step160223 : Forces 13 101 11 [3,1,10,0,8,0,5,0,0,6,7,2] [] Required := by
  refine priced 8 [(1,p 0xaa2420e3c731458841842082102),(3,p 0x2a89083863182108)] ?_
  decide +kernel

theorem step244500 : Forces 13 101 12 [3,1,0,10,8,0,5,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244501 : Forces 13 101 12 [3,1,11,10,8,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340544 : Forces 13 101 13 [3,1,0,10,8,11,5,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step340545 : Forces 13 101 13 [3,1,12,10,8,11,5,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430384 : Forces 13 101 15 [3,1,0,10,8,11,5,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430385 : Forces 13 101 15 [3,1,14,10,8,11,5,12,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430386 : Forces 13 101 15 [3,1,0,10,8,11,5,12,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step399381 : Forces 13 101 14 [3,1,0,10,8,11,5,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step430384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340546 : Forces 13 101 13 [3,1,0,10,8,11,5,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step399381
  decide +kernel

theorem step340547 : Forces 13 101 13 [3,1,0,10,8,11,5,0,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step244502 : Forces 13 101 12 [3,1,0,10,8,11,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step340544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340546⟩, step340547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340548 : Forces 13 101 13 [3,1,0,10,8,0,5,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340549 : Forces 13 101 13 [3,1,12,10,8,0,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430387 : Forces 13 101 15 [3,1,0,10,8,12,5,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430388 : Forces 13 101 15 [3,1,14,10,8,12,5,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430389 : Forces 13 101 15 [3,1,0,10,8,12,5,11,14,6,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step399382 : Forces 13 101 14 [3,1,0,10,8,12,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step430387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340550 : Forces 13 101 13 [3,1,0,10,8,12,5,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step399382
  decide +kernel

theorem step340551 : Forces 13 101 13 [3,1,0,10,8,0,5,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step244503 : Forces 13 101 12 [3,1,0,10,8,0,5,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step340548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340549⟩, True.intro⟩, True.intro⟩, step340550⟩, True.intro⟩, True.intro⟩, step340551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340552 : Forces 13 101 13 [3,1,0,10,8,0,5,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340553 : Forces 13 101 13 [3,1,12,10,8,0,5,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340554 : Forces 13 101 13 [3,1,0,10,8,12,5,0,11,6,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step340555 : Forces 13 101 13 [3,1,0,10,8,0,5,12,11,6,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244504 : Forces 13 101 12 [3,1,0,10,8,0,5,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step340552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340553⟩, True.intro⟩, True.intro⟩, step340554⟩, True.intro⟩, step340555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160224 : Forces 13 101 11 [3,1,0,10,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step244500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244501⟩, True.intro⟩, True.intro⟩, step244502⟩, True.intro⟩, step244503⟩, step244504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160225 : Forces 13 101 11 [3,1,0,0,8,10,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step160226 : Forces 13 101 11 [3,1,0,0,8,0,5,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step244505 : Forces 13 101 12 [3,1,0,0,8,0,5,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244506 : Forces 13 101 12 [3,1,11,0,8,0,5,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340556 : Forces 13 101 13 [3,1,0,11,8,0,5,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340557 : Forces 13 101 13 [3,1,12,11,8,0,5,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340558 : Forces 13 101 13 [3,1,0,11,8,12,5,0,10,6,7,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step340559 : Forces 13 101 13 [3,1,0,11,8,0,5,12,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step244507 : Forces 13 101 12 [3,1,0,11,8,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step340556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340557⟩, True.intro⟩, True.intro⟩, step340558⟩, True.intro⟩, step340559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244508 : Forces 13 101 12 [3,1,0,0,8,11,5,0,10,6,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step244509 : Forces 13 101 12 [3,1,0,0,8,0,5,11,10,6,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step160227 : Forces 13 101 11 [3,1,0,0,8,0,5,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step244505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244506⟩, step244507⟩, True.intro⟩, step244508⟩, True.intro⟩, step244509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95720 : Forces 13 101 10 [3,1,0,0,8,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step160222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160223⟩, step160224⟩, True.intro⟩, step160225⟩, True.intro⟩, step160226⟩, step160227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46657 : Forces 13 101 9 [3,1,0,0,8,0,5,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step95720
  decide +kernel

theorem step46658 : Forces 13 101 9 [3,1,0,0,0,8,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step46659 : Forces 13 101 9 [3,1,0,0,0,0,5,8,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step46660 : Forces 13 101 9 [3,1,0,0,0,0,5,0,8,6,7,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20394 : Forces 13 101 8 [3,1,0,0,0,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step46654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46655⟩, step46656⟩, step46657⟩, step46658⟩, True.intro⟩, step46659⟩, step46660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20395 : Forces 13 101 8 [3,1,0,0,0,0,5,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20396 : Forces 13 101 8 [3,1,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
