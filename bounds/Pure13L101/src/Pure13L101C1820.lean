import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45340 : Forces 13 101 9 [2,1,0,0,7,0,0,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45341 : Forces 13 101 9 [2,1,8,0,7,0,0,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step45342 : Forces 13 101 9 [2,1,0,8,7,0,0,0,0,5,6,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step45343 : Forces 13 101 9 [2,1,0,0,7,8,0,0,0,5,6,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step93563 : Forces 13 101 10 [2,1,0,0,7,0,8,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93564 : Forces 13 101 10 [2,1,9,0,7,0,8,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step333436 : Forces 13 101 13 [2,1,0,9,7,0,8,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333437 : Forces 13 101 13 [2,1,12,9,7,0,8,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396173 : Forces 13 101 14 [2,1,0,9,7,12,8,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396174 : Forces 13 101 14 [2,1,13,9,7,12,8,0,0,5,6,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step429155 : Forces 13 101 15 [2,1,0,9,7,12,8,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429156 : Forces 13 101 15 [2,1,14,9,7,12,8,13,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429157 : Forces 13 101 15 [2,1,0,9,7,12,8,13,14,5,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step396175 : Forces 13 101 14 [2,1,0,9,7,12,8,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step429155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396176 : Forces 13 101 14 [2,1,0,9,7,12,8,0,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step333438 : Forces 13 101 13 [2,1,0,9,7,12,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step396173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396175⟩, step396176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396177 : Forces 13 101 14 [2,1,0,9,7,0,8,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396178 : Forces 13 101 14 [2,1,13,9,7,0,8,12,0,5,6,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step396179 : Forces 13 101 14 [2,1,0,9,7,13,8,12,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step396180 : Forces 13 101 14 [2,1,0,9,7,0,8,12,13,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step333439 : Forces 13 101 13 [2,1,0,9,7,0,8,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step396177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396178⟩, True.intro⟩, True.intro⟩, step396179⟩, True.intro⟩, True.intro⟩, step396180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396181 : Forces 13 101 14 [2,1,0,9,7,0,8,0,12,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step396182 : Forces 13 101 14 [2,1,13,9,7,0,8,0,12,5,6,4] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step429158 : Forces 13 101 15 [2,1,0,9,7,13,8,0,12,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429159 : Forces 13 101 15 [2,1,14,9,7,13,8,0,12,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429160 : Forces 13 101 15 [2,1,0,9,7,13,8,14,12,5,6,4] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step396183 : Forces 13 101 14 [2,1,0,9,7,13,8,0,12,5,6,4] [] Required := by
  refine splitGap ?_ step429158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396184 : Forces 13 101 14 [2,1,0,9,7,0,8,13,12,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step333440 : Forces 13 101 13 [2,1,0,9,7,0,8,0,12,5,6,4] [] Required := by
  refine splitGap ?_ step396181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396182⟩, True.intro⟩, True.intro⟩, step396183⟩, True.intro⟩, step396184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238162 : Forces 13 101 12 [2,1,0,9,7,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step333436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333437⟩, True.intro⟩, True.intro⟩, step333438⟩, True.intro⟩, step333439⟩, step333440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156556 : Forces 13 101 11 [2,1,0,9,7,0,8,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238162
  decide +kernel

theorem step93565 : Forces 13 101 10 [2,1,0,9,7,0,8,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156556
  decide +kernel

theorem step93566 : Forces 13 101 10 [2,1,0,0,7,9,8,0,0,5,6,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step333441 : Forces 13 101 13 [2,1,0,0,7,0,8,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step333442 : Forces 13 101 13 [2,1,12,0,7,0,8,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396185 : Forces 13 101 14 [2,1,0,12,7,0,8,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396186 : Forces 13 101 14 [2,1,13,12,7,0,8,9,0,5,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x1725281e318a),(1666,p 0x29291e318a)] ?_
  decide +kernel

theorem step429161 : Forces 13 101 15 [2,1,0,12,7,13,8,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429162 : Forces 13 101 15 [2,1,14,12,7,13,8,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429163 : Forces 13 101 15 [2,1,0,12,7,13,8,9,14,5,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step396187 : Forces 13 101 14 [2,1,0,12,7,13,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step429161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396188 : Forces 13 101 14 [2,1,0,12,7,0,8,9,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333443 : Forces 13 101 13 [2,1,0,12,7,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step396185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396186⟩, True.intro⟩, True.intro⟩, step396187⟩, True.intro⟩, True.intro⟩, step396188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333444 : Forces 13 101 13 [2,1,0,0,7,12,8,9,0,5,6,4] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2)] ?_
  decide +kernel

theorem step333445 : Forces 13 101 13 [2,1,0,0,7,0,8,9,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step238163 : Forces 13 101 12 [2,1,0,0,7,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step333441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333442⟩, step333443⟩, True.intro⟩, step333444⟩, True.intro⟩, True.intro⟩, step333445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156557 : Forces 13 101 11 [2,1,0,0,7,0,8,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238163
  decide +kernel

theorem step93567 : Forces 13 101 10 [2,1,0,0,7,0,8,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156557
  decide +kernel

theorem step93568 : Forces 13 101 10 [2,1,0,0,7,0,8,0,9,5,6,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45344 : Forces 13 101 9 [2,1,0,0,7,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step93563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93564⟩, step93565⟩, True.intro⟩, step93566⟩, True.intro⟩, step93567⟩, step93568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93569 : Forces 13 101 10 [2,1,0,0,7,0,0,8,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93570 : Forces 13 101 10 [2,1,9,0,7,0,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93571 : Forces 13 101 10 [2,1,0,9,7,0,0,8,0,5,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step333446 : Forces 13 101 13 [2,1,0,0,7,9,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step333447 : Forces 13 101 13 [2,1,12,0,7,9,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396189 : Forces 13 101 14 [2,1,0,12,7,9,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396190 : Forces 13 101 14 [2,1,13,12,7,9,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step429164 : Forces 13 101 15 [2,1,0,12,7,9,13,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429165 : Forces 13 101 15 [2,1,14,12,7,9,13,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429166 : Forces 13 101 15 [2,1,0,12,7,9,13,8,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step396191 : Forces 13 101 14 [2,1,0,12,7,9,13,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step429164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396192 : Forces 13 101 14 [2,1,0,12,7,9,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step333448 : Forces 13 101 13 [2,1,0,12,7,9,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step396189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396191⟩, True.intro⟩, step396192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333449 : Forces 13 101 13 [2,1,0,0,7,9,12,8,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step333450 : Forces 13 101 13 [2,1,0,0,7,9,0,8,12,5,6,4] [] Required := by
  refine priced 9999 [(588,p 0x1520e610728f2c518820c2),(588,p 0x1120e60e728d24418820c2),(589,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step238164 : Forces 13 101 12 [2,1,0,0,7,9,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step333446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333447⟩, step333448⟩, True.intro⟩, True.intro⟩, step333449⟩, True.intro⟩, step333450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156558 : Forces 13 101 11 [2,1,0,0,7,9,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238164
  decide +kernel

theorem step93572 : Forces 13 101 10 [2,1,0,0,7,9,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156558
  decide +kernel

theorem step333451 : Forces 13 101 13 [2,1,0,0,7,0,9,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step333452 : Forces 13 101 13 [2,1,12,0,7,0,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396193 : Forces 13 101 14 [2,1,0,12,7,0,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396194 : Forces 13 101 14 [2,1,13,12,7,0,9,8,0,5,6,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step429167 : Forces 13 101 15 [2,1,0,12,7,13,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429168 : Forces 13 101 15 [2,1,14,12,7,13,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429169 : Forces 13 101 15 [2,1,0,12,7,13,9,8,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step396195 : Forces 13 101 14 [2,1,0,12,7,13,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step429167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396196 : Forces 13 101 14 [2,1,0,12,7,0,9,8,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333453 : Forces 13 101 13 [2,1,0,12,7,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step396193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396194⟩, True.intro⟩, True.intro⟩, step396195⟩, True.intro⟩, True.intro⟩, step396196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333454 : Forces 13 101 13 [2,1,0,0,7,12,9,8,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step333455 : Forces 13 101 13 [2,1,0,0,7,0,9,8,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step238165 : Forces 13 101 12 [2,1,0,0,7,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step333451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333452⟩, step333453⟩, True.intro⟩, step333454⟩, True.intro⟩, True.intro⟩, step333455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156559 : Forces 13 101 11 [2,1,0,0,7,0,9,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238165
  decide +kernel

theorem step93573 : Forces 13 101 10 [2,1,0,0,7,0,9,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156559
  decide +kernel

theorem step93574 : Forces 13 101 10 [2,1,0,0,7,0,0,8,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45345 : Forces 13 101 9 [2,1,0,0,7,0,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step93569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93570⟩, step93571⟩, True.intro⟩, step93572⟩, step93573⟩, True.intro⟩, step93574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45346 : Forces 13 101 9 [2,1,0,0,7,0,0,0,8,5,6,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20027 : Forces 13 101 8 [2,1,0,0,7,0,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step45340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45341⟩, step45342⟩, True.intro⟩, step45343⟩, step45344⟩, step45345⟩, step45346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45347 : Forces 13 101 9 [2,1,0,0,0,7,0,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45348 : Forces 13 101 9 [2,1,8,0,0,7,0,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step45349 : Forces 13 101 9 [2,1,0,8,0,7,0,0,0,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step45350 : Forces 13 101 9 [2,1,0,0,8,7,0,0,0,5,6,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step45351 : Forces 13 101 9 [2,1,0,0,0,7,8,0,0,5,6,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step93575 : Forces 13 101 10 [2,1,0,0,0,7,0,8,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93576 : Forces 13 101 10 [2,1,9,0,0,7,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93577 : Forces 13 101 10 [2,1,0,9,0,7,0,8,0,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step333456 : Forces 13 101 13 [2,1,0,0,9,7,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step333457 : Forces 13 101 13 [2,1,12,0,9,7,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396197 : Forces 13 101 14 [2,1,0,12,9,7,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396198 : Forces 13 101 14 [2,1,13,12,9,7,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step396199 : Forces 13 101 14 [2,1,0,12,9,7,13,8,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step396200 : Forces 13 101 14 [2,1,0,12,9,7,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step333458 : Forces 13 101 13 [2,1,0,12,9,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step396197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396199⟩, True.intro⟩, step396200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333459 : Forces 13 101 13 [2,1,0,0,9,7,12,8,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step333460 : Forces 13 101 13 [2,1,0,0,9,7,0,8,12,5,6,4] [] Required := by
  refine priced 9999 [(588,p 0x1520e610728f2c518820c2),(588,p 0x1120e60e728d24418820c2),(589,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step238166 : Forces 13 101 12 [2,1,0,0,9,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step333456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333457⟩, step333458⟩, True.intro⟩, True.intro⟩, step333459⟩, True.intro⟩, step333460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156560 : Forces 13 101 11 [2,1,0,0,9,7,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238166
  decide +kernel

theorem step93578 : Forces 13 101 10 [2,1,0,0,9,7,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156560
  decide +kernel

theorem step93579 : Forces 13 101 10 [2,1,0,0,0,7,9,8,0,5,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a5034b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step93580 : Forces 13 101 10 [2,1,0,0,0,7,0,8,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45352 : Forces 13 101 9 [2,1,0,0,0,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step93575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93576⟩, step93577⟩, step93578⟩, True.intro⟩, step93579⟩, True.intro⟩, step93580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45353 : Forces 13 101 9 [2,1,0,0,0,7,0,0,8,5,6,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20028 : Forces 13 101 8 [2,1,0,0,0,7,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step45347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45348⟩, step45349⟩, step45350⟩, True.intro⟩, step45351⟩, step45352⟩, step45353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45354 : Forces 13 101 9 [2,1,0,0,0,0,7,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45355 : Forces 13 101 9 [2,1,8,0,0,0,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step93581 : Forces 13 101 10 [2,1,0,8,0,0,7,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93582 : Forces 13 101 10 [2,1,9,8,0,0,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step333461 : Forces 13 101 13 [2,1,0,8,9,0,7,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333462 : Forces 13 101 13 [2,1,12,8,9,0,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396201 : Forces 13 101 14 [2,1,0,8,9,12,7,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396202 : Forces 13 101 14 [2,1,13,8,9,12,7,0,0,5,6,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step429170 : Forces 13 101 15 [2,1,0,8,9,12,7,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429171 : Forces 13 101 15 [2,1,14,8,9,12,7,13,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429172 : Forces 13 101 15 [2,1,0,8,9,12,7,13,14,5,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step396203 : Forces 13 101 14 [2,1,0,8,9,12,7,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step429170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396204 : Forces 13 101 14 [2,1,0,8,9,12,7,0,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step333463 : Forces 13 101 13 [2,1,0,8,9,12,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step396201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396203⟩, step396204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396205 : Forces 13 101 14 [2,1,0,8,9,0,7,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396206 : Forces 13 101 14 [2,1,13,8,9,0,7,12,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429173 : Forces 13 101 15 [2,1,0,8,9,13,7,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429174 : Forces 13 101 15 [2,1,14,8,9,13,7,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429175 : Forces 13 101 15 [2,1,0,8,9,13,7,12,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step396207 : Forces 13 101 14 [2,1,0,8,9,13,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step429173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396208 : Forces 13 101 14 [2,1,0,8,9,0,7,12,13,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step333464 : Forces 13 101 13 [2,1,0,8,9,0,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step396205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396206⟩, True.intro⟩, True.intro⟩, step396207⟩, True.intro⟩, True.intro⟩, step396208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333465 : Forces 13 101 13 [2,1,0,8,9,0,7,0,12,5,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step238167 : Forces 13 101 12 [2,1,0,8,9,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step333461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333462⟩, True.intro⟩, True.intro⟩, step333463⟩, True.intro⟩, step333464⟩, step333465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156561 : Forces 13 101 11 [2,1,0,8,9,0,7,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238167
  decide +kernel

theorem step93583 : Forces 13 101 10 [2,1,0,8,9,0,7,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156561
  decide +kernel

theorem step333466 : Forces 13 101 13 [2,1,0,8,0,9,7,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step333467 : Forces 13 101 13 [2,1,12,8,0,9,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396209 : Forces 13 101 14 [2,1,0,8,12,9,7,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396210 : Forces 13 101 14 [2,1,13,8,12,9,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step396211 : Forces 13 101 14 [2,1,0,8,12,9,7,13,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step396212 : Forces 13 101 14 [2,1,0,8,12,9,7,0,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step333468 : Forces 13 101 13 [2,1,0,8,12,9,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step396209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396211⟩, step396212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396213 : Forces 13 101 14 [2,1,0,8,0,9,7,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396214 : Forces 13 101 14 [2,1,13,8,0,9,7,12,0,5,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step429176 : Forces 13 101 15 [2,1,0,8,13,9,7,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429177 : Forces 13 101 15 [2,1,14,8,13,9,7,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429178 : Forces 13 101 15 [2,1,0,8,13,9,7,12,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step396215 : Forces 13 101 14 [2,1,0,8,13,9,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step429176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396216 : Forces 13 101 14 [2,1,0,8,0,9,7,12,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step333469 : Forces 13 101 13 [2,1,0,8,0,9,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step396213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396214⟩, True.intro⟩, step396215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333470 : Forces 13 101 13 [2,1,0,8,0,9,7,0,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step238168 : Forces 13 101 12 [2,1,0,8,0,9,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step333466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333467⟩, True.intro⟩, step333468⟩, True.intro⟩, True.intro⟩, step333469⟩, step333470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156562 : Forces 13 101 11 [2,1,0,8,0,9,7,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238168
  decide +kernel

theorem step93584 : Forces 13 101 10 [2,1,0,8,0,9,7,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156562
  decide +kernel

theorem step333471 : Forces 13 101 13 [2,1,0,8,0,0,7,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step333472 : Forces 13 101 13 [2,1,12,8,0,0,7,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396217 : Forces 13 101 14 [2,1,0,8,12,0,7,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396218 : Forces 13 101 14 [2,1,13,8,12,0,7,9,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step396219 : Forces 13 101 14 [2,1,0,8,12,13,7,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step396220 : Forces 13 101 14 [2,1,0,8,12,0,7,9,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333473 : Forces 13 101 13 [2,1,0,8,12,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step396217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396218⟩, True.intro⟩, True.intro⟩, step396219⟩, True.intro⟩, True.intro⟩, step396220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396221 : Forces 13 101 14 [2,1,0,8,0,12,7,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396222 : Forces 13 101 14 [2,1,13,8,0,12,7,9,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step429179 : Forces 13 101 15 [2,1,0,8,13,12,7,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429180 : Forces 13 101 15 [2,1,14,8,13,12,7,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429181 : Forces 13 101 15 [2,1,0,8,13,12,7,9,14,5,6,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step396223 : Forces 13 101 14 [2,1,0,8,13,12,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step429179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396224 : Forces 13 101 14 [2,1,0,8,0,12,7,9,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step333474 : Forces 13 101 13 [2,1,0,8,0,12,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step396221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396222⟩, True.intro⟩, step396223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333475 : Forces 13 101 13 [2,1,0,8,0,0,7,9,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step238169 : Forces 13 101 12 [2,1,0,8,0,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step333471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333472⟩, True.intro⟩, step333473⟩, step333474⟩, True.intro⟩, True.intro⟩, step333475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156563 : Forces 13 101 11 [2,1,0,8,0,0,7,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238169
  decide +kernel

theorem step93585 : Forces 13 101 10 [2,1,0,8,0,0,7,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156563
  decide +kernel

theorem step93586 : Forces 13 101 10 [2,1,0,8,0,0,7,0,9,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45356 : Forces 13 101 9 [2,1,0,8,0,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step93581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93582⟩, True.intro⟩, step93583⟩, step93584⟩, True.intro⟩, step93585⟩, step93586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93587 : Forces 13 101 10 [2,1,0,0,8,0,7,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93588 : Forces 13 101 10 [2,1,9,0,8,0,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step333476 : Forces 13 101 13 [2,1,0,9,8,0,7,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333477 : Forces 13 101 13 [2,1,12,9,8,0,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396225 : Forces 13 101 14 [2,1,0,9,8,12,7,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396226 : Forces 13 101 14 [2,1,13,9,8,12,7,0,0,5,6,4] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step396227 : Forces 13 101 14 [2,1,0,9,8,12,7,13,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step429182 : Forces 13 101 15 [2,1,0,9,8,12,7,0,13,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429183 : Forces 13 101 15 [2,1,14,9,8,12,7,0,13,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429184 : Forces 13 101 15 [2,1,0,9,8,12,7,14,13,5,6,4] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step396228 : Forces 13 101 14 [2,1,0,9,8,12,7,0,13,5,6,4] [] Required := by
  refine splitGap ?_ step429182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333478 : Forces 13 101 13 [2,1,0,9,8,12,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step396225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396227⟩, step396228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396229 : Forces 13 101 14 [2,1,0,9,8,0,7,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396230 : Forces 13 101 14 [2,1,13,9,8,0,7,12,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429185 : Forces 13 101 15 [2,1,0,9,8,13,7,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429186 : Forces 13 101 15 [2,1,14,9,8,13,7,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429187 : Forces 13 101 15 [2,1,0,9,8,13,7,12,14,5,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step396231 : Forces 13 101 14 [2,1,0,9,8,13,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step429185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396232 : Forces 13 101 14 [2,1,0,9,8,0,7,12,13,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step333479 : Forces 13 101 13 [2,1,0,9,8,0,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step396229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396230⟩, True.intro⟩, True.intro⟩, step396231⟩, True.intro⟩, True.intro⟩, step396232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333480 : Forces 13 101 13 [2,1,0,9,8,0,7,0,12,5,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step238170 : Forces 13 101 12 [2,1,0,9,8,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step333476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333477⟩, True.intro⟩, True.intro⟩, step333478⟩, True.intro⟩, step333479⟩, step333480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156564 : Forces 13 101 11 [2,1,0,9,8,0,7,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238170
  decide +kernel

theorem step93589 : Forces 13 101 10 [2,1,0,9,8,0,7,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156564
  decide +kernel

theorem step93590 : Forces 13 101 10 [2,1,0,0,8,9,7,0,0,5,6,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step333481 : Forces 13 101 13 [2,1,0,0,8,0,7,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step333482 : Forces 13 101 13 [2,1,12,0,8,0,7,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396233 : Forces 13 101 14 [2,1,0,12,8,0,7,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396234 : Forces 13 101 14 [2,1,13,12,8,0,7,9,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step396235 : Forces 13 101 14 [2,1,0,12,8,13,7,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step396236 : Forces 13 101 14 [2,1,0,12,8,0,7,9,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333483 : Forces 13 101 13 [2,1,0,12,8,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step396233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396234⟩, True.intro⟩, True.intro⟩, step396235⟩, True.intro⟩, True.intro⟩, step396236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333484 : Forces 13 101 13 [2,1,0,0,8,12,7,9,0,5,6,4] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2)] ?_
  decide +kernel

theorem step333485 : Forces 13 101 13 [2,1,0,0,8,0,7,9,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step238171 : Forces 13 101 12 [2,1,0,0,8,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step333481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333482⟩, step333483⟩, True.intro⟩, step333484⟩, True.intro⟩, True.intro⟩, step333485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156565 : Forces 13 101 11 [2,1,0,0,8,0,7,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238171
  decide +kernel

theorem step93591 : Forces 13 101 10 [2,1,0,0,8,0,7,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156565
  decide +kernel

theorem step93592 : Forces 13 101 10 [2,1,0,0,8,0,7,0,9,5,6,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45357 : Forces 13 101 9 [2,1,0,0,8,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step93587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93588⟩, step93589⟩, True.intro⟩, step93590⟩, True.intro⟩, step93591⟩, step93592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45358 : Forces 13 101 9 [2,1,0,0,0,8,7,0,0,5,6,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step45359 : Forces 13 101 9 [2,1,0,0,0,0,7,8,0,5,6,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step45360 : Forces 13 101 9 [2,1,0,0,0,0,7,0,8,5,6,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20029 : Forces 13 101 8 [2,1,0,0,0,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step45354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45355⟩, step45356⟩, step45357⟩, step45358⟩, True.intro⟩, step45359⟩, step45360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
