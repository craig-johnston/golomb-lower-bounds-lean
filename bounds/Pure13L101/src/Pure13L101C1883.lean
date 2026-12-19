import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45858 : Forces 13 101 9 [3,1,0,5,0,6,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45859 : Forces 13 101 9 [3,1,8,5,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step45860 : Forces 13 101 9 [3,1,0,5,8,6,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839441c834618830c2),(179,p 0x64c5a8caa890730739439c82c518820c2),(536,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step94088 : Forces 13 101 10 [3,1,0,5,0,6,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94089 : Forces 13 101 10 [3,1,9,5,0,6,8,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step94090 : Forces 13 101 10 [3,1,0,5,9,6,8,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step158181 : Forces 13 101 11 [3,1,0,5,0,6,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158182 : Forces 13 101 11 [3,1,10,5,0,6,8,9,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step158183 : Forces 13 101 11 [3,1,0,5,10,6,8,9,0,7,0,2] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step158184 : Forces 13 101 11 [3,1,0,5,0,6,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step158185 : Forces 13 101 11 [3,1,0,5,0,6,8,9,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step94091 : Forces 13 101 10 [3,1,0,5,0,6,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step158181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158182⟩, True.intro⟩, step158183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158184⟩, True.intro⟩, step158185⟩, True.intro⟩
  decide +kernel

theorem step94092 : Forces 13 101 10 [3,1,0,5,0,6,8,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158186 : Forces 13 101 11 [3,1,0,5,0,6,8,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158187 : Forces 13 101 11 [3,1,10,5,0,6,8,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158188 : Forces 13 101 11 [3,1,0,5,10,6,8,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step158189 : Forces 13 101 11 [3,1,0,5,0,6,8,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step158190 : Forces 13 101 11 [3,1,0,5,0,6,8,0,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94093 : Forces 13 101 10 [3,1,0,5,0,6,8,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step158186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158187⟩, True.intro⟩, step158188⟩, True.intro⟩, True.intro⟩, step158189⟩, step158190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45861 : Forces 13 101 9 [3,1,0,5,0,6,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step94088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94089⟩, True.intro⟩, step94090⟩, True.intro⟩, True.intro⟩, step94091⟩, step94092⟩, True.intro⟩, step94093⟩, True.intro⟩
  decide +kernel

theorem step94094 : Forces 13 101 10 [3,1,0,5,0,6,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94095 : Forces 13 101 10 [3,1,9,5,0,6,0,8,0,7,0,2] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step94096 : Forces 13 101 10 [3,1,0,5,9,6,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step158191 : Forces 13 101 11 [3,1,0,5,0,6,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158192 : Forces 13 101 11 [3,1,10,5,0,6,9,8,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step158193 : Forces 13 101 11 [3,1,0,5,10,6,9,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158194 : Forces 13 101 11 [3,1,0,5,0,6,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step158195 : Forces 13 101 11 [3,1,0,5,0,6,9,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step94097 : Forces 13 101 10 [3,1,0,5,0,6,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step158191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158192⟩, True.intro⟩, step158193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158194⟩, True.intro⟩, step158195⟩, True.intro⟩
  decide +kernel

theorem step94098 : Forces 13 101 10 [3,1,0,5,0,6,0,8,9,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158196 : Forces 13 101 11 [3,1,0,5,0,6,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158197 : Forces 13 101 11 [3,1,10,5,0,6,0,8,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158198 : Forces 13 101 11 [3,1,0,5,10,6,0,8,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step158199 : Forces 13 101 11 [3,1,0,5,0,6,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step158200 : Forces 13 101 11 [3,1,0,5,0,6,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step94099 : Forces 13 101 10 [3,1,0,5,0,6,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step158196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158197⟩, True.intro⟩, step158198⟩, True.intro⟩, step158199⟩, True.intro⟩, step158200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45862 : Forces 13 101 9 [3,1,0,5,0,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step94094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94095⟩, True.intro⟩, step94096⟩, True.intro⟩, step94097⟩, True.intro⟩, step94098⟩, True.intro⟩, step94099⟩, True.intro⟩
  decide +kernel

theorem step94100 : Forces 13 101 10 [3,1,0,5,0,6,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94101 : Forces 13 101 10 [3,1,9,5,0,6,0,0,8,7,0,2] [] Required := by
  refine collision 1 4 8 10 15 ?_
  decide +kernel

theorem step94102 : Forces 13 101 10 [3,1,0,5,9,6,0,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step94103 : Forces 13 101 10 [3,1,0,5,0,6,9,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94104 : Forces 13 101 10 [3,1,0,5,0,6,0,9,8,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158201 : Forces 13 101 11 [3,1,0,5,0,6,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158202 : Forces 13 101 11 [3,1,10,5,0,6,0,0,8,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158203 : Forces 13 101 11 [3,1,0,5,10,6,0,0,8,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step158204 : Forces 13 101 11 [3,1,0,5,0,6,10,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step158205 : Forces 13 101 11 [3,1,0,5,0,6,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step94105 : Forces 13 101 10 [3,1,0,5,0,6,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step158201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158202⟩, True.intro⟩, step158203⟩, True.intro⟩, step158204⟩, step158205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45863 : Forces 13 101 9 [3,1,0,5,0,6,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step94100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94101⟩, True.intro⟩, step94102⟩, True.intro⟩, step94103⟩, step94104⟩, True.intro⟩, True.intro⟩, step94105⟩, True.intro⟩
  decide +kernel

theorem step94106 : Forces 13 101 10 [3,1,0,5,0,6,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94107 : Forces 13 101 10 [3,1,9,5,0,6,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94108 : Forces 13 101 10 [3,1,0,5,9,6,0,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step94109 : Forces 13 101 10 [3,1,0,5,0,6,9,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step241563 : Forces 13 101 12 [3,1,0,5,0,6,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241564 : Forces 13 101 12 [3,1,11,5,0,6,0,9,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241565 : Forces 13 101 12 [3,1,0,5,11,6,0,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step241566 : Forces 13 101 12 [3,1,0,5,0,6,11,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step337065 : Forces 13 101 13 [3,1,0,5,0,6,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337066 : Forces 13 101 13 [3,1,12,5,0,6,0,9,11,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337067 : Forces 13 101 13 [3,1,0,5,12,6,0,9,11,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337068 : Forces 13 101 13 [3,1,0,5,0,6,12,9,11,7,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step241567 : Forces 13 101 12 [3,1,0,5,0,6,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step337065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337066⟩, True.intro⟩, step337067⟩, True.intro⟩, step337068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158206 : Forces 13 101 11 [3,1,0,5,0,6,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step241563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241564⟩, True.intro⟩, step241565⟩, True.intro⟩, step241566⟩, True.intro⟩, step241567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94110 : Forces 13 101 10 [3,1,0,5,0,6,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158206
  decide +kernel

theorem step241568 : Forces 13 101 12 [3,1,0,5,0,6,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241569 : Forces 13 101 12 [3,1,11,5,0,6,0,0,9,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241570 : Forces 13 101 12 [3,1,0,5,11,6,0,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step241571 : Forces 13 101 12 [3,1,0,5,0,6,11,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step241572 : Forces 13 101 12 [3,1,0,5,0,6,0,11,9,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158207 : Forces 13 101 11 [3,1,0,5,0,6,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step241568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241569⟩, True.intro⟩, step241570⟩, True.intro⟩, step241571⟩, step241572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94111 : Forces 13 101 10 [3,1,0,5,0,6,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158207
  decide +kernel

theorem step45864 : Forces 13 101 9 [3,1,0,5,0,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step94106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94107⟩, True.intro⟩, step94108⟩, True.intro⟩, step94109⟩, step94110⟩, step94111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20201 : Forces 13 101 8 [3,1,0,5,0,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step45858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45859⟩, True.intro⟩, step45860⟩, True.intro⟩, step45861⟩, step45862⟩, step45863⟩, True.intro⟩, step45864⟩, True.intro⟩
  decide +kernel

theorem step45865 : Forces 13 101 9 [3,1,0,5,0,6,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45866 : Forces 13 101 9 [3,1,8,5,0,6,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45867 : Forces 13 101 9 [3,1,0,5,8,6,0,0,0,0,7,2] [] Required := by
  refine priced 9998 [(476,p 0x32cb2992730839439c834618830c2),(476,p 0x32caa990730839439c82c518828c2),(477,p 0x2e9a239ce),(1428,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step158208 : Forces 13 101 11 [3,1,0,5,0,6,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158209 : Forces 13 101 11 [3,1,10,5,0,6,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step241573 : Forces 13 101 12 [3,1,0,5,10,6,8,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step241574 : Forces 13 101 12 [3,1,11,5,10,6,8,0,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step337069 : Forces 13 101 13 [3,1,0,5,10,6,8,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337070 : Forces 13 101 13 [3,1,12,5,10,6,8,11,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step337071 : Forces 13 101 13 [3,1,0,5,10,6,8,11,12,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step337072 : Forces 13 101 13 [3,1,0,5,10,6,8,11,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step241575 : Forces 13 101 12 [3,1,0,5,10,6,8,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step337069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337071⟩, step337072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337073 : Forces 13 101 13 [3,1,0,5,10,6,8,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337074 : Forces 13 101 13 [3,1,12,5,10,6,8,0,11,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step397585 : Forces 13 101 14 [3,1,0,5,10,6,8,12,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397586 : Forces 13 101 14 [3,1,13,5,10,6,8,12,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step397587 : Forces 13 101 14 [3,1,0,5,10,6,8,12,11,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step337075 : Forces 13 101 13 [3,1,0,5,10,6,8,12,11,0,7,2] [] Required := by
  refine splitGap ?_ step397585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337076 : Forces 13 101 13 [3,1,0,5,10,6,8,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step241576 : Forces 13 101 12 [3,1,0,5,10,6,8,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step337073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337075⟩, True.intro⟩, step337076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337077 : Forces 13 101 13 [3,1,0,5,10,6,8,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step337078 : Forces 13 101 13 [3,1,12,5,10,6,8,0,0,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337079 : Forces 13 101 13 [3,1,0,5,10,6,8,12,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step397588 : Forces 13 101 14 [3,1,0,5,10,6,8,0,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step397589 : Forces 13 101 14 [3,1,13,5,10,6,8,0,12,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step397590 : Forces 13 101 14 [3,1,0,5,10,6,8,13,12,11,7,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step337080 : Forces 13 101 13 [3,1,0,5,10,6,8,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step397588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241577 : Forces 13 101 12 [3,1,0,5,10,6,8,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step337077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337079⟩, step337080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158210 : Forces 13 101 11 [3,1,0,5,10,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step241573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241575⟩, step241576⟩, step241577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241578 : Forces 13 101 12 [3,1,0,5,0,6,8,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241579 : Forces 13 101 12 [3,1,11,5,0,6,8,10,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step337081 : Forces 13 101 13 [3,1,0,5,11,6,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337082 : Forces 13 101 13 [3,1,12,5,11,6,8,10,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step337083 : Forces 13 101 13 [3,1,0,5,11,6,8,10,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step397591 : Forces 13 101 14 [3,1,0,5,11,6,8,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397592 : Forces 13 101 14 [3,1,13,5,11,6,8,10,0,12,7,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step397593 : Forces 13 101 14 [3,1,0,5,11,6,8,10,13,12,7,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step337084 : Forces 13 101 13 [3,1,0,5,11,6,8,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step397591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241580 : Forces 13 101 12 [3,1,0,5,11,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step337081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337083⟩, step337084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337085 : Forces 13 101 13 [3,1,0,5,0,6,8,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337086 : Forces 13 101 13 [3,1,12,5,0,6,8,10,11,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337087 : Forces 13 101 13 [3,1,0,5,12,6,8,10,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step337088 : Forces 13 101 13 [3,1,0,5,0,6,8,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241581 : Forces 13 101 12 [3,1,0,5,0,6,8,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step337085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337086⟩, True.intro⟩, step337087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241582 : Forces 13 101 12 [3,1,0,5,0,6,8,10,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step158211 : Forces 13 101 11 [3,1,0,5,0,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step241578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241579⟩, True.intro⟩, step241580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241581⟩, step241582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241583 : Forces 13 101 12 [3,1,0,5,0,6,8,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241584 : Forces 13 101 12 [3,1,11,5,0,6,8,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step337089 : Forces 13 101 13 [3,1,0,5,11,6,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337090 : Forces 13 101 13 [3,1,12,5,11,6,8,0,10,0,7,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step337091 : Forces 13 101 13 [3,1,0,5,11,6,8,12,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step337092 : Forces 13 101 13 [3,1,0,5,11,6,8,0,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step241585 : Forces 13 101 12 [3,1,0,5,11,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step337089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337091⟩, True.intro⟩, step337092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337093 : Forces 13 101 13 [3,1,0,5,0,6,8,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337094 : Forces 13 101 13 [3,1,12,5,0,6,8,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step397594 : Forces 13 101 14 [3,1,0,5,12,6,8,11,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397595 : Forces 13 101 14 [3,1,13,5,12,6,8,11,10,0,7,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step397596 : Forces 13 101 14 [3,1,0,5,12,6,8,11,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step337095 : Forces 13 101 13 [3,1,0,5,12,6,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step397594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337096 : Forces 13 101 13 [3,1,0,5,0,6,8,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241586 : Forces 13 101 12 [3,1,0,5,0,6,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step337093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337094⟩, True.intro⟩, step337095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337097 : Forces 13 101 13 [3,1,0,5,0,6,8,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337098 : Forces 13 101 13 [3,1,12,5,0,6,8,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337099 : Forces 13 101 13 [3,1,0,5,12,6,8,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step337100 : Forces 13 101 13 [3,1,0,5,0,6,8,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step241587 : Forces 13 101 12 [3,1,0,5,0,6,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step337097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337098⟩, True.intro⟩, step337099⟩, True.intro⟩, True.intro⟩, step337100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158212 : Forces 13 101 11 [3,1,0,5,0,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step241583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241584⟩, True.intro⟩, step241585⟩, True.intro⟩, True.intro⟩, step241586⟩, True.intro⟩, step241587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241588 : Forces 13 101 12 [3,1,0,5,0,6,8,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step241589 : Forces 13 101 12 [3,1,11,5,0,6,8,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241590 : Forces 13 101 12 [3,1,0,5,11,6,8,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step241591 : Forces 13 101 12 [3,1,0,5,0,6,8,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step337101 : Forces 13 101 13 [3,1,0,5,0,6,8,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337102 : Forces 13 101 13 [3,1,12,5,0,6,8,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337103 : Forces 13 101 13 [3,1,0,5,12,6,8,0,11,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step397597 : Forces 13 101 14 [3,1,0,5,0,6,8,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397598 : Forces 13 101 14 [3,1,13,5,0,6,8,12,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397599 : Forces 13 101 14 [3,1,0,5,13,6,8,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step337104 : Forces 13 101 13 [3,1,0,5,0,6,8,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step397597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397598⟩, True.intro⟩, step397599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241592 : Forces 13 101 12 [3,1,0,5,0,6,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step337101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337102⟩, True.intro⟩, step337103⟩, True.intro⟩, True.intro⟩, step337104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158213 : Forces 13 101 11 [3,1,0,5,0,6,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step241588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241589⟩, True.intro⟩, step241590⟩, True.intro⟩, True.intro⟩, step241591⟩, step241592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94112 : Forces 13 101 10 [3,1,0,5,0,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step158208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158209⟩, True.intro⟩, step158210⟩, True.intro⟩, True.intro⟩, step158211⟩, step158212⟩, step158213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45868 : Forces 13 101 9 [3,1,0,5,0,6,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94112
  decide +kernel

theorem step158214 : Forces 13 101 11 [3,1,0,5,0,6,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158215 : Forces 13 101 11 [3,1,10,5,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step158216 : Forces 13 101 11 [3,1,0,5,10,6,0,8,0,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step241593 : Forces 13 101 12 [3,1,0,5,0,6,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241594 : Forces 13 101 12 [3,1,11,5,0,6,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step241595 : Forces 13 101 12 [3,1,0,5,11,6,10,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337105 : Forces 13 101 13 [3,1,0,5,0,6,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337106 : Forces 13 101 13 [3,1,12,5,0,6,10,8,11,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step337107 : Forces 13 101 13 [3,1,0,5,12,6,10,8,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step337108 : Forces 13 101 13 [3,1,0,5,0,6,10,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step241596 : Forces 13 101 12 [3,1,0,5,0,6,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step337105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337106⟩, True.intro⟩, step337107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241597 : Forces 13 101 12 [3,1,0,5,0,6,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step158217 : Forces 13 101 11 [3,1,0,5,0,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step241593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241594⟩, True.intro⟩, step241595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241596⟩, step241597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241598 : Forces 13 101 12 [3,1,0,5,0,6,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241599 : Forces 13 101 12 [3,1,11,5,0,6,0,8,10,0,7,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step337109 : Forces 13 101 13 [3,1,0,5,11,6,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337110 : Forces 13 101 13 [3,1,12,5,11,6,0,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337111 : Forces 13 101 13 [3,1,0,5,11,6,12,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step337112 : Forces 13 101 13 [3,1,0,5,11,6,0,8,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step241600 : Forces 13 101 12 [3,1,0,5,11,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step337109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337111⟩, True.intro⟩, True.intro⟩, step337112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337113 : Forces 13 101 13 [3,1,0,5,0,6,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337114 : Forces 13 101 13 [3,1,12,5,0,6,11,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337115 : Forces 13 101 13 [3,1,0,5,12,6,11,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step337116 : Forces 13 101 13 [3,1,0,5,0,6,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step241601 : Forces 13 101 12 [3,1,0,5,0,6,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step337113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337114⟩, True.intro⟩, step337115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241602 : Forces 13 101 12 [3,1,0,5,0,6,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158218 : Forces 13 101 11 [3,1,0,5,0,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step241598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241599⟩, True.intro⟩, step241600⟩, True.intro⟩, step241601⟩, True.intro⟩, True.intro⟩, step241602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241603 : Forces 13 101 12 [3,1,0,5,0,6,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241604 : Forces 13 101 12 [3,1,11,5,0,6,0,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241605 : Forces 13 101 12 [3,1,0,5,11,6,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step241606 : Forces 13 101 12 [3,1,0,5,0,6,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step241607 : Forces 13 101 12 [3,1,0,5,0,6,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158219 : Forces 13 101 11 [3,1,0,5,0,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step241603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241604⟩, True.intro⟩, step241605⟩, True.intro⟩, step241606⟩, True.intro⟩, step241607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94113 : Forces 13 101 10 [3,1,0,5,0,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step158214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158215⟩, True.intro⟩, step158216⟩, True.intro⟩, step158217⟩, True.intro⟩, step158218⟩, step158219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45869 : Forces 13 101 9 [3,1,0,5,0,6,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94113
  decide +kernel

theorem step158220 : Forces 13 101 11 [3,1,0,5,0,6,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158221 : Forces 13 101 11 [3,1,10,5,0,6,0,0,8,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step241608 : Forces 13 101 12 [3,1,0,5,10,6,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step241609 : Forces 13 101 12 [3,1,11,5,10,6,0,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step337117 : Forces 13 101 13 [3,1,0,5,10,6,11,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337118 : Forces 13 101 13 [3,1,12,5,10,6,11,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step397600 : Forces 13 101 14 [3,1,0,5,10,6,11,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397601 : Forces 13 101 14 [3,1,13,5,10,6,11,12,8,0,7,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step397602 : Forces 13 101 14 [3,1,0,5,10,6,11,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step337119 : Forces 13 101 13 [3,1,0,5,10,6,11,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step397600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337120 : Forces 13 101 13 [3,1,0,5,10,6,11,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step241610 : Forces 13 101 12 [3,1,0,5,10,6,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step337117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337119⟩, True.intro⟩, step337120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337121 : Forces 13 101 13 [3,1,0,5,10,6,0,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337122 : Forces 13 101 13 [3,1,12,5,10,6,0,11,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step337123 : Forces 13 101 13 [3,1,0,5,10,6,12,11,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step337124 : Forces 13 101 13 [3,1,0,5,10,6,0,11,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step241611 : Forces 13 101 12 [3,1,0,5,10,6,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step337121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337123⟩, True.intro⟩, True.intro⟩, step337124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337125 : Forces 13 101 13 [3,1,0,5,10,6,0,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step337126 : Forces 13 101 13 [3,1,12,5,10,6,0,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337127 : Forces 13 101 13 [3,1,0,5,10,6,12,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step337128 : Forces 13 101 13 [3,1,0,5,10,6,0,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step241612 : Forces 13 101 12 [3,1,0,5,10,6,0,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step337125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337127⟩, step337128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158222 : Forces 13 101 11 [3,1,0,5,10,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step241608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241610⟩, step241611⟩, True.intro⟩, step241612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241613 : Forces 13 101 12 [3,1,0,5,0,6,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241614 : Forces 13 101 12 [3,1,11,5,0,6,10,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step241615 : Forces 13 101 12 [3,1,0,5,11,6,10,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337129 : Forces 13 101 13 [3,1,0,5,0,6,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337130 : Forces 13 101 13 [3,1,12,5,0,6,10,11,8,0,7,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step397603 : Forces 13 101 14 [3,1,0,5,12,6,10,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397604 : Forces 13 101 14 [3,1,13,5,12,6,10,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397605 : Forces 13 101 14 [3,1,0,5,12,6,10,11,8,13,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step337131 : Forces 13 101 13 [3,1,0,5,12,6,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step397603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337132 : Forces 13 101 13 [3,1,0,5,0,6,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step241616 : Forces 13 101 12 [3,1,0,5,0,6,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step337129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337130⟩, True.intro⟩, step337131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337133 : Forces 13 101 13 [3,1,0,5,0,6,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337134 : Forces 13 101 13 [3,1,12,5,0,6,10,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337135 : Forces 13 101 13 [3,1,0,5,12,6,10,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step337136 : Forces 13 101 13 [3,1,0,5,0,6,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step241617 : Forces 13 101 12 [3,1,0,5,0,6,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step337133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337134⟩, True.intro⟩, step337135⟩, True.intro⟩, True.intro⟩, step337136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158223 : Forces 13 101 11 [3,1,0,5,0,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step241613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241614⟩, True.intro⟩, step241615⟩, True.intro⟩, True.intro⟩, step241616⟩, True.intro⟩, step241617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241618 : Forces 13 101 12 [3,1,0,5,0,6,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241619 : Forces 13 101 12 [3,1,11,5,0,6,0,10,8,0,7,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step337137 : Forces 13 101 13 [3,1,0,5,11,6,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337138 : Forces 13 101 13 [3,1,12,5,11,6,0,10,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337139 : Forces 13 101 13 [3,1,0,5,11,6,12,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step397606 : Forces 13 101 14 [3,1,0,5,11,6,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397607 : Forces 13 101 14 [3,1,13,5,11,6,0,10,8,12,7,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step397608 : Forces 13 101 14 [3,1,0,5,11,6,13,10,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step337140 : Forces 13 101 13 [3,1,0,5,11,6,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step397606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241620 : Forces 13 101 12 [3,1,0,5,11,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step337137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337139⟩, True.intro⟩, True.intro⟩, step337140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337141 : Forces 13 101 13 [3,1,0,5,0,6,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337142 : Forces 13 101 13 [3,1,12,5,0,6,11,10,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337143 : Forces 13 101 13 [3,1,0,5,12,6,11,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step337144 : Forces 13 101 13 [3,1,0,5,0,6,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step241621 : Forces 13 101 12 [3,1,0,5,0,6,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step337141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337142⟩, True.intro⟩, step337143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241622 : Forces 13 101 12 [3,1,0,5,0,6,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158224 : Forces 13 101 11 [3,1,0,5,0,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step241618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241619⟩, True.intro⟩, step241620⟩, True.intro⟩, step241621⟩, True.intro⟩, True.intro⟩, step241622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241623 : Forces 13 101 12 [3,1,0,5,0,6,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241624 : Forces 13 101 12 [3,1,11,5,0,6,0,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241625 : Forces 13 101 12 [3,1,0,5,11,6,0,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step241626 : Forces 13 101 12 [3,1,0,5,0,6,11,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step241627 : Forces 13 101 12 [3,1,0,5,0,6,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158225 : Forces 13 101 11 [3,1,0,5,0,6,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step241623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241624⟩, True.intro⟩, step241625⟩, True.intro⟩, step241626⟩, step241627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94114 : Forces 13 101 10 [3,1,0,5,0,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step158220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158221⟩, True.intro⟩, step158222⟩, True.intro⟩, step158223⟩, step158224⟩, True.intro⟩, step158225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45870 : Forces 13 101 9 [3,1,0,5,0,6,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94114
  decide +kernel

theorem step158226 : Forces 13 101 11 [3,1,0,5,0,6,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158227 : Forces 13 101 11 [3,1,10,5,0,6,0,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step158228 : Forces 13 101 11 [3,1,0,5,10,6,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step241628 : Forces 13 101 12 [3,1,0,5,0,6,10,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step241629 : Forces 13 101 12 [3,1,11,5,0,6,10,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241630 : Forces 13 101 12 [3,1,0,5,11,6,10,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step337145 : Forces 13 101 13 [3,1,0,5,0,6,10,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337146 : Forces 13 101 13 [3,1,12,5,0,6,10,11,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337147 : Forces 13 101 13 [3,1,0,5,12,6,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337148 : Forces 13 101 13 [3,1,0,5,0,6,10,11,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step241631 : Forces 13 101 12 [3,1,0,5,0,6,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step337145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337146⟩, True.intro⟩, step337147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337149 : Forces 13 101 13 [3,1,0,5,0,6,10,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337150 : Forces 13 101 13 [3,1,12,5,0,6,10,0,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337151 : Forces 13 101 13 [3,1,0,5,12,6,10,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337152 : Forces 13 101 13 [3,1,0,5,0,6,10,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step241632 : Forces 13 101 12 [3,1,0,5,0,6,10,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step337149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337150⟩, True.intro⟩, step337151⟩, True.intro⟩, True.intro⟩, step337152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158229 : Forces 13 101 11 [3,1,0,5,0,6,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step241628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241629⟩, True.intro⟩, step241630⟩, True.intro⟩, True.intro⟩, step241631⟩, step241632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241633 : Forces 13 101 12 [3,1,0,5,0,6,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241634 : Forces 13 101 12 [3,1,11,5,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241635 : Forces 13 101 12 [3,1,0,5,11,6,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step241636 : Forces 13 101 12 [3,1,0,5,0,6,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step337153 : Forces 13 101 13 [3,1,0,5,0,6,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337154 : Forces 13 101 13 [3,1,12,5,0,6,0,10,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337155 : Forces 13 101 13 [3,1,0,5,12,6,0,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337156 : Forces 13 101 13 [3,1,0,5,0,6,12,10,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step241637 : Forces 13 101 12 [3,1,0,5,0,6,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step337153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337154⟩, True.intro⟩, step337155⟩, True.intro⟩, step337156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158230 : Forces 13 101 11 [3,1,0,5,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step241633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241634⟩, True.intro⟩, step241635⟩, True.intro⟩, step241636⟩, True.intro⟩, step241637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241638 : Forces 13 101 12 [3,1,0,5,0,6,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241639 : Forces 13 101 12 [3,1,11,5,0,6,0,0,10,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241640 : Forces 13 101 12 [3,1,0,5,11,6,0,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step241641 : Forces 13 101 12 [3,1,0,5,0,6,11,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step337157 : Forces 13 101 13 [3,1,0,5,0,6,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337158 : Forces 13 101 13 [3,1,12,5,0,6,0,11,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337159 : Forces 13 101 13 [3,1,0,5,12,6,0,11,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337160 : Forces 13 101 13 [3,1,0,5,0,6,12,11,10,8,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step241642 : Forces 13 101 12 [3,1,0,5,0,6,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step337157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337158⟩, True.intro⟩, step337159⟩, True.intro⟩, step337160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158231 : Forces 13 101 11 [3,1,0,5,0,6,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step241638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241639⟩, True.intro⟩, step241640⟩, True.intro⟩, step241641⟩, step241642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94115 : Forces 13 101 10 [3,1,0,5,0,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step158226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158227⟩, True.intro⟩, step158228⟩, True.intro⟩, step158229⟩, step158230⟩, step158231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45871 : Forces 13 101 9 [3,1,0,5,0,6,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94115
  decide +kernel

theorem step20202 : Forces 13 101 8 [3,1,0,5,0,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step45865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45866⟩, True.intro⟩, step45867⟩, True.intro⟩, step45868⟩, step45869⟩, step45870⟩, step45871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20203 : Forces 13 101 8 [3,1,0,5,0,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step20204 : Forces 13 101 8 [3,1,7,5,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step20205 : Forces 13 101 8 [3,1,0,5,7,0,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

end Pure13L101
