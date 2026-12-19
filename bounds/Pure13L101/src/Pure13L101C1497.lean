import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8545 : Forces 13 101 7 [1,0,0,4,0,0,5,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step41125 : Forces 13 101 9 [1,6,0,4,0,0,5,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step41126 : Forces 13 101 9 [1,6,8,4,0,0,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step85300 : Forces 13 101 10 [1,6,0,4,8,0,5,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step85301 : Forces 13 101 10 [1,6,9,4,8,0,5,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step85302 : Forces 13 101 10 [1,6,0,4,8,9,5,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step85303 : Forces 13 101 10 [1,6,0,4,8,0,5,9,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85304 : Forces 13 101 10 [1,6,0,4,8,0,5,0,9,3,0,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step85305 : Forces 13 101 10 [1,6,0,4,8,0,5,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step41127 : Forces 13 101 9 [1,6,0,4,8,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85301⟩, True.intro⟩, True.intro⟩, step85302⟩, True.intro⟩, step85303⟩, step85304⟩, True.intro⟩, step85305⟩, True.intro⟩
  decide +kernel

theorem step85306 : Forces 13 101 10 [1,6,0,4,0,8,5,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85307 : Forces 13 101 10 [1,6,9,4,0,8,5,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step85308 : Forces 13 101 10 [1,6,0,4,9,8,5,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step146596 : Forces 13 101 11 [1,6,0,4,0,8,5,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146597 : Forces 13 101 11 [1,6,10,4,0,8,5,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step146598 : Forces 13 101 11 [1,6,0,4,10,8,5,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step146599 : Forces 13 101 11 [1,6,0,4,0,8,5,9,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146600 : Forces 13 101 11 [1,6,0,4,0,8,5,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85309 : Forces 13 101 10 [1,6,0,4,0,8,5,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146597⟩, True.intro⟩, step146598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146599⟩, True.intro⟩, step146600⟩, True.intro⟩
  decide +kernel

theorem step85310 : Forces 13 101 10 [1,6,0,4,0,8,5,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step146601 : Forces 13 101 11 [1,6,0,4,0,8,5,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step146602 : Forces 13 101 11 [1,6,10,4,0,8,5,0,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146603 : Forces 13 101 11 [1,6,0,4,10,8,5,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step448208 : Forces 13 101 17 [1,6,0,4,0,8,5,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step448209 : Forces 13 101 17 [1,6,16,4,0,8,5,10,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step450249 : Forces 13 101 18 [1,6,0,4,16,8,5,10,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450250 : Forces 13 101 18 [1,6,17,4,16,8,5,10,0,3,9,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step450251 : Forces 13 101 18 [1,6,0,4,16,8,5,10,17,3,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step448210 : Forces 13 101 17 [1,6,0,4,16,8,5,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step450249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448211 : Forces 13 101 17 [1,6,0,4,0,8,5,10,16,3,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step441207 : Forces 13 101 16 [1,6,0,4,0,8,5,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step448208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448209⟩, True.intro⟩, step448210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424097 : Forces 13 101 15 [1,6,0,4,0,8,5,10,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step441207
  decide +kernel

theorem step387377 : Forces 13 101 14 [1,6,0,4,0,8,5,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424097
  decide +kernel

theorem step318327 : Forces 13 101 13 [1,6,0,4,0,8,5,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step387377
  decide +kernel

theorem step225040 : Forces 13 101 12 [1,6,0,4,0,8,5,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318327
  decide +kernel

theorem step146604 : Forces 13 101 11 [1,6,0,4,0,8,5,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225040
  decide +kernel

theorem step146605 : Forces 13 101 11 [1,6,0,4,0,8,5,0,10,3,9,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step85311 : Forces 13 101 10 [1,6,0,4,0,8,5,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step146601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146602⟩, True.intro⟩, step146603⟩, True.intro⟩, True.intro⟩, step146604⟩, step146605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41128 : Forces 13 101 9 [1,6,0,4,0,8,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85307⟩, True.intro⟩, step85308⟩, True.intro⟩, True.intro⟩, step85309⟩, step85310⟩, True.intro⟩, step85311⟩, True.intro⟩
  decide +kernel

theorem step85312 : Forces 13 101 10 [1,6,0,4,0,0,5,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85313 : Forces 13 101 10 [1,6,9,4,0,0,5,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step85314 : Forces 13 101 10 [1,6,0,4,9,0,5,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step146606 : Forces 13 101 11 [1,6,0,4,0,9,5,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146607 : Forces 13 101 11 [1,6,10,4,0,9,5,8,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step146608 : Forces 13 101 11 [1,6,0,4,10,9,5,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step146609 : Forces 13 101 11 [1,6,0,4,0,9,5,8,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146610 : Forces 13 101 11 [1,6,0,4,0,9,5,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step85315 : Forces 13 101 10 [1,6,0,4,0,9,5,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146607⟩, True.intro⟩, step146608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146609⟩, True.intro⟩, step146610⟩, True.intro⟩
  decide +kernel

theorem step85316 : Forces 13 101 10 [1,6,0,4,0,0,5,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step146611 : Forces 13 101 11 [1,6,0,4,0,0,5,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step146612 : Forces 13 101 11 [1,6,10,4,0,0,5,8,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146613 : Forces 13 101 11 [1,6,0,4,10,0,5,8,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step448212 : Forces 13 101 17 [1,6,0,4,0,10,5,8,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step448213 : Forces 13 101 17 [1,6,16,4,0,10,5,8,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step450252 : Forces 13 101 18 [1,6,0,4,16,10,5,8,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450253 : Forces 13 101 18 [1,6,17,4,16,10,5,8,0,3,9,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step450254 : Forces 13 101 18 [1,6,0,4,16,10,5,8,17,3,9,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step448214 : Forces 13 101 17 [1,6,0,4,16,10,5,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step450252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448215 : Forces 13 101 17 [1,6,0,4,0,10,5,8,16,3,9,2] [] Required := by
  refine priced 11 [(1,p 0x2241482c518828c2)] ?_
  decide +kernel

theorem step441208 : Forces 13 101 16 [1,6,0,4,0,10,5,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step448212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448213⟩, True.intro⟩, step448214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424098 : Forces 13 101 15 [1,6,0,4,0,10,5,8,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step441208
  decide +kernel

theorem step387378 : Forces 13 101 14 [1,6,0,4,0,10,5,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424098
  decide +kernel

theorem step318328 : Forces 13 101 13 [1,6,0,4,0,10,5,8,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387378
  decide +kernel

theorem step225041 : Forces 13 101 12 [1,6,0,4,0,10,5,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318328
  decide +kernel

theorem step146614 : Forces 13 101 11 [1,6,0,4,0,10,5,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225041
  decide +kernel

theorem step146615 : Forces 13 101 11 [1,6,0,4,0,0,5,8,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step85317 : Forces 13 101 10 [1,6,0,4,0,0,5,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146612⟩, True.intro⟩, step146613⟩, step146614⟩, True.intro⟩, True.intro⟩, step146615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41129 : Forces 13 101 9 [1,6,0,4,0,0,5,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85313⟩, True.intro⟩, step85314⟩, step85315⟩, True.intro⟩, True.intro⟩, step85316⟩, True.intro⟩, step85317⟩, True.intro⟩
  decide +kernel

theorem step41130 : Forces 13 101 9 [1,6,0,4,0,0,5,0,8,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c89e394824418820c2),(834,p 0x64c5a862d254941c79e314824418820c2)] ?_
  decide +kernel

theorem step85318 : Forces 13 101 10 [1,6,0,4,0,0,5,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step85319 : Forces 13 101 10 [1,6,9,4,0,0,5,0,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85320 : Forces 13 101 10 [1,6,0,4,9,0,5,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step318329 : Forces 13 101 13 [1,6,0,4,0,9,5,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step318330 : Forces 13 101 13 [1,6,12,4,0,9,5,0,0,3,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x55121071a3148),(3333,p 0x548420294a)] ?_
  decide +kernel

theorem step318331 : Forces 13 101 13 [1,6,0,4,12,9,5,0,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step441209 : Forces 13 101 16 [1,6,0,4,0,9,5,12,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441210 : Forces 13 101 16 [1,6,15,4,0,9,5,12,0,3,8,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step448216 : Forces 13 101 17 [1,6,0,4,15,9,5,12,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448217 : Forces 13 101 17 [1,6,16,4,15,9,5,12,0,3,8,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step448218 : Forces 13 101 17 [1,6,0,4,15,9,5,12,16,3,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step441211 : Forces 13 101 16 [1,6,0,4,15,9,5,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step448216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441212 : Forces 13 101 16 [1,6,0,4,0,9,5,12,15,3,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step424099 : Forces 13 101 15 [1,6,0,4,0,9,5,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step441209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441210⟩, True.intro⟩, step441211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387379 : Forces 13 101 14 [1,6,0,4,0,9,5,12,0,3,8,2] [] Required := by
  refine advance 5 7 ?_ step424099
  decide +kernel

theorem step318332 : Forces 13 101 13 [1,6,0,4,0,9,5,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387379
  decide +kernel

theorem step318333 : Forces 13 101 13 [1,6,0,4,0,9,5,0,12,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step225042 : Forces 13 101 12 [1,6,0,4,0,9,5,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318330⟩, True.intro⟩, step318331⟩, True.intro⟩, True.intro⟩, step318332⟩, step318333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146616 : Forces 13 101 11 [1,6,0,4,0,9,5,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225042
  decide +kernel

theorem step85321 : Forces 13 101 10 [1,6,0,4,0,9,5,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146616
  decide +kernel

theorem step318334 : Forces 13 101 13 [1,6,0,4,0,0,5,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step318335 : Forces 13 101 13 [1,6,12,4,0,0,5,9,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0xa4a47962948)] ?_
  decide +kernel

theorem step441213 : Forces 13 101 16 [1,6,0,4,12,0,5,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step441214 : Forces 13 101 16 [1,6,15,4,12,0,5,9,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4473143988),(3,p 0x318c)] ?_
  decide +kernel

theorem step450255 : Forces 13 101 18 [1,6,0,4,12,15,5,9,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450256 : Forces 13 101 18 [1,6,17,4,12,15,5,9,0,3,8,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step450257 : Forces 13 101 18 [1,6,0,4,12,15,5,9,17,3,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step448219 : Forces 13 101 17 [1,6,0,4,12,15,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step450255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441215 : Forces 13 101 16 [1,6,0,4,12,15,5,9,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step448219
  decide +kernel

theorem step441216 : Forces 13 101 16 [1,6,0,4,12,0,5,9,15,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831431882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step424100 : Forces 13 101 15 [1,6,0,4,12,0,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441214⟩, True.intro⟩, True.intro⟩, step441215⟩, True.intro⟩, True.intro⟩, step441216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387380 : Forces 13 101 14 [1,6,0,4,12,0,5,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step424100
  decide +kernel

theorem step318336 : Forces 13 101 13 [1,6,0,4,12,0,5,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387380
  decide +kernel

theorem step441217 : Forces 13 101 16 [1,6,0,4,0,12,5,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441218 : Forces 13 101 16 [1,6,15,4,0,12,5,9,0,3,8,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step448220 : Forces 13 101 17 [1,6,0,4,15,12,5,9,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448221 : Forces 13 101 17 [1,6,16,4,15,12,5,9,0,3,8,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step448222 : Forces 13 101 17 [1,6,0,4,15,12,5,9,16,3,8,2] [] Required := by
  refine collision 4 6 8 11 27 ?_
  decide +kernel

theorem step441219 : Forces 13 101 16 [1,6,0,4,15,12,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step448220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441220 : Forces 13 101 16 [1,6,0,4,0,12,5,9,15,3,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step424101 : Forces 13 101 15 [1,6,0,4,0,12,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441218⟩, True.intro⟩, step441219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387381 : Forces 13 101 14 [1,6,0,4,0,12,5,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step424101
  decide +kernel

theorem step318337 : Forces 13 101 13 [1,6,0,4,0,12,5,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387381
  decide +kernel

theorem step318338 : Forces 13 101 13 [1,6,0,4,0,0,5,9,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step225043 : Forces 13 101 12 [1,6,0,4,0,0,5,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318335⟩, True.intro⟩, step318336⟩, step318337⟩, True.intro⟩, True.intro⟩, step318338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146617 : Forces 13 101 11 [1,6,0,4,0,0,5,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225043
  decide +kernel

theorem step85322 : Forces 13 101 10 [1,6,0,4,0,0,5,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146617
  decide +kernel

theorem step85323 : Forces 13 101 10 [1,6,0,4,0,0,5,0,9,3,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step41131 : Forces 13 101 9 [1,6,0,4,0,0,5,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85319⟩, True.intro⟩, step85320⟩, step85321⟩, True.intro⟩, step85322⟩, step85323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18543 : Forces 13 101 8 [1,6,0,4,0,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41126⟩, True.intro⟩, step41127⟩, step41128⟩, True.intro⟩, step41129⟩, step41130⟩, True.intro⟩, step41131⟩, True.intro⟩
  decide +kernel

theorem step8546 : Forces 13 101 7 [1,6,0,4,0,0,5,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18543
  decide +kernel

theorem step8547 : Forces 13 101 7 [1,0,6,4,0,0,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(171,p 0xc98b51964c41caa241481ca3162882),(186,p 0xc98b51964c41c9a239481ca3162882),(586,p 0xc98b51954941c89e394814a3122082),(43,p 0xc98b51544841c89e314814a3122082),(500,p 0x64c5a8aa2420e3cb14a4122082),(185,p 0x64c5a8890838f14a50a1082)] ?_
  decide +kernel

theorem step8548 : Forces 13 101 7 [1,0,0,4,6,0,5,0,0,3,0,2] [] Required := by
  refine priced 10000 [(99,p 0xc98b51964c41c99062883105962882),(891,p 0xc98b51954a41c89062873105962882),(99,p 0xc98b51954a41c88e62873105922082),(396,p 0x64c5a8aa2420e3c631438a1082),(347,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step18544 : Forces 13 101 8 [1,0,0,4,0,6,5,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step85324 : Forces 13 101 10 [1,7,0,4,0,6,5,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85325 : Forces 13 101 10 [1,7,9,4,0,6,5,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85326 : Forces 13 101 10 [1,7,0,4,9,6,5,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step146618 : Forces 13 101 11 [1,7,0,4,0,6,5,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146619 : Forces 13 101 11 [1,7,10,4,0,6,5,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step146620 : Forces 13 101 11 [1,7,0,4,10,6,5,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step146621 : Forces 13 101 11 [1,7,0,4,0,6,5,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step448223 : Forces 13 101 17 [1,7,0,4,0,6,5,9,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step448224 : Forces 13 101 17 [1,7,16,4,0,6,5,9,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step448225 : Forces 13 101 17 [1,7,0,4,16,6,5,9,0,3,10,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step448226 : Forces 13 101 17 [1,7,0,4,0,6,5,9,16,3,10,2] [] Required := by
  refine priced 11 [(1,p 0x2241482c518828c2)] ?_
  decide +kernel

theorem step441221 : Forces 13 101 16 [1,7,0,4,0,6,5,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step448223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448224⟩, True.intro⟩, step448225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424102 : Forces 13 101 15 [1,7,0,4,0,6,5,9,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441221
  decide +kernel

theorem step387382 : Forces 13 101 14 [1,7,0,4,0,6,5,9,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step424102
  decide +kernel

theorem step318339 : Forces 13 101 13 [1,7,0,4,0,6,5,9,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387382
  decide +kernel

theorem step225044 : Forces 13 101 12 [1,7,0,4,0,6,5,9,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318339
  decide +kernel

theorem step146622 : Forces 13 101 11 [1,7,0,4,0,6,5,9,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step225044
  decide +kernel

theorem step85327 : Forces 13 101 10 [1,7,0,4,0,6,5,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146619⟩, True.intro⟩, step146620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146621⟩, True.intro⟩, step146622⟩, True.intro⟩
  decide +kernel

theorem step85328 : Forces 13 101 10 [1,7,0,4,0,6,5,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step85329 : Forces 13 101 10 [1,7,0,4,0,6,5,0,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41132 : Forces 13 101 9 [1,7,0,4,0,6,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85325⟩, True.intro⟩, step85326⟩, True.intro⟩, True.intro⟩, step85327⟩, step85328⟩, True.intro⟩, step85329⟩, True.intro⟩
  decide +kernel

theorem step18545 : Forces 13 101 8 [1,7,0,4,0,6,5,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41132
  decide +kernel

theorem step18546 : Forces 13 101 8 [1,0,7,4,0,6,5,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step18547 : Forces 13 101 8 [1,0,0,4,7,6,5,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 11 ?_
  decide +kernel

theorem step18548 : Forces 13 101 8 [1,0,0,4,0,6,5,7,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18549 : Forces 13 101 8 [1,0,0,4,0,6,5,0,7,3,0,2] [] Required := by
  refine priced 9999 [(244,p 0x64c5a862d264a41c520c4472905922082),(976,p 0x64c5a862d254941c420c3c72905922082),(243,p 0x64c5a862d24c941c420c3c62904922082)] ?_
  decide +kernel

theorem step18550 : Forces 13 101 8 [1,0,0,4,0,6,5,0,0,3,7,2] [] Required := by
  refine priced 9998 [(82,p 0x1964c41c5a0c4482907962882),(1229,p 0x1954941c420c3c72905922082),(164,p 0x26890838529448a1082),(164,p 0x890838529438a1082),(656,p 0x21080a1082)] ?_
  decide +kernel

theorem step8549 : Forces 13 101 7 [1,0,0,4,0,6,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18545⟩, step18546⟩, True.intro⟩, step18547⟩, True.intro⟩, True.intro⟩, step18548⟩, step18549⟩, True.intro⟩, step18550⟩, True.intro⟩
  decide +kernel

theorem step18551 : Forces 13 101 8 [1,0,0,4,0,0,5,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step85330 : Forces 13 101 10 [1,7,0,4,0,0,5,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85331 : Forces 13 101 10 [1,7,9,4,0,0,5,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step85332 : Forces 13 101 10 [1,7,0,4,9,0,5,6,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step146623 : Forces 13 101 11 [1,7,0,4,0,9,5,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146624 : Forces 13 101 11 [1,7,10,4,0,9,5,6,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step146625 : Forces 13 101 11 [1,7,0,4,10,9,5,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step146626 : Forces 13 101 11 [1,7,0,4,0,9,5,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146627 : Forces 13 101 11 [1,7,0,4,0,9,5,6,0,3,10,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e292622414834518828c2),(715,p 0x2c529018c6),(2142,p 0x18c6)] ?_
  decide +kernel

theorem step85333 : Forces 13 101 10 [1,7,0,4,0,9,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146624⟩, True.intro⟩, step146625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146626⟩, True.intro⟩, step146627⟩, True.intro⟩
  decide +kernel

theorem step85334 : Forces 13 101 10 [1,7,0,4,0,0,5,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step85335 : Forces 13 101 10 [1,7,0,4,0,0,5,6,0,3,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step41133 : Forces 13 101 9 [1,7,0,4,0,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85331⟩, True.intro⟩, step85332⟩, step85333⟩, True.intro⟩, True.intro⟩, step85334⟩, True.intro⟩, step85335⟩, True.intro⟩
  decide +kernel

theorem step18552 : Forces 13 101 8 [1,7,0,4,0,0,5,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41133
  decide +kernel

theorem step18553 : Forces 13 101 8 [1,0,7,4,0,0,5,6,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step18554 : Forces 13 101 8 [1,0,0,4,7,0,5,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step18555 : Forces 13 101 8 [1,0,0,4,0,7,5,6,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18556 : Forces 13 101 8 [1,0,0,4,0,0,5,6,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step18557 : Forces 13 101 8 [1,0,0,4,0,0,5,6,0,3,7,2] [] Required := by
  refine priced 9998 [(417,p 0x1931281893914472906962882),(416,p 0x1931281893914472905962882),(417,p 0x3c529448a1082),(833,p 0x3c529438a1082),(417,p 0x631838a1082)] ?_
  decide +kernel

theorem step8550 : Forces 13 101 7 [1,0,0,4,0,0,5,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18552⟩, step18553⟩, True.intro⟩, step18554⟩, step18555⟩, True.intro⟩, True.intro⟩, step18556⟩, True.intro⟩, step18557⟩, True.intro⟩
  decide +kernel

theorem step8551 : Forces 13 101 7 [1,0,0,4,0,0,5,0,6,3,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8552 : Forces 13 101 7 [1,0,0,4,0,0,5,0,0,3,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step3259 : Forces 13 101 6 [1,0,0,4,0,0,5,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8546⟩, step8547⟩, True.intro⟩, step8548⟩, step8549⟩, True.intro⟩, step8550⟩, step8551⟩, True.intro⟩, step8552⟩, True.intro⟩
  decide +kernel

end Pure13L101
