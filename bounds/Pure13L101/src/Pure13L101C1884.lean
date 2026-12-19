import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45872 : Forces 13 101 9 [3,1,0,5,0,7,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step45873 : Forces 13 101 9 [3,1,8,5,0,7,6,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step45874 : Forces 13 101 9 [3,1,0,5,8,7,6,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step94116 : Forces 13 101 10 [3,1,0,5,0,7,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94117 : Forces 13 101 10 [3,1,9,5,0,7,6,8,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step94118 : Forces 13 101 10 [3,1,0,5,9,7,6,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step94119 : Forces 13 101 10 [3,1,0,5,0,7,6,8,9,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step158232 : Forces 13 101 11 [3,1,0,5,0,7,6,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158233 : Forces 13 101 11 [3,1,10,5,0,7,6,8,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step158234 : Forces 13 101 11 [3,1,0,5,10,7,6,8,0,9,0,2] [] Required := by
  refine priced 10000 [(294,p 0xc98b51931281493894984a4a34518828c2),(588,p 0x3262d464b4a04a4e2c518828c2),(589,p 0x19316a2a4a501c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step158235 : Forces 13 101 11 [3,1,0,5,0,7,6,8,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step158236 : Forces 13 101 11 [3,1,0,5,0,7,6,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94120 : Forces 13 101 10 [3,1,0,5,0,7,6,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step158232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158233⟩, True.intro⟩, step158234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158235⟩, True.intro⟩, step158236⟩, True.intro⟩
  decide +kernel

theorem step158237 : Forces 13 101 11 [3,1,0,5,0,7,6,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step158238 : Forces 13 101 11 [3,1,10,5,0,7,6,8,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158239 : Forces 13 101 11 [3,1,0,5,10,7,6,8,0,0,9,2] [] Required := by
  refine priced 10002 [(385,p 0x32c98940b49c4a4c34618828c2),(769,p 0x195ca4a04a4e24418820c2),(384,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step158240 : Forces 13 101 11 [3,1,0,5,0,7,6,8,10,0,9,2] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step158241 : Forces 13 101 11 [3,1,0,5,0,7,6,8,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94121 : Forces 13 101 10 [3,1,0,5,0,7,6,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step158237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158238⟩, True.intro⟩, step158239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158240⟩, step158241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45875 : Forces 13 101 9 [3,1,0,5,0,7,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step94116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94117⟩, True.intro⟩, step94118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94119⟩, step94120⟩, step94121⟩, True.intro⟩
  decide +kernel

theorem step45876 : Forces 13 101 9 [3,1,0,5,0,7,6,0,8,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94122 : Forces 13 101 10 [3,1,0,5,0,7,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94123 : Forces 13 101 10 [3,1,9,5,0,7,6,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step94124 : Forces 13 101 10 [3,1,0,5,9,7,6,0,0,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step158242 : Forces 13 101 11 [3,1,0,5,0,7,6,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158243 : Forces 13 101 11 [3,1,10,5,0,7,6,9,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158244 : Forces 13 101 11 [3,1,0,5,10,7,6,9,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158245 : Forces 13 101 11 [3,1,0,5,0,7,6,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step241643 : Forces 13 101 12 [3,1,0,5,0,7,6,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241644 : Forces 13 101 12 [3,1,11,5,0,7,6,9,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241645 : Forces 13 101 12 [3,1,0,5,11,7,6,9,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step241646 : Forces 13 101 12 [3,1,0,5,0,7,6,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step158246 : Forces 13 101 11 [3,1,0,5,0,7,6,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step241643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241644⟩, True.intro⟩, step241645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94125 : Forces 13 101 10 [3,1,0,5,0,7,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step158242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158243⟩, True.intro⟩, step158244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158245⟩, True.intro⟩, step158246⟩, True.intro⟩
  decide +kernel

theorem step94126 : Forces 13 101 10 [3,1,0,5,0,7,6,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158247 : Forces 13 101 11 [3,1,0,5,0,7,6,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158248 : Forces 13 101 11 [3,1,10,5,0,7,6,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158249 : Forces 13 101 11 [3,1,0,5,10,7,6,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step337161 : Forces 13 101 13 [3,1,0,5,0,7,6,10,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337162 : Forces 13 101 13 [3,1,12,5,0,7,6,10,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337163 : Forces 13 101 13 [3,1,0,5,12,7,6,10,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step337164 : Forces 13 101 13 [3,1,0,5,0,7,6,10,12,8,9,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step241647 : Forces 13 101 12 [3,1,0,5,0,7,6,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step337161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337162⟩, True.intro⟩, step337163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158250 : Forces 13 101 11 [3,1,0,5,0,7,6,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step241647
  decide +kernel

theorem step158251 : Forces 13 101 11 [3,1,0,5,0,7,6,0,10,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94127 : Forces 13 101 10 [3,1,0,5,0,7,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step158247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158248⟩, True.intro⟩, step158249⟩, True.intro⟩, True.intro⟩, step158250⟩, step158251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45877 : Forces 13 101 9 [3,1,0,5,0,7,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step94122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94123⟩, True.intro⟩, step94124⟩, True.intro⟩, True.intro⟩, step94125⟩, step94126⟩, True.intro⟩, step94127⟩, True.intro⟩
  decide +kernel

theorem step94128 : Forces 13 101 10 [3,1,0,5,0,7,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94129 : Forces 13 101 10 [3,1,9,5,0,7,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94130 : Forces 13 101 10 [3,1,0,5,9,7,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x6574c941c420c24418820c2),(1666,p 0xaa64210)] ?_
  decide +kernel

theorem step241648 : Forces 13 101 12 [3,1,0,5,0,7,6,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241649 : Forces 13 101 12 [3,1,11,5,0,7,6,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step241650 : Forces 13 101 12 [3,1,0,5,11,7,6,9,0,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x659312818938a4984a4a3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step337165 : Forces 13 101 13 [3,1,0,5,0,7,6,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337166 : Forces 13 101 13 [3,1,12,5,0,7,6,9,11,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step337167 : Forces 13 101 13 [3,1,0,5,12,7,6,9,11,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step337168 : Forces 13 101 13 [3,1,0,5,0,7,6,9,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step241651 : Forces 13 101 12 [3,1,0,5,0,7,6,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step337165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337166⟩, True.intro⟩, step337167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337169 : Forces 13 101 13 [3,1,0,5,0,7,6,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337170 : Forces 13 101 13 [3,1,12,5,0,7,6,9,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337171 : Forces 13 101 13 [3,1,0,5,12,7,6,9,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step337172 : Forces 13 101 13 [3,1,0,5,0,7,6,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241652 : Forces 13 101 12 [3,1,0,5,0,7,6,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step337169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337170⟩, True.intro⟩, step337171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158252 : Forces 13 101 11 [3,1,0,5,0,7,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step241648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241649⟩, True.intro⟩, step241650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241651⟩, step241652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94131 : Forces 13 101 10 [3,1,0,5,0,7,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158252
  decide +kernel

theorem step241653 : Forces 13 101 12 [3,1,0,5,0,7,6,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241654 : Forces 13 101 12 [3,1,11,5,0,7,6,0,9,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step241655 : Forces 13 101 12 [3,1,0,5,11,7,6,0,9,0,8,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step337173 : Forces 13 101 13 [3,1,0,5,0,7,6,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337174 : Forces 13 101 13 [3,1,12,5,0,7,6,11,9,0,8,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337175 : Forces 13 101 13 [3,1,0,5,12,7,6,11,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337176 : Forces 13 101 13 [3,1,0,5,0,7,6,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step241656 : Forces 13 101 12 [3,1,0,5,0,7,6,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step337173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337174⟩, True.intro⟩, step337175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241657 : Forces 13 101 12 [3,1,0,5,0,7,6,0,9,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158253 : Forces 13 101 11 [3,1,0,5,0,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step241653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241654⟩, True.intro⟩, step241655⟩, True.intro⟩, True.intro⟩, step241656⟩, True.intro⟩, step241657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94132 : Forces 13 101 10 [3,1,0,5,0,7,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158253
  decide +kernel

theorem step241658 : Forces 13 101 12 [3,1,0,5,0,7,6,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step241659 : Forces 13 101 12 [3,1,11,5,0,7,6,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step337177 : Forces 13 101 13 [3,1,0,5,11,7,6,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step337178 : Forces 13 101 13 [3,1,12,5,11,7,6,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337179 : Forces 13 101 13 [3,1,0,5,11,7,6,12,0,9,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step337180 : Forces 13 101 13 [3,1,0,5,11,7,6,0,12,9,8,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step241660 : Forces 13 101 12 [3,1,0,5,11,7,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step337177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337179⟩, step337180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241661 : Forces 13 101 12 [3,1,0,5,0,7,6,11,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step241662 : Forces 13 101 12 [3,1,0,5,0,7,6,0,11,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158254 : Forces 13 101 11 [3,1,0,5,0,7,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step241658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241659⟩, True.intro⟩, step241660⟩, True.intro⟩, True.intro⟩, step241661⟩, step241662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94133 : Forces 13 101 10 [3,1,0,5,0,7,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158254
  decide +kernel

theorem step45878 : Forces 13 101 9 [3,1,0,5,0,7,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94129⟩, True.intro⟩, step94130⟩, True.intro⟩, True.intro⟩, step94131⟩, step94132⟩, step94133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20206 : Forces 13 101 8 [3,1,0,5,0,7,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step45872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45873⟩, True.intro⟩, step45874⟩, True.intro⟩, True.intro⟩, step45875⟩, step45876⟩, step45877⟩, step45878⟩, True.intro⟩
  decide +kernel

theorem step45879 : Forces 13 101 9 [3,1,0,5,0,0,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step45880 : Forces 13 101 9 [3,1,8,5,0,0,6,7,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step45881 : Forces 13 101 9 [3,1,0,5,8,0,6,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step94134 : Forces 13 101 10 [3,1,0,5,0,8,6,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94135 : Forces 13 101 10 [3,1,9,5,0,8,6,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step94136 : Forces 13 101 10 [3,1,0,5,9,8,6,7,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step94137 : Forces 13 101 10 [3,1,0,5,0,8,6,7,9,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step158255 : Forces 13 101 11 [3,1,0,5,0,8,6,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158256 : Forces 13 101 11 [3,1,10,5,0,8,6,7,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step158257 : Forces 13 101 11 [3,1,0,5,10,8,6,7,0,9,0,2] [] Required := by
  refine priced 10000 [(268,p 0x64c5a8c98940c49c524c34518828c2),(17,p 0x64c5a8c98940949c4a4c34518828c2),(453,p 0x64c5a8c98940949c4a4c2c518828c2),(17,p 0x19316a3262502c518828c2),(470,p 0x19316a2a4a5024418820c2),(25,p 0x19316a1220c4),(59,p 0x3262d4)] ?_
  decide +kernel

theorem step158258 : Forces 13 101 11 [3,1,0,5,0,8,6,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step158259 : Forces 13 101 11 [3,1,0,5,0,8,6,7,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94138 : Forces 13 101 10 [3,1,0,5,0,8,6,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step158255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158256⟩, True.intro⟩, step158257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158258⟩, True.intro⟩, step158259⟩, True.intro⟩
  decide +kernel

theorem step158260 : Forces 13 101 11 [3,1,0,5,0,8,6,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step158261 : Forces 13 101 11 [3,1,10,5,0,8,6,7,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158262 : Forces 13 101 11 [3,1,0,5,10,8,6,7,0,0,9,2] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step158263 : Forces 13 101 11 [3,1,0,5,0,8,6,7,10,0,9,2] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step158264 : Forces 13 101 11 [3,1,0,5,0,8,6,7,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94139 : Forces 13 101 10 [3,1,0,5,0,8,6,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step158260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158261⟩, True.intro⟩, step158262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158263⟩, step158264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45882 : Forces 13 101 9 [3,1,0,5,0,8,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step94134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94135⟩, True.intro⟩, step94136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94137⟩, step94138⟩, step94139⟩, True.intro⟩
  decide +kernel

theorem step45883 : Forces 13 101 9 [3,1,0,5,0,0,6,7,8,0,0,2] [] Required := by
  refine priced 9997 [(91,p 0x659314918a40c51caa239482c518828c2),(757,p 0x659314916a40a51c9a239482c518828c2),(31,p 0x32c96a48a52099e294824418820c2),(333,p 0x32c94a48a52099e294824418820c2),(30,p 0x32c94a48a520896294824418820c2)] ?_
  decide +kernel

theorem step94140 : Forces 13 101 10 [3,1,0,5,0,0,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94141 : Forces 13 101 10 [3,1,9,5,0,0,6,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step94142 : Forces 13 101 10 [3,1,0,5,9,0,6,7,0,8,0,2] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step158265 : Forces 13 101 11 [3,1,0,5,0,9,6,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158266 : Forces 13 101 11 [3,1,10,5,0,9,6,7,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step158267 : Forces 13 101 11 [3,1,0,5,10,9,6,7,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158268 : Forces 13 101 11 [3,1,0,5,0,9,6,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step241663 : Forces 13 101 12 [3,1,0,5,0,9,6,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241664 : Forces 13 101 12 [3,1,11,5,0,9,6,7,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241665 : Forces 13 101 12 [3,1,0,5,11,9,6,7,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step241666 : Forces 13 101 12 [3,1,0,5,0,9,6,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158269 : Forces 13 101 11 [3,1,0,5,0,9,6,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step241663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241664⟩, True.intro⟩, step241665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94143 : Forces 13 101 10 [3,1,0,5,0,9,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step158265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158266⟩, True.intro⟩, step158267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158268⟩, True.intro⟩, step158269⟩, True.intro⟩
  decide +kernel

theorem step94144 : Forces 13 101 10 [3,1,0,5,0,0,6,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step158270 : Forces 13 101 11 [3,1,0,5,0,0,6,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158271 : Forces 13 101 11 [3,1,10,5,0,0,6,7,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158272 : Forces 13 101 11 [3,1,0,5,10,0,6,7,0,8,9,2] [] Required := by
  refine priced 9999 [(222,p 0x64c4a0524e4c831441882c518828c2),(222,p 0x64c4a0524e44831441882c518828c2),(445,p 0x64a4a0524e44831441882c518828c2),(222,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step337181 : Forces 13 101 13 [3,1,0,5,0,10,6,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337182 : Forces 13 101 13 [3,1,12,5,0,10,6,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337183 : Forces 13 101 13 [3,1,0,5,12,10,6,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step337184 : Forces 13 101 13 [3,1,0,5,0,10,6,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241667 : Forces 13 101 12 [3,1,0,5,0,10,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step337181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337182⟩, True.intro⟩, step337183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158273 : Forces 13 101 11 [3,1,0,5,0,10,6,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step241667
  decide +kernel

theorem step158274 : Forces 13 101 11 [3,1,0,5,0,0,6,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step94145 : Forces 13 101 10 [3,1,0,5,0,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step158270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158271⟩, True.intro⟩, step158272⟩, step158273⟩, True.intro⟩, True.intro⟩, step158274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45884 : Forces 13 101 9 [3,1,0,5,0,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step94140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94141⟩, True.intro⟩, step94142⟩, step94143⟩, True.intro⟩, True.intro⟩, step94144⟩, True.intro⟩, step94145⟩, True.intro⟩
  decide +kernel

theorem step94146 : Forces 13 101 10 [3,1,0,5,0,0,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94147 : Forces 13 101 10 [3,1,9,5,0,0,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94148 : Forces 13 101 10 [3,1,0,5,9,0,6,7,0,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step241668 : Forces 13 101 12 [3,1,0,5,0,9,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241669 : Forces 13 101 12 [3,1,11,5,0,9,6,7,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step241670 : Forces 13 101 12 [3,1,0,5,11,9,6,7,0,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step337185 : Forces 13 101 13 [3,1,0,5,0,9,6,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337186 : Forces 13 101 13 [3,1,12,5,0,9,6,7,11,0,8,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337187 : Forces 13 101 13 [3,1,0,5,12,9,6,7,11,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step337188 : Forces 13 101 13 [3,1,0,5,0,9,6,7,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step241671 : Forces 13 101 12 [3,1,0,5,0,9,6,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step337185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337186⟩, True.intro⟩, step337187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337189 : Forces 13 101 13 [3,1,0,5,0,9,6,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337190 : Forces 13 101 13 [3,1,12,5,0,9,6,7,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337191 : Forces 13 101 13 [3,1,0,5,12,9,6,7,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step337192 : Forces 13 101 13 [3,1,0,5,0,9,6,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step241672 : Forces 13 101 12 [3,1,0,5,0,9,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step337189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337190⟩, True.intro⟩, step337191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158275 : Forces 13 101 11 [3,1,0,5,0,9,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step241668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241669⟩, True.intro⟩, step241670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241671⟩, step241672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94149 : Forces 13 101 10 [3,1,0,5,0,9,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158275
  decide +kernel

theorem step241673 : Forces 13 101 12 [3,1,0,5,0,0,6,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241674 : Forces 13 101 12 [3,1,11,5,0,0,6,7,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241675 : Forces 13 101 12 [3,1,0,5,11,0,6,7,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337193 : Forces 13 101 13 [3,1,0,5,0,11,6,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337194 : Forces 13 101 13 [3,1,12,5,0,11,6,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337195 : Forces 13 101 13 [3,1,0,5,12,11,6,7,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step337196 : Forces 13 101 13 [3,1,0,5,0,11,6,7,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step241676 : Forces 13 101 12 [3,1,0,5,0,11,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step337193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337194⟩, True.intro⟩, step337195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241677 : Forces 13 101 12 [3,1,0,5,0,0,6,7,9,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step158276 : Forces 13 101 11 [3,1,0,5,0,0,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step241673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241674⟩, True.intro⟩, step241675⟩, step241676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94150 : Forces 13 101 10 [3,1,0,5,0,0,6,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158276
  decide +kernel

theorem step241678 : Forces 13 101 12 [3,1,0,5,0,0,6,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241679 : Forces 13 101 12 [3,1,11,5,0,0,6,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step337197 : Forces 13 101 13 [3,1,0,5,11,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337198 : Forces 13 101 13 [3,1,12,5,11,0,6,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step429706 : Forces 13 101 15 [3,1,0,5,11,12,6,7,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429707 : Forces 13 101 15 [3,1,14,5,11,12,6,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step429708 : Forces 13 101 15 [3,1,0,5,11,12,6,7,14,9,8,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step397609 : Forces 13 101 14 [3,1,0,5,11,12,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step429706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337199 : Forces 13 101 13 [3,1,0,5,11,12,6,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step397609
  decide +kernel

theorem step337200 : Forces 13 101 13 [3,1,0,5,11,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241680 : Forces 13 101 12 [3,1,0,5,11,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step337197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337198⟩, True.intro⟩, True.intro⟩, step337199⟩, True.intro⟩, True.intro⟩, step337200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241681 : Forces 13 101 12 [3,1,0,5,0,11,6,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step241682 : Forces 13 101 12 [3,1,0,5,0,0,6,7,11,9,8,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step158277 : Forces 13 101 11 [3,1,0,5,0,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step241678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241679⟩, True.intro⟩, step241680⟩, step241681⟩, True.intro⟩, True.intro⟩, step241682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94151 : Forces 13 101 10 [3,1,0,5,0,0,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158277
  decide +kernel

theorem step45885 : Forces 13 101 9 [3,1,0,5,0,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step94146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94147⟩, True.intro⟩, step94148⟩, step94149⟩, True.intro⟩, True.intro⟩, step94150⟩, step94151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20207 : Forces 13 101 8 [3,1,0,5,0,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step45879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45880⟩, True.intro⟩, step45881⟩, step45882⟩, True.intro⟩, True.intro⟩, step45883⟩, step45884⟩, step45885⟩, True.intro⟩
  decide +kernel

theorem step45886 : Forces 13 101 9 [3,1,0,5,0,0,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45887 : Forces 13 101 9 [3,1,8,5,0,0,6,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4d11ca40a51852882942),(1,p 0xcb262924c941c89e3148),(1,p 0x3262944c841c79a2948)] ?_
  decide +kernel

theorem step45888 : Forces 13 101 9 [3,1,0,5,8,0,6,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step45889 : Forces 13 101 9 [3,1,0,5,0,8,6,0,7,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45890 : Forces 13 101 9 [3,1,0,5,0,0,6,8,7,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step45891 : Forces 13 101 9 [3,1,0,5,0,0,6,0,7,8,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step94152 : Forces 13 101 10 [3,1,0,5,0,0,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step94153 : Forces 13 101 10 [3,1,9,5,0,0,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94154 : Forces 13 101 10 [3,1,0,5,9,0,6,0,7,0,8,2] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step241683 : Forces 13 101 12 [3,1,0,5,0,9,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241684 : Forces 13 101 12 [3,1,11,5,0,9,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step337201 : Forces 13 101 13 [3,1,0,5,11,9,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337202 : Forces 13 101 13 [3,1,12,5,11,9,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step337203 : Forces 13 101 13 [3,1,0,5,11,9,6,12,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step337204 : Forces 13 101 13 [3,1,0,5,11,9,6,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step241685 : Forces 13 101 12 [3,1,0,5,11,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step337201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337203⟩, True.intro⟩, step337204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337205 : Forces 13 101 13 [3,1,0,5,0,9,6,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337206 : Forces 13 101 13 [3,1,12,5,0,9,6,11,7,0,8,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337207 : Forces 13 101 13 [3,1,0,5,12,9,6,11,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337208 : Forces 13 101 13 [3,1,0,5,0,9,6,11,7,12,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step241686 : Forces 13 101 12 [3,1,0,5,0,9,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step337205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337206⟩, True.intro⟩, step337207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241687 : Forces 13 101 12 [3,1,0,5,0,9,6,0,7,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158278 : Forces 13 101 11 [3,1,0,5,0,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step241683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241684⟩, True.intro⟩, step241685⟩, True.intro⟩, True.intro⟩, step241686⟩, True.intro⟩, step241687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94155 : Forces 13 101 10 [3,1,0,5,0,9,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158278
  decide +kernel

theorem step241688 : Forces 13 101 12 [3,1,0,5,0,0,6,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241689 : Forces 13 101 12 [3,1,11,5,0,0,6,9,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241690 : Forces 13 101 12 [3,1,0,5,11,0,6,9,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337209 : Forces 13 101 13 [3,1,0,5,0,11,6,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337210 : Forces 13 101 13 [3,1,12,5,0,11,6,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337211 : Forces 13 101 13 [3,1,0,5,12,11,6,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step337212 : Forces 13 101 13 [3,1,0,5,0,11,6,9,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step241691 : Forces 13 101 12 [3,1,0,5,0,11,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step337209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337210⟩, True.intro⟩, step337211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241692 : Forces 13 101 12 [3,1,0,5,0,0,6,9,7,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step158279 : Forces 13 101 11 [3,1,0,5,0,0,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step241688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241689⟩, True.intro⟩, step241690⟩, step241691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94156 : Forces 13 101 10 [3,1,0,5,0,0,6,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158279
  decide +kernel

theorem step94157 : Forces 13 101 10 [3,1,0,5,0,0,6,0,7,9,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45892 : Forces 13 101 9 [3,1,0,5,0,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step94152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94153⟩, True.intro⟩, step94154⟩, step94155⟩, True.intro⟩, step94156⟩, True.intro⟩, step94157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20208 : Forces 13 101 8 [3,1,0,5,0,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step45886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45887⟩, True.intro⟩, step45888⟩, step45889⟩, True.intro⟩, step45890⟩, True.intro⟩, step45891⟩, step45892⟩, True.intro⟩
  decide +kernel

end Pure13L101
