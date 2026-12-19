import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2476 : Forces 13 101 6 [1,0,0,0,0,0,0,4,0,2,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a689e5962882),(1,p 0x3262d46494a09a279a4922082),(1,p 0x3262d44c94a089e69638e1882)] ?_
  decide +kernel

theorem step13445 : Forces 13 101 8 [1,5,0,0,0,0,0,4,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step13446 : Forces 13 101 8 [1,5,7,0,0,0,0,4,0,2,0,3] [] Required := by
  refine priced 10002 [(417,p 0xc98b51931282a8a268c41852082902),(416,p 0xc98b51529282289e58a41842082102),(1042,p 0x3262d454a4a08a26962106),(208,p 0x19316a2269a2108)] ?_
  decide +kernel

theorem step29342 : Forces 13 101 9 [1,5,0,7,0,0,0,4,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step29343 : Forces 13 101 9 [1,5,8,7,0,0,0,4,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0aa288e520528c2944),(588,p 0xc98b51729282289e3148),(589,p 0x3262d429292279a2948)] ?_
  decide +kernel

theorem step29344 : Forces 13 101 9 [1,5,0,7,8,0,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62394 : Forces 13 101 10 [1,5,0,7,0,8,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62395 : Forces 13 101 10 [1,5,9,7,0,8,0,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step62396 : Forces 13 101 10 [1,5,0,7,9,8,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step115114 : Forces 13 101 11 [1,5,0,7,0,8,9,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115115 : Forces 13 101 11 [1,5,10,7,0,8,9,4,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step115116 : Forces 13 101 11 [1,5,0,7,10,8,9,4,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step115117 : Forces 13 101 11 [1,5,0,7,0,8,9,4,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step115118 : Forces 13 101 11 [1,5,0,7,0,8,9,4,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62397 : Forces 13 101 10 [1,5,0,7,0,8,9,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115115⟩, True.intro⟩, step115116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115117⟩, True.intro⟩, step115118⟩, True.intro⟩
  decide +kernel

theorem step62398 : Forces 13 101 10 [1,5,0,7,0,8,0,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115119 : Forces 13 101 11 [1,5,0,7,0,8,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115120 : Forces 13 101 11 [1,5,10,7,0,8,0,4,0,2,9,3] [] Required := by
  refine priced 10001 [(833,p 0xc96941120e61e3148),(834,p 0xb94941120e61a3148),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step359151 : Forces 13 101 14 [1,5,0,7,10,8,0,4,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359152 : Forces 13 101 14 [1,5,13,7,10,8,0,4,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step359153 : Forces 13 101 14 [1,5,0,7,10,8,13,4,0,2,9,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step359154 : Forces 13 101 14 [1,5,0,7,10,8,0,4,13,2,9,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step270640 : Forces 13 101 13 [1,5,0,7,10,8,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step359151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359153⟩, True.intro⟩, step359154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182865 : Forces 13 101 12 [1,5,0,7,10,8,0,4,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270640
  decide +kernel

theorem step115121 : Forces 13 101 11 [1,5,0,7,10,8,0,4,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182865
  decide +kernel

theorem step115122 : Forces 13 101 11 [1,5,0,7,0,8,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115123 : Forces 13 101 11 [1,5,0,7,0,8,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62399 : Forces 13 101 10 [1,5,0,7,0,8,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115120⟩, True.intro⟩, step115121⟩, True.intro⟩, step115122⟩, True.intro⟩, step115123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29345 : Forces 13 101 9 [1,5,0,7,0,8,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62395⟩, True.intro⟩, step62396⟩, True.intro⟩, step62397⟩, True.intro⟩, step62398⟩, True.intro⟩, step62399⟩, True.intro⟩
  decide +kernel

theorem step62400 : Forces 13 101 10 [1,5,0,7,0,0,8,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62401 : Forces 13 101 10 [1,5,9,7,0,0,8,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a089a2948)] ?_
  decide +kernel

theorem step62402 : Forces 13 101 10 [1,5,0,7,9,0,8,4,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step115124 : Forces 13 101 11 [1,5,0,7,0,9,8,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115125 : Forces 13 101 11 [1,5,10,7,0,9,8,4,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step115126 : Forces 13 101 11 [1,5,0,7,10,9,8,4,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step115127 : Forces 13 101 11 [1,5,0,7,0,9,8,4,10,2,0,3] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step115128 : Forces 13 101 11 [1,5,0,7,0,9,8,4,0,2,10,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step62403 : Forces 13 101 10 [1,5,0,7,0,9,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115125⟩, True.intro⟩, step115126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115127⟩, True.intro⟩, step115128⟩, True.intro⟩
  decide +kernel

theorem step62404 : Forces 13 101 10 [1,5,0,7,0,0,8,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step62405 : Forces 13 101 10 [1,5,0,7,0,0,8,4,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29346 : Forces 13 101 9 [1,5,0,7,0,0,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62401⟩, True.intro⟩, step62402⟩, step62403⟩, True.intro⟩, True.intro⟩, step62404⟩, True.intro⟩, step62405⟩, True.intro⟩
  decide +kernel

theorem step29347 : Forces 13 101 9 [1,5,0,7,0,0,0,4,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step62406 : Forces 13 101 10 [1,5,0,7,0,0,0,4,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62407 : Forces 13 101 10 [1,5,9,7,0,0,0,4,0,2,8,3] [] Required := by
  refine priced 9999 [(588,p 0x1931282689a2948),(2353,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step62408 : Forces 13 101 10 [1,5,0,7,9,0,0,4,0,2,8,3] [] Required := by
  refine priced 10001 [(741,p 0xc98941544831439882c518828c2),(370,p 0xc96941144731431882c518828c2),(1482,p 0x1e318c),(370,p 0x318c)] ?_
  decide +kernel

theorem step270641 : Forces 13 101 13 [1,5,0,7,0,9,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270642 : Forces 13 101 13 [1,5,12,7,0,9,0,4,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step409182 : Forces 13 101 15 [1,5,0,7,12,9,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409183 : Forces 13 101 15 [1,5,14,7,12,9,0,4,0,2,8,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step434384 : Forces 13 101 16 [1,5,0,7,12,9,14,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434385 : Forces 13 101 16 [1,5,15,7,12,9,14,4,0,2,8,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step434386 : Forces 13 101 16 [1,5,0,7,12,9,14,4,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409184 : Forces 13 101 15 [1,5,0,7,12,9,14,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409185 : Forces 13 101 15 [1,5,0,7,12,9,0,4,14,2,8,3] [] Required := by
  refine collision 3 6 7 11 28 ?_
  decide +kernel

theorem step359155 : Forces 13 101 14 [1,5,0,7,12,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409184⟩, True.intro⟩, step409185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270643 : Forces 13 101 13 [1,5,0,7,12,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359155
  decide +kernel

theorem step409186 : Forces 13 101 15 [1,5,0,7,0,9,12,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409187 : Forces 13 101 15 [1,5,14,7,0,9,12,4,0,2,8,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step409188 : Forces 13 101 15 [1,5,0,7,14,9,12,4,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409189 : Forces 13 101 15 [1,5,0,7,0,9,12,4,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359156 : Forces 13 101 14 [1,5,0,7,0,9,12,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409187⟩, True.intro⟩, step409188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270644 : Forces 13 101 13 [1,5,0,7,0,9,12,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359156
  decide +kernel

theorem step270645 : Forces 13 101 13 [1,5,0,7,0,9,0,4,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182866 : Forces 13 101 12 [1,5,0,7,0,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270642⟩, True.intro⟩, step270643⟩, True.intro⟩, step270644⟩, True.intro⟩, step270645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115129 : Forces 13 101 11 [1,5,0,7,0,9,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182866
  decide +kernel

theorem step62409 : Forces 13 101 10 [1,5,0,7,0,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115129
  decide +kernel

theorem step62410 : Forces 13 101 10 [1,5,0,7,0,0,9,4,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62411 : Forces 13 101 10 [1,5,0,7,0,0,0,4,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29348 : Forces 13 101 9 [1,5,0,7,0,0,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step62406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62407⟩, True.intro⟩, step62408⟩, step62409⟩, step62410⟩, True.intro⟩, step62411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13447 : Forces 13 101 8 [1,5,0,7,0,0,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step29342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29343⟩, True.intro⟩, step29344⟩, step29345⟩, step29346⟩, True.intro⟩, step29347⟩, True.intro⟩, step29348⟩, True.intro⟩
  decide +kernel

theorem step29349 : Forces 13 101 9 [1,5,0,0,7,0,0,4,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62412 : Forces 13 101 10 [1,5,8,0,7,0,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step62413 : Forces 13 101 10 [1,5,8,9,7,0,0,4,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step115130 : Forces 13 101 11 [1,5,8,0,7,9,0,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115131 : Forces 13 101 11 [1,5,8,10,7,9,0,4,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step115132 : Forces 13 101 11 [1,5,8,0,7,9,10,4,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step115133 : Forces 13 101 11 [1,5,8,0,7,9,0,4,10,2,0,3] [] Required := by
  refine collision 4 6 7 10 16 ?_
  decide +kernel

theorem step115134 : Forces 13 101 11 [1,5,8,0,7,9,0,4,0,2,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62414 : Forces 13 101 10 [1,5,8,0,7,9,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115131⟩, True.intro⟩, True.intro⟩, step115132⟩, True.intro⟩, step115133⟩, True.intro⟩, step115134⟩, True.intro⟩
  decide +kernel

theorem step62415 : Forces 13 101 10 [1,5,8,0,7,0,9,4,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step62416 : Forces 13 101 10 [1,5,8,0,7,0,0,4,9,2,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step62417 : Forces 13 101 10 [1,5,8,0,7,0,0,4,0,2,9,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step29350 : Forces 13 101 9 [1,5,8,0,7,0,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62413⟩, True.intro⟩, step62414⟩, step62415⟩, True.intro⟩, step62416⟩, True.intro⟩, step62417⟩, True.intro⟩
  decide +kernel

theorem step29351 : Forces 13 101 9 [1,5,0,8,7,0,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62418 : Forces 13 101 10 [1,5,0,0,7,8,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step62419 : Forces 13 101 10 [1,5,9,0,7,8,0,4,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step62420 : Forces 13 101 10 [1,5,0,9,7,8,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step62421 : Forces 13 101 10 [1,5,0,0,7,8,9,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62422 : Forces 13 101 10 [1,5,0,0,7,8,0,4,9,2,0,3] [] Required := by
  refine collision 4 6 7 10 15 ?_
  decide +kernel

theorem step115135 : Forces 13 101 11 [1,5,0,0,7,8,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115136 : Forces 13 101 11 [1,5,10,0,7,8,0,4,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step359157 : Forces 13 101 14 [1,5,0,10,7,8,0,4,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359158 : Forces 13 101 14 [1,5,13,10,7,8,0,4,0,2,9,3] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step359159 : Forces 13 101 14 [1,5,0,10,7,8,13,4,0,2,9,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step359160 : Forces 13 101 14 [1,5,0,10,7,8,0,4,13,2,9,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step270646 : Forces 13 101 13 [1,5,0,10,7,8,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step359157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359159⟩, True.intro⟩, step359160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182867 : Forces 13 101 12 [1,5,0,10,7,8,0,4,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270646
  decide +kernel

theorem step115137 : Forces 13 101 11 [1,5,0,10,7,8,0,4,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182867
  decide +kernel

theorem step115138 : Forces 13 101 11 [1,5,0,0,7,8,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115139 : Forces 13 101 11 [1,5,0,0,7,8,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62423 : Forces 13 101 10 [1,5,0,0,7,8,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115136⟩, step115137⟩, True.intro⟩, True.intro⟩, step115138⟩, True.intro⟩, step115139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29352 : Forces 13 101 9 [1,5,0,0,7,8,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62419⟩, step62420⟩, True.intro⟩, True.intro⟩, step62421⟩, True.intro⟩, step62422⟩, True.intro⟩, step62423⟩, True.intro⟩
  decide +kernel

theorem step62424 : Forces 13 101 10 [1,5,0,0,7,0,8,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115140 : Forces 13 101 11 [1,5,9,0,7,0,8,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step115141 : Forces 13 101 11 [1,5,9,10,7,0,8,4,0,2,0,3] [] Required := by
  refine priced 10000 [(385,p 0x3262d464c4a0524e4c83143188),(1153,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step115142 : Forces 13 101 11 [1,5,9,0,7,10,8,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step115143 : Forces 13 101 11 [1,5,9,0,7,0,8,4,10,2,0,3] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step115144 : Forces 13 101 11 [1,5,9,0,7,0,8,4,0,2,10,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step62425 : Forces 13 101 10 [1,5,9,0,7,0,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115141⟩, True.intro⟩, step115142⟩, True.intro⟩, True.intro⟩, step115143⟩, True.intro⟩, step115144⟩, True.intro⟩
  decide +kernel

theorem step62426 : Forces 13 101 10 [1,5,0,9,7,0,8,4,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62427 : Forces 13 101 10 [1,5,0,0,7,9,8,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62428 : Forces 13 101 10 [1,5,0,0,7,0,8,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step62429 : Forces 13 101 10 [1,5,0,0,7,0,8,4,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29353 : Forces 13 101 9 [1,5,0,0,7,0,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62425⟩, step62426⟩, True.intro⟩, step62427⟩, True.intro⟩, True.intro⟩, step62428⟩, True.intro⟩, step62429⟩, True.intro⟩
  decide +kernel

theorem step29354 : Forces 13 101 9 [1,5,0,0,7,0,0,4,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62430 : Forces 13 101 10 [1,5,0,0,7,0,0,4,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62431 : Forces 13 101 10 [1,5,9,0,7,0,0,4,0,2,8,3] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(556,p 0xa9294113463142108),(1111,p 0x113463142108)] ?_
  decide +kernel

theorem step62432 : Forces 13 101 10 [1,5,0,9,7,0,0,4,0,2,8,3] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834518828c2),(334,p 0xc989415448314398834518828c2),(333,p 0xc98941544831439882c518828c2),(333,p 0x44631818c6),(667,p 0x318c)] ?_
  decide +kernel

theorem step270647 : Forces 13 101 13 [1,5,0,0,7,9,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step409190 : Forces 13 101 15 [1,5,12,0,7,9,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step434387 : Forces 13 101 16 [1,5,12,14,7,9,0,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434388 : Forces 13 101 16 [1,5,12,14,7,9,15,4,0,2,8,3] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step434389 : Forces 13 101 16 [1,5,12,14,7,9,0,4,15,2,8,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step409191 : Forces 13 101 15 [1,5,12,14,7,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434388⟩, True.intro⟩, step434389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409192 : Forces 13 101 15 [1,5,12,0,7,9,14,4,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409193 : Forces 13 101 15 [1,5,12,0,7,9,0,4,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359161 : Forces 13 101 14 [1,5,12,0,7,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409191⟩, True.intro⟩, True.intro⟩, step409192⟩, True.intro⟩, step409193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270648 : Forces 13 101 13 [1,5,12,0,7,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359161
  decide +kernel

theorem step409194 : Forces 13 101 15 [1,5,0,12,7,9,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409195 : Forces 13 101 15 [1,5,14,12,7,9,0,4,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step434390 : Forces 13 101 16 [1,5,0,12,7,9,14,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434391 : Forces 13 101 16 [1,5,15,12,7,9,14,4,0,2,8,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step434392 : Forces 13 101 16 [1,5,0,12,7,9,14,4,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409196 : Forces 13 101 15 [1,5,0,12,7,9,14,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409197 : Forces 13 101 15 [1,5,0,12,7,9,0,4,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359162 : Forces 13 101 14 [1,5,0,12,7,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409196⟩, True.intro⟩, step409197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270649 : Forces 13 101 13 [1,5,0,12,7,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359162
  decide +kernel

theorem step270650 : Forces 13 101 13 [1,5,0,0,7,9,12,4,0,2,8,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step270651 : Forces 13 101 13 [1,5,0,0,7,9,0,4,12,2,8,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step182868 : Forces 13 101 12 [1,5,0,0,7,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270648⟩, step270649⟩, True.intro⟩, True.intro⟩, step270650⟩, True.intro⟩, step270651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115145 : Forces 13 101 11 [1,5,0,0,7,9,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182868
  decide +kernel

theorem step62433 : Forces 13 101 10 [1,5,0,0,7,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115145
  decide +kernel

theorem step62434 : Forces 13 101 10 [1,5,0,0,7,0,9,4,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62435 : Forces 13 101 10 [1,5,0,0,7,0,0,4,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29355 : Forces 13 101 9 [1,5,0,0,7,0,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step62430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62431⟩, step62432⟩, True.intro⟩, step62433⟩, step62434⟩, True.intro⟩, step62435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13448 : Forces 13 101 8 [1,5,0,0,7,0,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step29349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29350⟩, step29351⟩, True.intro⟩, step29352⟩, step29353⟩, True.intro⟩, step29354⟩, True.intro⟩, step29355⟩, True.intro⟩
  decide +kernel

theorem step29356 : Forces 13 101 9 [1,5,0,0,0,7,0,4,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62436 : Forces 13 101 10 [1,5,8,0,0,7,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step62437 : Forces 13 101 10 [1,5,8,9,0,7,0,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step115146 : Forces 13 101 11 [1,5,8,0,9,7,0,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115147 : Forces 13 101 11 [1,5,8,10,9,7,0,4,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step115148 : Forces 13 101 11 [1,5,8,0,9,7,10,4,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step115149 : Forces 13 101 11 [1,5,8,0,9,7,0,4,10,2,0,3] [] Required := by
  refine collision 4 6 7 10 16 ?_
  decide +kernel

theorem step115150 : Forces 13 101 11 [1,5,8,0,9,7,0,4,0,2,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62438 : Forces 13 101 10 [1,5,8,0,9,7,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115147⟩, True.intro⟩, True.intro⟩, step115148⟩, True.intro⟩, step115149⟩, True.intro⟩, step115150⟩, True.intro⟩
  decide +kernel

theorem step62439 : Forces 13 101 10 [1,5,8,0,0,7,9,4,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step62440 : Forces 13 101 10 [1,5,8,0,0,7,0,4,9,2,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step62441 : Forces 13 101 10 [1,5,8,0,0,7,0,4,0,2,9,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step29357 : Forces 13 101 9 [1,5,8,0,0,7,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62437⟩, step62438⟩, True.intro⟩, step62439⟩, True.intro⟩, step62440⟩, True.intro⟩, step62441⟩, True.intro⟩
  decide +kernel

theorem step62442 : Forces 13 101 10 [1,5,0,8,0,7,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62443 : Forces 13 101 10 [1,5,9,8,0,7,0,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step62444 : Forces 13 101 10 [1,5,0,8,9,7,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step115151 : Forces 13 101 11 [1,5,0,8,0,7,9,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115152 : Forces 13 101 11 [1,5,10,8,0,7,9,4,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step115153 : Forces 13 101 11 [1,5,0,8,10,7,9,4,0,2,0,3] [] Required := by
  refine priced 10000 [(659,p 0x64c5a8c98940a49c4a4c34518828c2),(110,p 0x3262d454a4a04a4e2c418820c2),(440,p 0x3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step115154 : Forces 13 101 11 [1,5,0,8,0,7,9,4,10,2,0,3] [] Required := by
  refine collision 5 7 7 10 16 ?_
  decide +kernel

theorem step115155 : Forces 13 101 11 [1,5,0,8,0,7,9,4,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62445 : Forces 13 101 10 [1,5,0,8,0,7,9,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115152⟩, True.intro⟩, step115153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115154⟩, True.intro⟩, step115155⟩, True.intro⟩
  decide +kernel

theorem step62446 : Forces 13 101 10 [1,5,0,8,0,7,0,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115156 : Forces 13 101 11 [1,5,0,8,0,7,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115157 : Forces 13 101 11 [1,5,10,8,0,7,0,4,0,2,9,3] [] Required := by
  refine priced 10001 [(833,p 0xc96941120e61e3148),(834,p 0xb94941120e61a3148),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step359163 : Forces 13 101 14 [1,5,0,8,10,7,0,4,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359164 : Forces 13 101 14 [1,5,13,8,10,7,0,4,0,2,9,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step359165 : Forces 13 101 14 [1,5,0,8,10,7,13,4,0,2,9,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step359166 : Forces 13 101 14 [1,5,0,8,10,7,0,4,13,2,9,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step270652 : Forces 13 101 13 [1,5,0,8,10,7,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step359163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359165⟩, True.intro⟩, step359166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182869 : Forces 13 101 12 [1,5,0,8,10,7,0,4,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270652
  decide +kernel

theorem step115158 : Forces 13 101 11 [1,5,0,8,10,7,0,4,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182869
  decide +kernel

theorem step115159 : Forces 13 101 11 [1,5,0,8,0,7,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115160 : Forces 13 101 11 [1,5,0,8,0,7,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62447 : Forces 13 101 10 [1,5,0,8,0,7,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115157⟩, True.intro⟩, step115158⟩, True.intro⟩, step115159⟩, True.intro⟩, step115160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29358 : Forces 13 101 9 [1,5,0,8,0,7,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62443⟩, True.intro⟩, step62444⟩, True.intro⟩, step62445⟩, True.intro⟩, step62446⟩, True.intro⟩, step62447⟩, True.intro⟩
  decide +kernel

theorem step62448 : Forces 13 101 10 [1,5,0,0,8,7,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step62449 : Forces 13 101 10 [1,5,9,0,8,7,0,4,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step62450 : Forces 13 101 10 [1,5,0,9,8,7,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step62451 : Forces 13 101 10 [1,5,0,0,8,7,9,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62452 : Forces 13 101 10 [1,5,0,0,8,7,0,4,9,2,0,3] [] Required := by
  refine collision 4 6 7 10 15 ?_
  decide +kernel

theorem step115161 : Forces 13 101 11 [1,5,0,0,8,7,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115162 : Forces 13 101 11 [1,5,10,0,8,7,0,4,0,2,9,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step359167 : Forces 13 101 14 [1,5,0,10,8,7,0,4,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359168 : Forces 13 101 14 [1,5,13,10,8,7,0,4,0,2,9,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step445306 : Forces 13 101 17 [1,5,0,10,8,7,13,4,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445307 : Forces 13 101 17 [1,5,16,10,8,7,13,4,0,2,9,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step445308 : Forces 13 101 17 [1,5,0,10,8,7,13,4,16,2,9,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step434393 : Forces 13 101 16 [1,5,0,10,8,7,13,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step445306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409198 : Forces 13 101 15 [1,5,0,10,8,7,13,4,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step434393
  decide +kernel

theorem step359169 : Forces 13 101 14 [1,5,0,10,8,7,13,4,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409198
  decide +kernel

theorem step359170 : Forces 13 101 14 [1,5,0,10,8,7,0,4,13,2,9,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step270653 : Forces 13 101 13 [1,5,0,10,8,7,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step359167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359169⟩, True.intro⟩, step359170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182870 : Forces 13 101 12 [1,5,0,10,8,7,0,4,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270653
  decide +kernel

theorem step115163 : Forces 13 101 11 [1,5,0,10,8,7,0,4,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182870
  decide +kernel

theorem step115164 : Forces 13 101 11 [1,5,0,0,8,7,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115165 : Forces 13 101 11 [1,5,0,0,8,7,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62453 : Forces 13 101 10 [1,5,0,0,8,7,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115162⟩, step115163⟩, True.intro⟩, True.intro⟩, step115164⟩, True.intro⟩, step115165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29359 : Forces 13 101 9 [1,5,0,0,8,7,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62449⟩, step62450⟩, True.intro⟩, True.intro⟩, step62451⟩, True.intro⟩, step62452⟩, True.intro⟩, step62453⟩, True.intro⟩
  decide +kernel

theorem step62454 : Forces 13 101 10 [1,5,0,0,0,7,8,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62455 : Forces 13 101 10 [1,5,9,0,0,7,8,4,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step115166 : Forces 13 101 11 [1,5,0,9,0,7,8,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115167 : Forces 13 101 11 [1,5,10,9,0,7,8,4,0,2,0,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step115168 : Forces 13 101 11 [1,5,0,9,10,7,8,4,0,2,0,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step115169 : Forces 13 101 11 [1,5,0,9,0,7,8,4,10,2,0,3] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step115170 : Forces 13 101 11 [1,5,0,9,0,7,8,4,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step62456 : Forces 13 101 10 [1,5,0,9,0,7,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115167⟩, True.intro⟩, step115168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115169⟩, True.intro⟩, step115170⟩, True.intro⟩
  decide +kernel

theorem step62457 : Forces 13 101 10 [1,5,0,0,9,7,8,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62458 : Forces 13 101 10 [1,5,0,0,0,7,8,4,9,2,0,3] [] Required := by
  refine collision 5 7 7 10 15 ?_
  decide +kernel

theorem step62459 : Forces 13 101 10 [1,5,0,0,0,7,8,4,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29360 : Forces 13 101 9 [1,5,0,0,0,7,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62455⟩, step62456⟩, step62457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62458⟩, True.intro⟩, step62459⟩, True.intro⟩
  decide +kernel

theorem step29361 : Forces 13 101 9 [1,5,0,0,0,7,0,4,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62460 : Forces 13 101 10 [1,5,0,0,0,7,0,4,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62461 : Forces 13 101 10 [1,5,9,0,0,7,0,4,0,2,8,3] [] Required := by
  refine priced 16 [(2,p 0xc94941120e61a58841842082102),(1,p 0x2a52504483986922106),(4,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step270654 : Forces 13 101 13 [1,5,0,9,0,7,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270655 : Forces 13 101 13 [1,5,12,9,0,7,0,4,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step409199 : Forces 13 101 15 [1,5,0,9,12,7,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409200 : Forces 13 101 15 [1,5,14,9,12,7,0,4,0,2,8,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step409201 : Forces 13 101 15 [1,5,0,9,12,7,14,4,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409202 : Forces 13 101 15 [1,5,0,9,12,7,0,4,14,2,8,3] [] Required := by
  refine collision 3 6 7 11 28 ?_
  decide +kernel

theorem step359171 : Forces 13 101 14 [1,5,0,9,12,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409201⟩, True.intro⟩, step409202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270656 : Forces 13 101 13 [1,5,0,9,12,7,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359171
  decide +kernel

theorem step409203 : Forces 13 101 15 [1,5,0,9,0,7,12,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409204 : Forces 13 101 15 [1,5,14,9,0,7,12,4,0,2,8,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step409205 : Forces 13 101 15 [1,5,0,9,14,7,12,4,0,2,8,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step409206 : Forces 13 101 15 [1,5,0,9,0,7,12,4,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359172 : Forces 13 101 14 [1,5,0,9,0,7,12,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409204⟩, True.intro⟩, step409205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270657 : Forces 13 101 13 [1,5,0,9,0,7,12,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359172
  decide +kernel

theorem step270658 : Forces 13 101 13 [1,5,0,9,0,7,0,4,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182871 : Forces 13 101 12 [1,5,0,9,0,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270655⟩, True.intro⟩, step270656⟩, True.intro⟩, step270657⟩, True.intro⟩, step270658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115171 : Forces 13 101 11 [1,5,0,9,0,7,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182871
  decide +kernel

theorem step62462 : Forces 13 101 10 [1,5,0,9,0,7,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115171
  decide +kernel

theorem step270659 : Forces 13 101 13 [1,5,0,0,9,7,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step409207 : Forces 13 101 15 [1,5,12,0,9,7,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step434394 : Forces 13 101 16 [1,5,12,14,9,7,0,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434395 : Forces 13 101 16 [1,5,12,14,9,7,15,4,0,2,8,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step434396 : Forces 13 101 16 [1,5,12,14,9,7,0,4,15,2,8,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step409208 : Forces 13 101 15 [1,5,12,14,9,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434395⟩, True.intro⟩, step434396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409209 : Forces 13 101 15 [1,5,12,0,9,7,14,4,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409210 : Forces 13 101 15 [1,5,12,0,9,7,0,4,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359173 : Forces 13 101 14 [1,5,12,0,9,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409208⟩, True.intro⟩, True.intro⟩, step409209⟩, True.intro⟩, step409210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270660 : Forces 13 101 13 [1,5,12,0,9,7,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359173
  decide +kernel

theorem step409211 : Forces 13 101 15 [1,5,0,12,9,7,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434397 : Forces 13 101 16 [1,5,14,12,9,7,0,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434398 : Forces 13 101 16 [1,5,14,12,9,7,15,4,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step434399 : Forces 13 101 16 [1,5,14,12,9,7,0,4,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409212 : Forces 13 101 15 [1,5,14,12,9,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434398⟩, True.intro⟩, step434399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409213 : Forces 13 101 15 [1,5,0,12,9,7,14,4,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409214 : Forces 13 101 15 [1,5,0,12,9,7,0,4,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359174 : Forces 13 101 14 [1,5,0,12,9,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409213⟩, True.intro⟩, step409214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270661 : Forces 13 101 13 [1,5,0,12,9,7,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359174
  decide +kernel

theorem step270662 : Forces 13 101 13 [1,5,0,0,9,7,12,4,0,2,8,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step270663 : Forces 13 101 13 [1,5,0,0,9,7,0,4,12,2,8,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step182872 : Forces 13 101 12 [1,5,0,0,9,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270660⟩, step270661⟩, True.intro⟩, True.intro⟩, step270662⟩, True.intro⟩, step270663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115172 : Forces 13 101 11 [1,5,0,0,9,7,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182872
  decide +kernel

theorem step62463 : Forces 13 101 10 [1,5,0,0,9,7,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115172
  decide +kernel

theorem step62464 : Forces 13 101 10 [1,5,0,0,0,7,9,4,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62465 : Forces 13 101 10 [1,5,0,0,0,7,0,4,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29362 : Forces 13 101 9 [1,5,0,0,0,7,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step62460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62461⟩, step62462⟩, step62463⟩, True.intro⟩, step62464⟩, True.intro⟩, step62465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13449 : Forces 13 101 8 [1,5,0,0,0,7,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step29356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29357⟩, step29358⟩, step29359⟩, True.intro⟩, step29360⟩, True.intro⟩, step29361⟩, True.intro⟩, step29362⟩, True.intro⟩
  decide +kernel

end Pure13L101
