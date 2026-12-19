import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6355 : Forces 13 101 7 [1,0,0,0,0,5,0,4,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step29391 : Forces 13 101 9 [1,6,0,0,0,5,0,4,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62526 : Forces 13 101 10 [1,6,8,0,0,5,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step62527 : Forces 13 101 10 [1,6,8,9,0,5,0,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step62528 : Forces 13 101 10 [1,6,8,0,9,5,0,4,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step62529 : Forces 13 101 10 [1,6,8,0,0,5,9,4,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step62530 : Forces 13 101 10 [1,6,8,0,0,5,0,4,9,2,0,3] [] Required := by
  refine collision 0 3 7 10 15 ?_
  decide +kernel

theorem step62531 : Forces 13 101 10 [1,6,8,0,0,5,0,4,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step29392 : Forces 13 101 9 [1,6,8,0,0,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62527⟩, step62528⟩, True.intro⟩, step62529⟩, True.intro⟩, step62530⟩, True.intro⟩, step62531⟩, True.intro⟩
  decide +kernel

theorem step62532 : Forces 13 101 10 [1,6,0,8,0,5,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62533 : Forces 13 101 10 [1,6,9,8,0,5,0,4,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step62534 : Forces 13 101 10 [1,6,0,8,9,5,0,4,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62535 : Forces 13 101 10 [1,6,0,8,0,5,9,4,0,2,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step62536 : Forces 13 101 10 [1,6,0,8,0,5,0,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115205 : Forces 13 101 11 [1,6,0,8,0,5,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115206 : Forces 13 101 11 [1,6,10,8,0,5,0,4,0,2,9,3] [] Required := by
  refine priced 10001 [(769,p 0x1729282241cc3462902946),(769,p 0x1529282241cc3462902946),(770,p 0xa94941120e61a2948),(384,p 0x41ce)] ?_
  decide +kernel

theorem step115207 : Forces 13 101 11 [1,6,0,8,10,5,0,4,0,2,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step115208 : Forces 13 101 11 [1,6,0,8,0,5,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115209 : Forces 13 101 11 [1,6,0,8,0,5,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62537 : Forces 13 101 10 [1,6,0,8,0,5,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115206⟩, True.intro⟩, step115207⟩, True.intro⟩, step115208⟩, True.intro⟩, step115209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29393 : Forces 13 101 9 [1,6,0,8,0,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62533⟩, True.intro⟩, step62534⟩, True.intro⟩, step62535⟩, True.intro⟩, step62536⟩, True.intro⟩, step62537⟩, True.intro⟩
  decide +kernel

theorem step62538 : Forces 13 101 10 [1,6,0,0,8,5,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115210 : Forces 13 101 11 [1,6,9,0,8,5,0,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115211 : Forces 13 101 11 [1,6,9,10,8,5,0,4,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step115212 : Forces 13 101 11 [1,6,9,0,8,5,10,4,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step115213 : Forces 13 101 11 [1,6,9,0,8,5,0,4,10,2,0,3] [] Required := by
  refine collision 0 3 7 10 16 ?_
  decide +kernel

theorem step115214 : Forces 13 101 11 [1,6,9,0,8,5,0,4,0,2,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step62539 : Forces 13 101 10 [1,6,9,0,8,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115211⟩, True.intro⟩, True.intro⟩, step115212⟩, True.intro⟩, step115213⟩, True.intro⟩, step115214⟩, True.intro⟩
  decide +kernel

theorem step62540 : Forces 13 101 10 [1,6,0,9,8,5,0,4,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62541 : Forces 13 101 10 [1,6,0,0,8,5,9,4,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step62542 : Forces 13 101 10 [1,6,0,0,8,5,0,4,9,2,0,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step115215 : Forces 13 101 11 [1,6,0,0,8,5,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step434410 : Forces 13 101 16 [1,6,10,0,8,5,0,4,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step450547 : Forces 13 101 19 [1,6,10,15,8,5,0,4,0,2,9,3] [18] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450548 : Forces 13 101 19 [1,6,10,15,8,5,18,4,0,2,9,3] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step450549 : Forces 13 101 19 [1,6,10,15,8,5,0,4,18,2,9,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step449457 : Forces 13 101 18 [1,6,10,15,8,5,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step450547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450548⟩, True.intro⟩, step450549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445309 : Forces 13 101 17 [1,6,10,15,8,5,0,4,0,2,9,3] [] Required := by
  refine advance 0 3 ?_ step449457
  decide +kernel

theorem step434411 : Forces 13 101 16 [1,6,10,15,8,5,0,4,0,2,9,3] [] Required := by
  refine advance 1 3 ?_ step445309
  decide +kernel

theorem step434412 : Forces 13 101 16 [1,6,10,0,8,5,15,4,0,2,9,3] [] Required := by
  refine priced 4 [(1,p 0x54a4a02908),(2,p 0x2108)] ?_
  decide +kernel

theorem step434413 : Forces 13 101 16 [1,6,10,0,8,5,0,4,15,2,9,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step409224 : Forces 13 101 15 [1,6,10,0,8,5,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step434410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434411⟩, True.intro⟩, True.intro⟩, step434412⟩, True.intro⟩, step434413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359178 : Forces 13 101 14 [1,6,10,0,8,5,0,4,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409224
  decide +kernel

theorem step270674 : Forces 13 101 13 [1,6,10,0,8,5,0,4,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step359178
  decide +kernel

theorem step182875 : Forces 13 101 12 [1,6,10,0,8,5,0,4,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270674
  decide +kernel

theorem step115216 : Forces 13 101 11 [1,6,10,0,8,5,0,4,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182875
  decide +kernel

theorem step115217 : Forces 13 101 11 [1,6,0,10,8,5,0,4,0,2,9,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0b94730839441c834618830c2),(277,p 0x64c4a0a90730839441c834618830c2)] ?_
  decide +kernel

theorem step115218 : Forces 13 101 11 [1,6,0,0,8,5,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115219 : Forces 13 101 11 [1,6,0,0,8,5,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62543 : Forces 13 101 10 [1,6,0,0,8,5,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115216⟩, step115217⟩, True.intro⟩, True.intro⟩, step115218⟩, True.intro⟩, step115219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29394 : Forces 13 101 9 [1,6,0,0,8,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62539⟩, step62540⟩, True.intro⟩, True.intro⟩, step62541⟩, True.intro⟩, step62542⟩, True.intro⟩, step62543⟩, True.intro⟩
  decide +kernel

theorem step29395 : Forces 13 101 9 [1,6,0,0,0,5,8,4,0,2,0,3] [] Required := by
  refine priced 10006 [(556,p 0x64c5a8c98940c49c524c45134518828c2),(1111,p 0x64c5a8525234b24318818c2)] ?_
  decide +kernel

theorem step29396 : Forces 13 101 9 [1,6,0,0,0,5,0,4,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62544 : Forces 13 101 10 [1,6,0,0,0,5,0,4,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62545 : Forces 13 101 10 [1,6,9,0,0,5,0,4,0,2,8,3] [] Required := by
  refine priced 16 [(2,p 0xc94941120e61a58841842082102),(1,p 0x2a52504483986922106),(4,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step270675 : Forces 13 101 13 [1,6,0,9,0,5,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270676 : Forces 13 101 13 [1,6,12,9,0,5,0,4,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step409225 : Forces 13 101 15 [1,6,0,9,12,5,0,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409226 : Forces 13 101 15 [1,6,14,9,12,5,0,4,0,2,8,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step434414 : Forces 13 101 16 [1,6,0,9,12,5,14,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434415 : Forces 13 101 16 [1,6,15,9,12,5,14,4,0,2,8,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step434416 : Forces 13 101 16 [1,6,0,9,12,5,14,4,15,2,8,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step409227 : Forces 13 101 15 [1,6,0,9,12,5,14,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409228 : Forces 13 101 15 [1,6,0,9,12,5,0,4,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359179 : Forces 13 101 14 [1,6,0,9,12,5,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409227⟩, True.intro⟩, step409228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270677 : Forces 13 101 13 [1,6,0,9,12,5,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359179
  decide +kernel

theorem step409229 : Forces 13 101 15 [1,6,0,9,0,5,12,4,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409230 : Forces 13 101 15 [1,6,14,9,0,5,12,4,0,2,8,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step434417 : Forces 13 101 16 [1,6,0,9,14,5,12,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434418 : Forces 13 101 16 [1,6,15,9,14,5,12,4,0,2,8,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step434419 : Forces 13 101 16 [1,6,0,9,14,5,12,4,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409231 : Forces 13 101 15 [1,6,0,9,14,5,12,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409232 : Forces 13 101 15 [1,6,0,9,0,5,12,4,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359180 : Forces 13 101 14 [1,6,0,9,0,5,12,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step409229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409230⟩, True.intro⟩, step409231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270678 : Forces 13 101 13 [1,6,0,9,0,5,12,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359180
  decide +kernel

theorem step270679 : Forces 13 101 13 [1,6,0,9,0,5,0,4,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182876 : Forces 13 101 12 [1,6,0,9,0,5,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270676⟩, True.intro⟩, step270677⟩, True.intro⟩, step270678⟩, True.intro⟩, step270679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115220 : Forces 13 101 11 [1,6,0,9,0,5,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182876
  decide +kernel

theorem step62546 : Forces 13 101 10 [1,6,0,9,0,5,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115220
  decide +kernel

theorem step270680 : Forces 13 101 13 [1,6,0,0,9,5,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step434420 : Forces 13 101 16 [1,6,12,0,9,5,0,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445310 : Forces 13 101 17 [1,6,12,15,9,5,0,4,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445311 : Forces 13 101 17 [1,6,12,15,9,5,16,4,0,2,8,3] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step445312 : Forces 13 101 17 [1,6,12,15,9,5,0,4,16,2,8,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step434421 : Forces 13 101 16 [1,6,12,15,9,5,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step445310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445311⟩, True.intro⟩, step445312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434422 : Forces 13 101 16 [1,6,12,0,9,5,15,4,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step434423 : Forces 13 101 16 [1,6,12,0,9,5,0,4,15,2,8,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step409233 : Forces 13 101 15 [1,6,12,0,9,5,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434421⟩, True.intro⟩, True.intro⟩, step434422⟩, True.intro⟩, step434423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359181 : Forces 13 101 14 [1,6,12,0,9,5,0,4,0,2,8,3] [] Required := by
  refine advance 4 6 ?_ step409233
  decide +kernel

theorem step270681 : Forces 13 101 13 [1,6,12,0,9,5,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359181
  decide +kernel

theorem step434424 : Forces 13 101 16 [1,6,0,12,9,5,0,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434425 : Forces 13 101 16 [1,6,15,12,9,5,0,4,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step445313 : Forces 13 101 17 [1,6,0,12,9,5,15,4,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449458 : Forces 13 101 18 [1,6,16,12,9,5,15,4,0,2,8,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449459 : Forces 13 101 18 [1,6,16,12,9,5,15,4,17,2,8,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step445314 : Forces 13 101 17 [1,6,16,12,9,5,15,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step449458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445315 : Forces 13 101 17 [1,6,0,12,9,5,15,4,16,2,8,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step434426 : Forces 13 101 16 [1,6,0,12,9,5,15,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step445313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434427 : Forces 13 101 16 [1,6,0,12,9,5,0,4,15,2,8,3] [] Required := by
  refine collision 3 5 7 10 21 ?_
  decide +kernel

theorem step409234 : Forces 13 101 15 [1,6,0,12,9,5,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434426⟩, True.intro⟩, step434427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359182 : Forces 13 101 14 [1,6,0,12,9,5,0,4,0,2,8,3] [] Required := by
  refine advance 4 6 ?_ step409234
  decide +kernel

theorem step270682 : Forces 13 101 13 [1,6,0,12,9,5,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359182
  decide +kernel

theorem step270683 : Forces 13 101 13 [1,6,0,0,9,5,12,4,0,2,8,3] [] Required := by
  refine priced 10006 [(455,p 0x326250312714931134518828c2),(909,p 0xa94940b1c318818c2),(2727,p 0x1218c6)] ?_
  decide +kernel

theorem step270684 : Forces 13 101 13 [1,6,0,0,9,5,0,4,12,2,8,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step182877 : Forces 13 101 12 [1,6,0,0,9,5,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270681⟩, step270682⟩, True.intro⟩, True.intro⟩, step270683⟩, True.intro⟩, step270684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115221 : Forces 13 101 11 [1,6,0,0,9,5,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182877
  decide +kernel

theorem step62547 : Forces 13 101 10 [1,6,0,0,9,5,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115221
  decide +kernel

theorem step62548 : Forces 13 101 10 [1,6,0,0,0,5,9,4,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62549 : Forces 13 101 10 [1,6,0,0,0,5,0,4,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29397 : Forces 13 101 9 [1,6,0,0,0,5,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step62544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62545⟩, step62546⟩, step62547⟩, True.intro⟩, step62548⟩, True.intro⟩, step62549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13469 : Forces 13 101 8 [1,6,0,0,0,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step29391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29392⟩, step29393⟩, step29394⟩, True.intro⟩, step29395⟩, True.intro⟩, step29396⟩, True.intro⟩, step29397⟩, True.intro⟩
  decide +kernel

theorem step6356 : Forces 13 101 7 [1,6,0,0,0,5,0,4,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13469
  decide +kernel

theorem step6357 : Forces 13 101 7 [1,0,6,0,0,5,0,4,0,2,0,3] [] Required := by
  refine priced 10000 [(116,p 0xc98b51931282a51cc45118831a3082),(233,p 0xc98b51931282641cc44d1883162882),(232,p 0xc98b5192d282241cc44d1883122082),(698,p 0xc98b51529282241cc34b10830e1882),(698,p 0xc98b51525282241cc34b10830e1882)] ?_
  decide +kernel

theorem step13470 : Forces 13 101 8 [1,0,0,6,0,5,0,4,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step13471 : Forces 13 101 8 [1,7,0,6,0,5,0,4,0,2,0,3] [] Required := by
  refine priced 10002 [(147,p 0x64c5a8c98941728e622414834618830c2),(147,p 0x64c5a8c98941728e622414834518828c2),(147,p 0x64c5a8c98941528e622414834518828c2),(883,p 0x64c5a8b94941120e61e314824418820c2),(1764,p 0x5ad6)] ?_
  decide +kernel

theorem step13472 : Forces 13 101 8 [1,0,7,6,0,5,0,4,0,2,0,3] [] Required := by
  refine priced 10002 [(515,p 0x64c5a8c98941728e622414818a31a3082),(73,p 0x64c5a8c96941120e61a314814a3122082),(588,p 0x3262d454a4a0890730d14a4122082),(221,p 0x3262d44c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step13473 : Forces 13 101 8 [1,0,0,6,7,5,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13474 : Forces 13 101 8 [1,0,0,6,0,5,7,4,0,2,0,3] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c98940c49c524c44829079a3082),(322,p 0x64c5a8c98940b49c524c4482906962882),(323,p 0x19316a2a52503462904922082),(645,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step13475 : Forces 13 101 8 [1,0,0,6,0,5,0,4,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step29398 : Forces 13 101 9 [1,0,0,6,0,5,0,4,0,2,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step29399 : Forces 13 101 9 [1,8,0,6,0,5,0,4,0,2,7,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29400 : Forces 13 101 9 [1,0,8,6,0,5,0,4,0,2,7,3] [] Required := by
  refine priced 10001 [(109,p 0xc98941930e622414820a31a3082),(383,p 0xc98941524e622314818a3122082),(1011,p 0xa94941120e61a314814a3122082),(136,p 0x2241cc14a50e1882)] ?_
  decide +kernel

theorem step29401 : Forces 13 101 9 [1,0,0,6,8,5,0,4,0,2,7,3] [] Required := by
  refine priced 10000 [(395,p 0xc98941728e610728839069a3082),(131,p 0xc98941728e61072883906962882),(395,p 0xc98941120e61072883906962882)] ?_
  decide +kernel

theorem step29402 : Forces 13 101 9 [1,0,0,6,0,5,8,4,0,2,7,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step29403 : Forces 13 101 9 [1,0,0,6,0,5,0,4,8,2,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13476 : Forces 13 101 8 [1,0,0,6,0,5,0,4,0,2,7,3] [] Required := by
  refine splitGap ?_ step29398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29399⟩, step29400⟩, True.intro⟩, step29401⟩, True.intro⟩, step29402⟩, True.intro⟩, step29403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6358 : Forces 13 101 7 [1,0,0,6,0,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step13470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13471⟩, step13472⟩, True.intro⟩, step13473⟩, True.intro⟩, step13474⟩, True.intro⟩, step13475⟩, True.intro⟩, step13476⟩, True.intro⟩
  decide +kernel

theorem step13477 : Forces 13 101 8 [1,0,0,0,6,5,0,4,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step62550 : Forces 13 101 10 [1,7,0,0,6,5,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step62551 : Forces 13 101 10 [1,7,9,0,6,5,0,4,0,2,0,3] [] Required := by
  refine priced 10004 [(556,p 0x3262d464c4a0a90730839468c41852082902),(1111,p 0xc98b51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step62552 : Forces 13 101 10 [1,7,0,9,6,5,0,4,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62553 : Forces 13 101 10 [1,7,0,0,6,5,9,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62554 : Forces 13 101 10 [1,7,0,0,6,5,0,4,9,2,0,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step62555 : Forces 13 101 10 [1,7,0,0,6,5,0,4,0,2,9,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29404 : Forces 13 101 9 [1,7,0,0,6,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62551⟩, step62552⟩, True.intro⟩, True.intro⟩, step62553⟩, True.intro⟩, step62554⟩, True.intro⟩, step62555⟩, True.intro⟩
  decide +kernel

theorem step13478 : Forces 13 101 8 [1,7,0,0,6,5,0,4,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step29404
  decide +kernel

theorem step13479 : Forces 13 101 8 [1,0,7,0,6,5,0,4,0,2,0,3] [] Required := by
  refine priced 10004 [(556,p 0x64c5a8c98941520e610728d1883162882),(1111,p 0x64c5a8a94941120e60e728d10830e1882),(370,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step13480 : Forces 13 101 8 [1,0,0,7,6,5,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13481 : Forces 13 101 8 [1,0,0,0,6,5,7,4,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step13482 : Forces 13 101 8 [1,0,0,0,6,5,0,4,7,2,0,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step13483 : Forces 13 101 8 [1,0,0,0,6,5,0,4,0,2,7,3] [] Required := by
  refine priced 10002 [(667,p 0x1931282a49cc20e5226962882),(222,p 0x1931282241cc20e51a58e1882),(222,p 0x1529282241cc20e51a48e1882),(1333,p 0x38a1082),(112,p 0xa1082)] ?_
  decide +kernel

theorem step6359 : Forces 13 101 7 [1,0,0,0,6,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step13477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13478⟩, step13479⟩, step13480⟩, True.intro⟩, True.intro⟩, step13481⟩, True.intro⟩, step13482⟩, True.intro⟩, step13483⟩, True.intro⟩
  decide +kernel

theorem step6360 : Forces 13 101 7 [1,0,0,0,0,5,6,4,0,2,0,3] [] Required := by
  refine priced 10003 [(401,p 0xc98b519312818938c498aa289e3882),(29,p 0xc98b519312816938a4988a25922082),(172,p 0x3262d454a4a079a4922082),(430,p 0x3262d454a4a069248e1882),(630,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step6361 : Forces 13 101 7 [1,0,0,0,0,5,0,4,6,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step6362 : Forces 13 101 7 [1,0,0,0,0,5,0,4,0,2,6,3] [] Required := by
  refine priced 10000 [(333,p 0x32625054939889e6922082),(667,p 0x32625044839889a5922082),(333,p 0x2a4a5044839869648e1882),(1334,p 0x739c59238a1082)] ?_
  decide +kernel

theorem step2481 : Forces 13 101 6 [1,0,0,0,0,5,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step6355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6356⟩, step6357⟩, step6358⟩, step6359⟩, True.intro⟩, step6360⟩, True.intro⟩, step6361⟩, True.intro⟩, step6362⟩, True.intro⟩
  decide +kernel

theorem step2482 : Forces 13 101 6 [1,0,0,0,0,0,5,4,0,2,0,3] [] Required := by
  refine priced 9999 [(500,p 0x19316a32625031272a8a26962882),(333,p 0x19316a325a5029272289e5962882),(667,p 0x19316a1e59238e1882)] ?_
  decide +kernel

theorem step2483 : Forces 13 101 6 [1,0,0,0,0,0,0,4,5,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a689e5962882),(1,p 0xc98b50c5a49a279a4922082),(1,p 0x64c5a889e69638e1882)] ?_
  decide +kernel

theorem step2484 : Forces 13 101 6 [1,0,0,0,0,0,0,4,0,2,5,3] [] Required := by
  refine priced 10000 [(119,p 0x64c4a0aa28a26962882),(952,p 0x64c4a09a289a5922082),(239,p 0x94a48a269648e1882),(1190,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step825 : Forces 13 101 5 [1,0,0,0,0,0,0,0,4,2,0,3] [] Required := by
  refine priced 10000 [(312,p 0x3262d4316932caa99e79a3082),(147,p 0x3262d431692ea9e79a4922082),(607,p 0x3262d431692a99e79a4922082),(148,p 0x3262d431692a99e79a48e1882),(147,p 0x3262d431692a79e79648e1882),(74,p 0x3262d42d692279e69238e1882),(6,p 0x2d6b0e738529438e1882),(62,p 0xb5ac39ce14a50a1082),(6,p 0x39ce14a50a1082),(360,p 0xa1082)] ?_
  decide +kernel

theorem step826 : Forces 13 101 5 [1,0,0,0,0,0,0,0,0,2,4,3] [] Required := by
  refine priced 10000 [(89,p 0xcb2aa289e6922082),(357,p 0xcb2aa289e5922082),(90,p 0xcae9a289e5922082),(89,p 0xcae9a279a5922082),(89,p 0xcae8a279a5922082),(268,p 0xcaa8a279a58e1882),(625,p 0xba289e69648e1882),(1072,p 0x2279a59238a1082)] ?_
  decide +kernel

theorem step169 : Forces 13 101 4 [1,0,0,0,0,0,0,0,0,0,2,0] [3] Required := by
  refine priced 18 [(1,p 0x19318b32cb29a689e5962882),(1,p 0x19318b32ca69a279a4922082),(1,p 0x19318b329a689e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2485 : Forces 13 101 6 [1,3,0,0,0,0,0,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0xc98c5996594d344f2c518828c2),(1,p 0xc98c5996534d13cd24418820c2),(1,p 0xc98c5994d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step2486 : Forces 13 101 6 [1,3,5,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(35,p 0x64c62ccb2ba69a278c41862083102),(528,p 0x64c62ccb2ba689e58a41852082902),(176,p 0x64c62ccae9a689a48841842082102),(529,p 0x64c62ccaa9a289a48841842082102),(176,p 0x19318b2e9a679e6922106),(528,p 0x19318b2e9a279e6922106),(915,p 0x64c62caa689e69a2108),(176,p 0x64c62caa689e6962108),(1022,p 0xc98c59344739c294a)] ?_
  decide +kernel

theorem step6363 : Forces 13 101 7 [1,3,0,5,0,0,0,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca69a239482c518828c2),(1,p 0x64c62ccb29a689e314824418820c2),(1,p 0x64c62cca69a279a29481c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6364 : Forces 13 101 7 [1,3,6,5,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0x3263166596534d11ca40a51852882942),(1,p 0x64c62ccb29a689e3148),(1,p 0x64c62cca69a279a2948),(6,p 0x6318)] ?_
  decide +kernel

theorem step6365 : Forces 13 101 7 [1,3,0,5,6,0,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(851,p 0x3263166596534c831439882c518828c2),(71,p 0x3263166594d344831439882c518828c2),(142,p 0x3263166594d144831439882c518828c2),(71,p 0x3263166594d1447314318824418820c2),(71,p 0x326316314a2279e318a)] ?_
  decide +kernel

theorem step6366 : Forces 13 101 7 [1,3,0,5,0,6,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(217,p 0x32631665965724e622414834618830c2),(218,p 0x32631665965724e622414834518828c2),(217,p 0x3263166595d320e61e314824418820c2),(218,p 0x3263166594d320e61e314824418820c2),(434,p 0x3263166574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step6367 : Forces 13 101 7 [1,3,0,5,0,0,6,0,0,0,2,0] [] Required := by
  refine priced 10002 [(233,p 0x32631665964b41c9a241482c518828c2),(116,p 0x3263166595c941c8a239482c518828c2),(116,p 0x3263166595c941c89e39482c518828c2),(233,p 0x3263166595c941c89e39482c418820c2),(697,p 0x3263166574c941c89e314824418820c2),(117,p 0x64c62c5a9421081a294a)] ?_
  decide +kernel

theorem step6368 : Forces 13 101 7 [1,3,0,5,0,0,0,6,0,0,2,0] [] Required := by
  refine priced 10001 [(148,p 0x32631665931282e9a2414834618830c2),(503,p 0x32631665931282e9a2414834518828c2),(296,p 0x32631665729282289a314824418820c2),(236,p 0x32631665525282289a294824418820c2),(60,p 0x3263162d4a1e318c),(59,p 0xc630318c)] ?_
  decide +kernel

theorem step6369 : Forces 13 101 7 [1,3,0,5,0,0,0,0,6,0,2,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524ca69a239482c518828c2),(666,p 0x32631664c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step6370 : Forces 13 101 7 [1,3,0,5,0,0,0,0,0,6,2,0] [] Required := by
  refine priced 10000 [(323,p 0x326316318a32ba689e31482c518828c2),(322,p 0x326316318a32ba689e314824418820c2),(538,p 0x326316318a329a689e314824418820c2),(322,p 0x326316318a329a289e314824418820c2),(753,p 0x64c62c89e6962948),(215,p 0x64c62c89e318c),(323,p 0x19318b2239ce),(215,p 0x64c62c4210)] ?_
  decide +kernel

theorem step13484 : Forces 13 101 8 [1,3,0,5,0,0,0,0,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step13485 : Forces 13 101 8 [1,3,7,5,0,0,0,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x6596534d11ca40a51852882942),(1,p 0xcb29a689e3148),(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step13486 : Forces 13 101 8 [1,3,0,5,7,0,0,0,0,0,2,6] [] Required := by
  refine priced 10000 [(139,p 0x6596534c831439882c518828c2),(694,p 0x6595d34c831439882c518828c2),(278,p 0x6595d344731439882c518828c2),(139,p 0xba689e318c),(278,p 0xb52889e318c),(139,p 0x294a1e318c)] ?_
  decide +kernel

end Pure13L101
