import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3869 : Forces 15 137 11 [1,3,0,9,0,0,0,5,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a9a2394834518828c2),(2,p 0x1d5d729282689e314824418820c2),(2,p 0x5d55494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step3870 : Forces 15 137 11 [1,3,10,9,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step8719 : Forces 15 137 12 [1,3,0,9,10,0,0,5,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xebac9694154c8314398834518828c2),(2,p 0xeaeb949413447314318824418820c2),(2,p 0x5d55494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step8720 : Forces 15 137 12 [1,3,11,9,10,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8721 : Forces 15 137 12 [1,3,0,9,10,11,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x75d64b4a0a92730939441c834618830c2),(454,p 0x75d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8722 : Forces 15 137 12 [1,3,0,9,10,0,11,5,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1000,p 0x75d5ca4a0524e4c831439882c518828c2),(333,p 0x5d54c94a0318c1c318818c2),(667,p 0x5d54c94a0318c)] ?_
  decide +kernel

theorem step17591 : Forces 15 137 13 [1,3,0,9,10,0,0,5,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step17592 : Forces 15 137 13 [1,3,12,9,10,0,0,5,11,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17593 : Forces 15 137 13 [1,3,0,9,10,12,0,5,11,0,0,7,6,2] [] Required := by
  refine priced 99 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(2,p 0x3ae98a48b520a92730939441c834618830c2),(1,p 0x1d64a52452904c839839ca2c518828c2),(2,p 0x1d5ca52452904c839839ca24418820c2),(1,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step17594 : Forces 15 137 13 [1,3,0,9,10,0,12,5,11,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50631818c6)] ?_
  decide +kernel

theorem step17595 : Forces 15 137 13 [1,3,0,9,10,0,0,5,11,12,0,7,6,2] [] Required := by
  refine priced 9996 [(256,p 0x3a72d4396918b415549314418834618830c2),(513,p 0x3a72d4316916b4154c831439882c518828c2),(769,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step17596 : Forces 15 137 13 [1,3,0,9,10,0,0,5,11,0,12,7,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step8723 : Forces 15 137 12 [1,3,0,9,10,0,0,5,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step17591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17592⟩, True.intro⟩, True.intro⟩, step17593⟩, step17594⟩, True.intro⟩, True.intro⟩, step17595⟩, step17596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17597 : Forces 15 137 13 [1,3,0,9,10,0,0,5,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step17598 : Forces 15 137 13 [1,3,12,9,10,0,0,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17599 : Forces 15 137 13 [1,3,0,9,10,12,0,5,0,11,0,7,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17600 : Forces 15 137 13 [1,3,0,9,10,0,12,5,0,11,0,7,6,2] [] Required := by
  refine priced 10004 [(455,p 0x3a72d464b4a0524e4c8314418834518828c2),(454,p 0x3a72d45ca4a0524e4c831439882c518828c2),(152,p 0x3a62d454a4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step35299 : Forces 15 137 15 [1,3,0,9,10,0,0,5,12,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step35300 : Forces 15 137 15 [1,3,14,9,10,0,0,5,12,11,0,7,6,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step40410 : Forces 15 137 17 [1,3,0,9,10,14,0,5,12,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40411 : Forces 15 137 17 [1,3,16,9,10,14,0,5,12,11,0,7,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step40412 : Forces 15 137 17 [1,3,0,9,10,14,16,5,12,11,0,7,6,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step40413 : Forces 15 137 17 [1,3,0,9,10,14,0,5,12,11,16,7,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step38517 : Forces 15 137 16 [1,3,0,9,10,14,0,5,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step40410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35301 : Forces 15 137 15 [1,3,0,9,10,14,0,5,12,11,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38517
  decide +kernel

theorem step35302 : Forces 15 137 15 [1,3,0,9,10,0,14,5,12,11,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step35303 : Forces 15 137 15 [1,3,0,9,10,0,0,5,12,11,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step28707 : Forces 15 137 14 [1,3,0,9,10,0,0,5,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step35299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35300⟩, True.intro⟩, True.intro⟩, step35301⟩, step35302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17601 : Forces 15 137 13 [1,3,0,9,10,0,0,5,12,11,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28707
  decide +kernel

theorem step17602 : Forces 15 137 13 [1,3,0,9,10,0,0,5,0,11,12,7,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step8724 : Forces 15 137 12 [1,3,0,9,10,0,0,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step17597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17598⟩, True.intro⟩, True.intro⟩, step17599⟩, step17600⟩, True.intro⟩, step17601⟩, True.intro⟩, step17602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8725 : Forces 15 137 12 [1,3,0,9,10,0,0,5,0,0,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ac9694154c8314398834518828c2),(2,p 0x2eb949413447314318824418820c2),(2,p 0x155494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step3871 : Forces 15 137 11 [1,3,0,9,10,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step8719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8720⟩, True.intro⟩, True.intro⟩, step8721⟩, step8722⟩, True.intro⟩, step8723⟩, step8724⟩, step8725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3872 : Forces 15 137 11 [1,3,0,9,0,10,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 10003 [(417,p 0xebad98941528e626414834618830c2),(416,p 0xeb2a94941320e61e314824418820c2),(417,p 0xeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step3873 : Forces 15 137 11 [1,3,0,9,0,0,10,5,0,0,0,7,6,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3874 : Forces 15 137 11 [1,3,0,9,0,0,0,5,10,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step8726 : Forces 15 137 12 [1,3,0,9,0,0,0,5,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step8727 : Forces 15 137 12 [1,3,11,9,0,0,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17603 : Forces 15 137 13 [1,3,0,9,11,0,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step17604 : Forces 15 137 13 [1,3,12,9,11,0,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35304 : Forces 15 137 15 [1,3,0,9,11,12,0,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35305 : Forces 15 137 15 [1,3,14,9,11,12,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step35306 : Forces 15 137 15 [1,3,0,9,11,12,14,5,0,10,0,7,6,2] [] Required := by
  refine priced 99 [(2,p 0xe9cb51d312814938a4984a4a34618830c2),(1,p 0xe9cb5192d2814938a4984a4a34618830c2),(6,p 0x74e5a8b96940a49c4a4c34518828c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step40414 : Forces 15 137 17 [1,3,0,9,11,12,0,5,14,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40415 : Forces 15 137 17 [1,3,16,9,11,12,0,5,14,10,0,7,6,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step42057 : Forces 15 137 18 [1,3,0,9,11,12,16,5,14,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42058 : Forces 15 137 18 [1,3,17,9,11,12,16,5,14,10,0,7,6,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step42059 : Forces 15 137 18 [1,3,0,9,11,12,16,5,14,10,17,7,6,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step40416 : Forces 15 137 17 [1,3,0,9,11,12,16,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step42057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40417 : Forces 15 137 17 [1,3,0,9,11,12,0,5,14,10,16,7,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step38518 : Forces 15 137 16 [1,3,0,9,11,12,0,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step40414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35307 : Forces 15 137 15 [1,3,0,9,11,12,0,5,14,10,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38518
  decide +kernel

theorem step35308 : Forces 15 137 15 [1,3,0,9,11,12,0,5,0,10,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839439c834518828c2),(2,p 0x2e52504c839839ca24418820c2),(2,p 0x1525282239cc1c318818c2)] ?_
  decide +kernel

theorem step28708 : Forces 15 137 14 [1,3,0,9,11,12,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step35304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35306⟩, True.intro⟩, step35307⟩, True.intro⟩, step35308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17605 : Forces 15 137 13 [1,3,0,9,11,12,0,5,0,10,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28708
  decide +kernel

theorem step17606 : Forces 15 137 13 [1,3,0,9,11,0,12,5,0,10,0,7,6,2] [] Required := by
  refine priced 10004 [(455,p 0x3a72d464b4a0524e4c8314418834518828c2),(454,p 0x3a72d45ca4a0524e4c831439882c518828c2),(152,p 0x3a62d454a4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step35309 : Forces 15 137 15 [1,3,0,9,11,0,0,5,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step35310 : Forces 15 137 15 [1,3,14,9,11,0,0,5,12,10,0,7,6,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step40418 : Forces 15 137 17 [1,3,0,9,11,14,0,5,12,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40419 : Forces 15 137 17 [1,3,16,9,11,14,0,5,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step42456 : Forces 15 137 19 [1,3,0,9,11,14,16,5,12,10,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42457 : Forces 15 137 19 [1,3,18,9,11,14,16,5,12,10,0,7,6,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step42458 : Forces 15 137 19 [1,3,0,9,11,14,16,5,12,10,18,7,6,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step42060 : Forces 15 137 18 [1,3,0,9,11,14,16,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step42456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40420 : Forces 15 137 17 [1,3,0,9,11,14,16,5,12,10,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step42060
  decide +kernel

theorem step40421 : Forces 15 137 17 [1,3,0,9,11,14,0,5,12,10,16,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step38519 : Forces 15 137 16 [1,3,0,9,11,14,0,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step40418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35311 : Forces 15 137 15 [1,3,0,9,11,14,0,5,12,10,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38519
  decide +kernel

theorem step35312 : Forces 15 137 15 [1,3,0,9,11,0,14,5,12,10,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad04c831439882c518828c2),(834,p 0xb5ac318c1c318818c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step35313 : Forces 15 137 15 [1,3,0,9,11,0,0,5,12,10,14,7,6,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step28709 : Forces 15 137 14 [1,3,0,9,11,0,0,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step35309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35310⟩, True.intro⟩, True.intro⟩, step35311⟩, step35312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17607 : Forces 15 137 13 [1,3,0,9,11,0,0,5,12,10,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28709
  decide +kernel

theorem step17608 : Forces 15 137 13 [1,3,0,9,11,0,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step8728 : Forces 15 137 12 [1,3,0,9,11,0,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step17603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17604⟩, True.intro⟩, True.intro⟩, step17605⟩, step17606⟩, True.intro⟩, step17607⟩, True.intro⟩, step17608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17609 : Forces 15 137 13 [1,3,0,9,0,11,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17610 : Forces 15 137 13 [1,3,12,9,0,11,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35314 : Forces 15 137 15 [1,3,0,9,12,11,0,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35315 : Forces 15 137 15 [1,3,14,9,12,11,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step35316 : Forces 15 137 15 [1,3,0,9,12,11,14,5,0,10,0,7,6,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step40422 : Forces 15 137 17 [1,3,0,9,12,11,0,5,14,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40423 : Forces 15 137 17 [1,3,16,9,12,11,0,5,14,10,0,7,6,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step40424 : Forces 15 137 17 [1,3,0,9,12,11,16,5,14,10,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step40425 : Forces 15 137 17 [1,3,0,9,12,11,0,5,14,10,16,7,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step38520 : Forces 15 137 16 [1,3,0,9,12,11,0,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step40422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35317 : Forces 15 137 15 [1,3,0,9,12,11,0,5,14,10,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38520
  decide +kernel

theorem step35318 : Forces 15 137 15 [1,3,0,9,12,11,0,5,0,10,14,7,6,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step28710 : Forces 15 137 14 [1,3,0,9,12,11,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step35314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35316⟩, True.intro⟩, step35317⟩, True.intro⟩, step35318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17611 : Forces 15 137 13 [1,3,0,9,12,11,0,5,0,10,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28710
  decide +kernel

theorem step17612 : Forces 15 137 13 [1,3,0,9,0,11,12,5,0,10,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step17613 : Forces 15 137 13 [1,3,0,9,0,11,0,5,12,10,0,7,6,2] [] Required := by
  refine priced 10004 [(417,p 0x3a72d4396918b41528e626414834618830c2),(416,p 0xe98b51320e61a314824418820c2),(417,p 0xd96b51320e61a314824418820c2),(417,p 0x739c294a)] ?_
  decide +kernel

theorem step17614 : Forces 15 137 13 [1,3,0,9,0,11,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8729 : Forces 15 137 12 [1,3,0,9,0,11,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step17609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17610⟩, True.intro⟩, step17611⟩, True.intro⟩, step17612⟩, True.intro⟩, step17613⟩, True.intro⟩, step17614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8730 : Forces 15 137 12 [1,3,0,9,0,0,11,5,0,10,0,7,6,2] [] Required := by
  refine priced 10000 [(390,p 0x74e5a8c96940a49caa239482c518828c2),(519,p 0x74e5a8b94940a49c9a239482c518828c2),(43,p 0x74c5a8a94940a49c89a294824418820c2),(260,p 0x64b5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step8731 : Forces 15 137 12 [1,3,0,9,0,0,0,5,11,10,0,7,6,2] [] Required := by
  refine priced 10000 [(317,p 0x74e5a872d235682aaa6414834618830c2),(80,p 0x74e5a862d22d682a9a239482c518828c2),(635,p 0x1d316a2689a314824418820c2),(555,p 0x2d6b2269629481c318818c2),(794,p 0x79a294a)] ?_
  decide +kernel

theorem step8732 : Forces 15 137 12 [1,3,0,9,0,0,0,5,0,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step3875 : Forces 15 137 11 [1,3,0,9,0,0,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step8726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8727⟩, True.intro⟩, step8728⟩, step8729⟩, step8730⟩, True.intro⟩, step8731⟩, True.intro⟩, step8732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3876 : Forces 15 137 11 [1,3,0,9,0,0,0,5,0,0,10,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x7592d282a9a2394834518828c2),(1,p 0x5d729282689e314824418820c2)] ?_
  decide +kernel

theorem step1961 : Forces 15 137 10 [1,3,0,9,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step3869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3870⟩, True.intro⟩, step3871⟩, step3872⟩, step3873⟩, True.intro⟩, step3874⟩, step3875⟩, step3876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3877 : Forces 15 137 11 [1,3,0,0,9,0,0,5,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3878 : Forces 15 137 11 [1,3,10,0,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step8733 : Forces 15 137 12 [1,3,0,10,9,0,0,5,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xebac9694154c8314398834518828c2),(2,p 0xeaeb949413447314318824418820c2),(2,p 0x5d55494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step8734 : Forces 15 137 12 [1,3,11,10,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8735 : Forces 15 137 12 [1,3,0,10,9,11,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x75d64b4a0a92730939441c834618830c2),(454,p 0x75d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8736 : Forces 15 137 12 [1,3,0,10,9,0,11,5,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1000,p 0x75d5ca4a0524e4c831439882c518828c2),(333,p 0x5d54c94a0318c1c318818c2),(667,p 0x5d54c94a0318c)] ?_
  decide +kernel

theorem step17615 : Forces 15 137 13 [1,3,0,10,9,0,0,5,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step17616 : Forces 15 137 13 [1,3,12,10,9,0,0,5,11,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17617 : Forces 15 137 13 [1,3,0,10,9,12,0,5,11,0,0,7,6,2] [] Required := by
  refine priced 99 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(2,p 0x3ae98a48b520a92730939441c834618830c2),(1,p 0x1d64a52452904c839839ca2c518828c2),(2,p 0x1d5ca52452904c839839ca24418820c2),(1,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step17618 : Forces 15 137 13 [1,3,0,10,9,0,12,5,11,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50631818c6)] ?_
  decide +kernel

theorem step17619 : Forces 15 137 13 [1,3,0,10,9,0,0,5,11,12,0,7,6,2] [] Required := by
  refine priced 9996 [(256,p 0x3a72d4396918b415549314418834618830c2),(513,p 0x3a72d4316916b4154c831439882c518828c2),(769,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step17620 : Forces 15 137 13 [1,3,0,10,9,0,0,5,11,0,12,7,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step8737 : Forces 15 137 12 [1,3,0,10,9,0,0,5,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step17615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17616⟩, True.intro⟩, True.intro⟩, step17617⟩, step17618⟩, True.intro⟩, True.intro⟩, step17619⟩, step17620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8738 : Forces 15 137 12 [1,3,0,10,9,0,0,5,0,11,0,7,6,2] [] Required := by
  refine priced 10000 [(112,p 0x74e5a8d989415549314418834618830c2),(562,p 0x74e5a8c9694154c8314398834518828c2),(225,p 0x74e5a8b9494154c831439882c518828c2),(337,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step8739 : Forces 15 137 12 [1,3,0,10,9,0,0,5,0,0,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ac9694154c8314398834518828c2),(2,p 0x2eb949413447314318824418820c2),(2,p 0x155494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step3879 : Forces 15 137 11 [1,3,0,10,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step8733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8734⟩, True.intro⟩, True.intro⟩, step8735⟩, step8736⟩, True.intro⟩, step8737⟩, step8738⟩, step8739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8740 : Forces 15 137 12 [1,3,0,0,9,10,0,5,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8741 : Forces 15 137 12 [1,3,11,0,9,10,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8742 : Forces 15 137 12 [1,3,0,11,9,10,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x75d64b4a0a92730939441c834618830c2),(454,p 0x75d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8743 : Forces 15 137 12 [1,3,0,0,9,10,11,5,0,0,0,7,6,2] [] Required := by
  refine priced 10004 [(167,p 0x75d64b4a0524e292612929134518828c2),(166,p 0x1d655292812938f2c518828c2),(1334,p 0x1d5d5292812938d24318818c2),(500,p 0x2ea92948b1c318818c2)] ?_
  decide +kernel

theorem step8744 : Forces 15 137 12 [1,3,0,0,9,10,0,5,11,0,0,7,6,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41528e612729134618830c2),(555,p 0x1954a52488e730b1c318818c2),(556,p 0x19294a10738b1c318818c2)] ?_
  decide +kernel

theorem step17621 : Forces 15 137 13 [1,3,0,0,9,10,0,5,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17622 : Forces 15 137 13 [1,3,12,0,9,10,0,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17623 : Forces 15 137 13 [1,3,0,12,9,10,0,5,0,11,0,7,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17624 : Forces 15 137 13 [1,3,0,0,9,10,12,5,0,11,0,7,6,2] [] Required := by
  refine priced 10000 [(303,p 0x3a72d464b4a0524e292612929134518828c2),(758,p 0xe98b515292812938d24418820c2),(151,p 0xe98b515292812938d24318818c2),(606,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step17625 : Forces 15 137 13 [1,3,0,0,9,10,0,5,12,11,0,7,6,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17626 : Forces 15 137 13 [1,3,0,0,9,10,0,5,0,11,12,7,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step8745 : Forces 15 137 12 [1,3,0,0,9,10,0,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step17621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17622⟩, step17623⟩, True.intro⟩, True.intro⟩, step17624⟩, True.intro⟩, step17625⟩, True.intro⟩, step17626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8746 : Forces 15 137 12 [1,3,0,0,9,10,0,5,0,0,11,7,6,2] [] Required := by
  refine priced 10004 [(115,p 0x3ae98941728e612729134618830c2),(230,p 0x3ad98941524e612729134618830c2),(460,p 0x3ab96941324e610728d2c518828c2),(115,p 0x32b94941324e610728d24418820c2),(344,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step3880 : Forces 15 137 11 [1,3,0,0,9,10,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step8740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8741⟩, step8742⟩, True.intro⟩, True.intro⟩, step8743⟩, True.intro⟩, step8744⟩, step8745⟩, step8746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3881 : Forces 15 137 11 [1,3,0,0,9,0,10,5,0,0,0,7,6,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3882 : Forces 15 137 11 [1,3,0,0,9,0,0,5,10,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step8747 : Forces 15 137 12 [1,3,0,0,9,0,0,5,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8748 : Forces 15 137 12 [1,3,11,0,9,0,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17627 : Forces 15 137 13 [1,3,0,11,9,0,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step17628 : Forces 15 137 13 [1,3,12,11,9,0,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17629 : Forces 15 137 13 [1,3,0,11,9,12,0,5,0,10,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step17630 : Forces 15 137 13 [1,3,0,11,9,0,12,5,0,10,0,7,6,2] [] Required := by
  refine priced 10004 [(455,p 0x3a72d464b4a0524e4c8314418834518828c2),(454,p 0x3a72d45ca4a0524e4c831439882c518828c2),(152,p 0x3a62d454a4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step17631 : Forces 15 137 13 [1,3,0,11,9,0,0,5,12,10,0,7,6,2] [] Required := by
  refine priced 9996 [(256,p 0x3a72d4396918b415549314418834618830c2),(513,p 0x3a72d4316916b4154c831439882c518828c2),(769,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step17632 : Forces 15 137 13 [1,3,0,11,9,0,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step8749 : Forces 15 137 12 [1,3,0,11,9,0,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step17627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17628⟩, True.intro⟩, True.intro⟩, step17629⟩, step17630⟩, True.intro⟩, step17631⟩, True.intro⟩, step17632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17633 : Forces 15 137 13 [1,3,0,0,9,11,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17634 : Forces 15 137 13 [1,3,12,0,9,11,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17635 : Forces 15 137 13 [1,3,0,12,9,11,0,5,0,10,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step35319 : Forces 15 137 15 [1,3,0,0,9,11,12,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step35320 : Forces 15 137 15 [1,3,14,0,9,11,12,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step35321 : Forces 15 137 15 [1,3,0,14,9,11,12,5,0,10,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step35322 : Forces 15 137 15 [1,3,0,0,9,11,12,5,14,10,0,7,6,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step35323 : Forces 15 137 15 [1,3,0,0,9,11,12,5,0,10,14,7,6,2] [] Required := by
  refine collision 4 8 9 13 37 ?_
  decide +kernel

theorem step28711 : Forces 15 137 14 [1,3,0,0,9,11,12,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step35319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35320⟩, step35321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35322⟩, True.intro⟩, step35323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17636 : Forces 15 137 13 [1,3,0,0,9,11,12,5,0,10,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28711
  decide +kernel

theorem step17637 : Forces 15 137 13 [1,3,0,0,9,11,0,5,12,10,0,7,6,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17638 : Forces 15 137 13 [1,3,0,0,9,11,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8750 : Forces 15 137 12 [1,3,0,0,9,11,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step17633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17634⟩, step17635⟩, True.intro⟩, True.intro⟩, step17636⟩, True.intro⟩, step17637⟩, True.intro⟩, step17638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8751 : Forces 15 137 12 [1,3,0,0,9,0,11,5,0,10,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8b96940a49c990628f2c518828c2),(477,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step8752 : Forces 15 137 12 [1,3,0,0,9,0,0,5,11,10,0,7,6,2] [] Required := by
  refine priced 9999 [(238,p 0x74e5a872d239682ea94629334618830c2),(79,p 0x74e5a872d239682ea92629134618830c2),(318,p 0x74e5a862d22d682a990628d2c518828c2),(1111,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8753 : Forces 15 137 12 [1,3,0,0,9,0,0,5,0,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3883 : Forces 15 137 11 [1,3,0,0,9,0,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step8747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8748⟩, step8749⟩, True.intro⟩, step8750⟩, step8751⟩, True.intro⟩, step8752⟩, True.intro⟩, step8753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3884 : Forces 15 137 11 [1,3,0,0,9,0,0,5,0,0,10,7,6,2] [] Required := by
  refine priced 5001 [(513,p 0x7572d2826990628d2c518828c2),(128,p 0x5d5252826890628d1c318818c2)] ?_
  decide +kernel

theorem step1962 : Forces 15 137 10 [1,3,0,0,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step3877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3878⟩, step3879⟩, True.intro⟩, step3880⟩, step3881⟩, True.intro⟩, step3882⟩, step3883⟩, step3884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
