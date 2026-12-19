import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6386 : Forces 15 137 11 [1,3,0,0,9,0,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa990628f34518828c2),(2,p 0x1d2d6a2eaa688e628d24418820c2),(2,p 0x2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step6387 : Forces 15 137 11 [1,3,10,0,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step6388 : Forces 15 137 11 [1,3,0,10,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(154,p 0xe9cb5195d54c8314398834618830c2),(615,p 0xe9cb5195d54c8314398834518828c2),(154,p 0xe9cb5195554c8314398834518828c2),(462,p 0x5513c631818c6)] ?_
  decide +kernel

theorem step14887 : Forces 15 137 12 [1,3,0,0,9,10,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step14888 : Forces 15 137 12 [1,3,11,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14889 : Forces 15 137 12 [1,3,0,11,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(294,p 0x74e5a8eaea94730839441c834618830c2),(294,p 0x74e5a8caea92730839439c834618830c2),(294,p 0x74e5a8caaa92730839439c834518828c2),(589,p 0x9a239ce)] ?_
  decide +kernel

theorem step26406 : Forces 15 137 13 [1,3,0,0,9,10,11,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step26407 : Forces 15 137 13 [1,3,12,0,9,10,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26408 : Forces 15 137 13 [1,3,0,12,9,10,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step37752 : Forces 15 137 15 [1,3,0,0,9,10,11,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37753 : Forces 15 137 15 [1,3,14,0,9,10,11,12,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37754 : Forces 15 137 15 [1,3,0,14,9,10,11,12,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step41682 : Forces 15 137 17 [1,3,0,0,9,10,11,12,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b40f34518828c2),(2,p 0x1d2d6a16b48d24418820c2),(2,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step41683 : Forces 15 137 17 [1,3,16,0,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42408 : Forces 15 137 18 [1,3,0,16,9,10,11,12,14,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42409 : Forces 15 137 18 [1,3,17,16,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42410 : Forces 15 137 18 [1,3,0,16,9,10,11,12,14,6,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step41684 : Forces 15 137 17 [1,3,0,16,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41685 : Forces 15 137 17 [1,3,0,0,9,10,11,12,14,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 14 37 ?_
  decide +kernel

theorem step40105 : Forces 15 137 16 [1,3,0,0,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41683⟩, step41684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37755 : Forces 15 137 15 [1,3,0,0,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40105
  decide +kernel

theorem step37756 : Forces 15 137 15 [1,3,0,0,9,10,11,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step33888 : Forces 15 137 14 [1,3,0,0,9,10,11,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37753⟩, step37754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37755⟩, True.intro⟩, step37756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26409 : Forces 15 137 13 [1,3,0,0,9,10,11,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33888
  decide +kernel

theorem step26410 : Forces 15 137 13 [1,3,0,0,9,10,11,0,12,6,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step26411 : Forces 15 137 13 [1,3,0,0,9,10,11,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250610828f34518828c2),(2,p 0x5d5250710830d24418820c2),(2,p 0x2a99083891c318818c2)] ?_
  decide +kernel

theorem step14890 : Forces 15 137 12 [1,3,0,0,9,10,11,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26407⟩, step26408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26409⟩, step26410⟩, True.intro⟩, step26411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26412 : Forces 15 137 13 [1,3,0,0,9,10,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26413 : Forces 15 137 13 [1,3,12,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26414 : Forces 15 137 13 [1,3,0,12,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a92730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(909,p 0x94a439ce)] ?_
  decide +kernel

theorem step37757 : Forces 15 137 15 [1,3,0,0,9,10,12,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37758 : Forces 15 137 15 [1,3,14,0,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37759 : Forces 15 137 15 [1,3,0,14,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step37760 : Forces 15 137 15 [1,3,0,0,9,10,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step37761 : Forces 15 137 15 [1,3,0,0,9,10,12,11,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33889 : Forces 15 137 14 [1,3,0,0,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37758⟩, step37759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37760⟩, True.intro⟩, step37761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26415 : Forces 15 137 13 [1,3,0,0,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33889
  decide +kernel

theorem step26416 : Forces 15 137 13 [1,3,0,0,9,10,0,11,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step26417 : Forces 15 137 13 [1,3,0,0,9,10,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14891 : Forces 15 137 12 [1,3,0,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26413⟩, step26414⟩, True.intro⟩, True.intro⟩, step26415⟩, True.intro⟩, step26416⟩, True.intro⟩, step26417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14892 : Forces 15 137 12 [1,3,0,0,9,10,0,0,11,6,0,8,5,2] [] Required := by
  refine priced 5002 [(345,p 0x74e5a872d265528e612728f34618830c2),(172,p 0x2d6b2278e73091c318818c2),(345,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step14893 : Forces 15 137 12 [1,3,0,0,9,10,0,0,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step6389 : Forces 15 137 11 [1,3,0,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14888⟩, step14889⟩, True.intro⟩, True.intro⟩, step14890⟩, step14891⟩, step14892⟩, True.intro⟩, step14893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14894 : Forces 15 137 12 [1,3,0,0,9,0,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c990628f34518828c2),(2,p 0xe96b51754941c88e628d24418820c2),(2,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14895 : Forces 15 137 12 [1,3,11,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14896 : Forces 15 137 12 [1,3,0,11,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step14897 : Forces 15 137 12 [1,3,0,0,9,11,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8caa520e250610828f2c518828c2),(477,p 0x2d6b2a89083891c318818c2),(476,p 0x264210)] ?_
  decide +kernel

theorem step26418 : Forces 15 137 13 [1,3,0,0,9,0,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26419 : Forces 15 137 13 [1,3,12,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26420 : Forces 15 137 13 [1,3,0,12,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step26421 : Forces 15 137 13 [1,3,0,0,9,12,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step26422 : Forces 15 137 13 [1,3,0,0,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step26423 : Forces 15 137 13 [1,3,0,0,9,0,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14898 : Forces 15 137 12 [1,3,0,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26419⟩, step26420⟩, True.intro⟩, step26421⟩, True.intro⟩, True.intro⟩, step26422⟩, True.intro⟩, step26423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26424 : Forces 15 137 13 [1,3,0,0,9,0,10,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step26425 : Forces 15 137 13 [1,3,12,0,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26426 : Forces 15 137 13 [1,3,0,12,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x3a72d439692e520e549314418834618830c2),(3,p 0x3a72d42d692a520e44831439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step26427 : Forces 15 137 13 [1,3,0,0,9,12,10,0,11,6,0,8,5,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d439692e520e290612828f34518828c2),(416,p 0x3a72d431692a520e250610828f2c518828c2),(417,p 0x2d6b1084091c318818c2),(833,p 0x21081218c6)] ?_
  decide +kernel

theorem step26428 : Forces 15 137 13 [1,3,0,0,9,0,10,12,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0x1d396a1cb48b5a0a90628f2c518828c2),(385,p 0xc63091c318818c2),(1923,p 0x18c61218c6)] ?_
  decide +kernel

theorem step26429 : Forces 15 137 13 [1,3,0,0,9,0,10,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14899 : Forces 15 137 12 [1,3,0,0,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26425⟩, step26426⟩, True.intro⟩, step26427⟩, True.intro⟩, step26428⟩, True.intro⟩, True.intro⟩, step26429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14900 : Forces 15 137 12 [1,3,0,0,9,0,10,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c990628f34518828c2),(2,p 0x1754941c88e628d24418820c2),(2,p 0x154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6390 : Forces 15 137 11 [1,3,0,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14895⟩, step14896⟩, True.intro⟩, step14897⟩, True.intro⟩, step14898⟩, step14899⟩, True.intro⟩, step14900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14901 : Forces 15 137 12 [1,3,0,0,9,0,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14902 : Forces 15 137 12 [1,3,11,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14903 : Forces 15 137 12 [1,3,0,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94941544731431882c518828c2),(2,p 0x25291e318c)] ?_
  decide +kernel

theorem step26430 : Forces 15 137 13 [1,3,0,0,9,11,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26431 : Forces 15 137 13 [1,3,12,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26432 : Forces 15 137 13 [1,3,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a92730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(909,p 0x94a439ce)] ?_
  decide +kernel

theorem step37762 : Forces 15 137 15 [1,3,0,0,9,11,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37763 : Forces 15 137 15 [1,3,14,0,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37764 : Forces 15 137 15 [1,3,0,14,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step37765 : Forces 15 137 15 [1,3,0,0,9,11,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step37766 : Forces 15 137 15 [1,3,0,0,9,11,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33890 : Forces 15 137 14 [1,3,0,0,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37763⟩, step37764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37765⟩, True.intro⟩, step37766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26433 : Forces 15 137 13 [1,3,0,0,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33890
  decide +kernel

theorem step26434 : Forces 15 137 13 [1,3,0,0,9,11,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612728f34618830c2),(666,p 0xb5ac88e730b1c318818c2)] ?_
  decide +kernel

theorem step26435 : Forces 15 137 13 [1,3,0,0,9,11,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step14904 : Forces 15 137 12 [1,3,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26431⟩, step26432⟩, True.intro⟩, True.intro⟩, step26433⟩, True.intro⟩, step26434⟩, True.intro⟩, step26435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26436 : Forces 15 137 13 [1,3,0,0,9,0,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26437 : Forces 15 137 13 [1,3,12,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26438 : Forces 15 137 13 [1,3,0,12,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step26439 : Forces 15 137 13 [1,3,0,0,9,12,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step26440 : Forces 15 137 13 [1,3,0,0,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step26441 : Forces 15 137 13 [1,3,0,0,9,0,11,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14905 : Forces 15 137 12 [1,3,0,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26437⟩, step26438⟩, True.intro⟩, step26439⟩, True.intro⟩, True.intro⟩, step26440⟩, True.intro⟩, step26441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14906 : Forces 15 137 12 [1,3,0,0,9,0,0,10,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e5a872d22d682aa90628f34518828c2),(715,p 0x2d6b2268c628b1c318818c2),(714,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step14907 : Forces 15 137 12 [1,3,0,0,9,0,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6391 : Forces 15 137 11 [1,3,0,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14902⟩, step14903⟩, True.intro⟩, step14904⟩, step14905⟩, True.intro⟩, step14906⟩, True.intro⟩, step14907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6392 : Forces 15 137 11 [1,3,0,0,9,0,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a4baaa90628f34518828c2),(385,p 0x2278c63091c318818c2),(1154,p 0x44f18c61218c6)] ?_
  decide +kernel

theorem step6393 : Forces 15 137 11 [1,3,0,0,9,0,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa990628f34518828c2),(2,p 0x2eaa688e628d24418820c2),(2,p 0x2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2628 : Forces 15 137 10 [1,3,0,0,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step6386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6387⟩, step6388⟩, True.intro⟩, step6389⟩, step6390⟩, step6391⟩, step6392⟩, True.intro⟩, step6393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6394 : Forces 15 137 11 [1,3,0,0,0,9,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6395 : Forces 15 137 11 [1,3,10,0,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step14908 : Forces 15 137 12 [1,3,0,10,0,9,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step14909 : Forces 15 137 12 [1,3,11,10,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14910 : Forces 15 137 12 [1,3,0,10,11,9,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(294,p 0x74e5a8eaea94730839441c834618830c2),(294,p 0x74e5a8caea92730839439c834618830c2),(294,p 0x74e5a8caaa92730839439c834518828c2),(589,p 0x9a239ce)] ?_
  decide +kernel

theorem step26442 : Forces 15 137 13 [1,3,0,10,0,9,11,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26443 : Forces 15 137 13 [1,3,12,10,0,9,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26444 : Forces 15 137 13 [1,3,0,10,12,9,11,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step37767 : Forces 15 137 15 [1,3,0,10,0,9,11,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37768 : Forces 15 137 15 [1,3,14,10,0,9,11,12,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step37769 : Forces 15 137 15 [1,3,0,10,14,9,11,12,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step37770 : Forces 15 137 15 [1,3,0,10,0,9,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37771 : Forces 15 137 15 [1,3,0,10,0,9,11,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33891 : Forces 15 137 14 [1,3,0,10,0,9,11,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37768⟩, True.intro⟩, step37769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37770⟩, True.intro⟩, step37771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26445 : Forces 15 137 13 [1,3,0,10,0,9,11,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33891
  decide +kernel

theorem step37772 : Forces 15 137 15 [1,3,0,10,0,9,11,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37773 : Forces 15 137 15 [1,3,14,10,0,9,11,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37774 : Forces 15 137 15 [1,3,0,10,14,9,11,0,12,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a418420a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step41686 : Forces 15 137 17 [1,3,0,10,0,9,11,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41687 : Forces 15 137 17 [1,3,16,10,0,9,11,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step41688 : Forces 15 137 17 [1,3,0,10,16,9,11,14,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step41689 : Forces 15 137 17 [1,3,0,10,0,9,11,14,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 14 37 ?_
  decide +kernel

theorem step40106 : Forces 15 137 16 [1,3,0,10,0,9,11,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41687⟩, True.intro⟩, step41688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37775 : Forces 15 137 15 [1,3,0,10,0,9,11,14,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40106
  decide +kernel

theorem step37776 : Forces 15 137 15 [1,3,0,10,0,9,11,0,12,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33892 : Forces 15 137 14 [1,3,0,10,0,9,11,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37773⟩, True.intro⟩, step37774⟩, True.intro⟩, True.intro⟩, step37775⟩, True.intro⟩, True.intro⟩, step37776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26446 : Forces 15 137 13 [1,3,0,10,0,9,11,0,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33892
  decide +kernel

theorem step26447 : Forces 15 137 13 [1,3,0,10,0,9,11,0,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14911 : Forces 15 137 12 [1,3,0,10,0,9,11,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26443⟩, True.intro⟩, step26444⟩, True.intro⟩, True.intro⟩, step26445⟩, step26446⟩, True.intro⟩, step26447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26448 : Forces 15 137 13 [1,3,0,10,0,9,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26449 : Forces 15 137 13 [1,3,12,10,0,9,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26450 : Forces 15 137 13 [1,3,0,10,12,9,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a92730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(909,p 0x94a439ce)] ?_
  decide +kernel

theorem step37777 : Forces 15 137 15 [1,3,0,10,0,9,12,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37778 : Forces 15 137 15 [1,3,14,10,0,9,12,11,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step37779 : Forces 15 137 15 [1,3,0,10,14,9,12,11,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step41690 : Forces 15 137 17 [1,3,0,10,0,9,12,11,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41691 : Forces 15 137 17 [1,3,16,10,0,9,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41692 : Forces 15 137 17 [1,3,0,10,16,9,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step41693 : Forces 15 137 17 [1,3,0,10,0,9,12,11,14,6,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step40107 : Forces 15 137 16 [1,3,0,10,0,9,12,11,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41691⟩, True.intro⟩, step41692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37780 : Forces 15 137 15 [1,3,0,10,0,9,12,11,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40107
  decide +kernel

theorem step37781 : Forces 15 137 15 [1,3,0,10,0,9,12,11,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33893 : Forces 15 137 14 [1,3,0,10,0,9,12,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37778⟩, True.intro⟩, step37779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37780⟩, True.intro⟩, step37781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26451 : Forces 15 137 13 [1,3,0,10,0,9,12,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33893
  decide +kernel

theorem step37782 : Forces 15 137 15 [1,3,0,10,0,9,0,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37783 : Forces 15 137 15 [1,3,14,10,0,9,0,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37784 : Forces 15 137 15 [1,3,0,10,14,9,0,11,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37785 : Forces 15 137 15 [1,3,0,10,0,9,14,11,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step37786 : Forces 15 137 15 [1,3,0,10,0,9,0,11,12,6,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33894 : Forces 15 137 14 [1,3,0,10,0,9,0,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37783⟩, True.intro⟩, step37784⟩, True.intro⟩, step37785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26452 : Forces 15 137 13 [1,3,0,10,0,9,0,11,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33894
  decide +kernel

theorem step26453 : Forces 15 137 13 [1,3,0,10,0,9,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14912 : Forces 15 137 12 [1,3,0,10,0,9,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26449⟩, True.intro⟩, step26450⟩, True.intro⟩, step26451⟩, True.intro⟩, step26452⟩, True.intro⟩, step26453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26454 : Forces 15 137 13 [1,3,0,10,0,9,0,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step26455 : Forces 15 137 13 [1,3,12,10,0,9,0,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26456 : Forces 15 137 13 [1,3,0,10,12,9,0,0,11,6,0,8,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step26457 : Forces 15 137 13 [1,3,0,10,0,9,12,0,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290622394834618830c2),(370,p 0x16b588420294a1c318818c2),(1482,p 0x4210)] ?_
  decide +kernel

theorem step37787 : Forces 15 137 15 [1,3,0,10,0,9,0,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37788 : Forces 15 137 15 [1,3,14,10,0,9,0,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step37789 : Forces 15 137 15 [1,3,0,10,14,9,0,12,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37790 : Forces 15 137 15 [1,3,0,10,0,9,14,12,11,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step37791 : Forces 15 137 15 [1,3,0,10,0,9,0,12,11,6,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33895 : Forces 15 137 14 [1,3,0,10,0,9,0,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37788⟩, True.intro⟩, step37789⟩, True.intro⟩, step37790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26458 : Forces 15 137 13 [1,3,0,10,0,9,0,12,11,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33895
  decide +kernel

theorem step26459 : Forces 15 137 13 [1,3,0,10,0,9,0,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step14913 : Forces 15 137 12 [1,3,0,10,0,9,0,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26455⟩, True.intro⟩, step26456⟩, True.intro⟩, step26457⟩, step26458⟩, True.intro⟩, True.intro⟩, step26459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14914 : Forces 15 137 12 [1,3,0,10,0,9,0,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step6396 : Forces 15 137 11 [1,3,0,10,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14909⟩, True.intro⟩, step14910⟩, True.intro⟩, step14911⟩, step14912⟩, step14913⟩, True.intro⟩, step14914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14915 : Forces 15 137 12 [1,3,0,0,10,9,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step14916 : Forces 15 137 12 [1,3,11,0,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14917 : Forces 15 137 12 [1,3,0,11,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(294,p 0x74e5a8eaea94730839441c834618830c2),(294,p 0x74e5a8caea92730839439c834618830c2),(294,p 0x74e5a8caaa92730839439c834518828c2),(589,p 0x9a239ce)] ?_
  decide +kernel

theorem step26460 : Forces 15 137 13 [1,3,0,0,10,9,11,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step26461 : Forces 15 137 13 [1,3,12,0,10,9,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26462 : Forces 15 137 13 [1,3,0,12,10,9,11,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step37792 : Forces 15 137 15 [1,3,0,0,10,9,11,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37793 : Forces 15 137 15 [1,3,14,0,10,9,11,12,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37794 : Forces 15 137 15 [1,3,0,14,10,9,11,12,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37795 : Forces 15 137 15 [1,3,0,0,10,9,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37796 : Forces 15 137 15 [1,3,0,0,10,9,11,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33896 : Forces 15 137 14 [1,3,0,0,10,9,11,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37793⟩, step37794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37795⟩, True.intro⟩, step37796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26463 : Forces 15 137 13 [1,3,0,0,10,9,11,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33896
  decide +kernel

theorem step26464 : Forces 15 137 13 [1,3,0,0,10,9,11,0,12,6,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step26465 : Forces 15 137 13 [1,3,0,0,10,9,11,0,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14918 : Forces 15 137 12 [1,3,0,0,10,9,11,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26461⟩, step26462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26463⟩, step26464⟩, True.intro⟩, step26465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26466 : Forces 15 137 13 [1,3,0,0,10,9,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26467 : Forces 15 137 13 [1,3,12,0,10,9,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26468 : Forces 15 137 13 [1,3,0,12,10,9,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a92730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(909,p 0x94a439ce)] ?_
  decide +kernel

theorem step37797 : Forces 15 137 15 [1,3,0,0,10,9,12,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37798 : Forces 15 137 15 [1,3,14,0,10,9,12,11,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37799 : Forces 15 137 15 [1,3,0,14,10,9,12,11,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37800 : Forces 15 137 15 [1,3,0,0,10,9,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step37801 : Forces 15 137 15 [1,3,0,0,10,9,12,11,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x325a50292712930f34518828c2),(2,p 0x17292812938d24418820c2),(2,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step33897 : Forces 15 137 14 [1,3,0,0,10,9,12,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37798⟩, step37799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37800⟩, True.intro⟩, step37801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26469 : Forces 15 137 13 [1,3,0,0,10,9,12,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33897
  decide +kernel

theorem step26470 : Forces 15 137 13 [1,3,0,0,10,9,0,11,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step26471 : Forces 15 137 13 [1,3,0,0,10,9,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14919 : Forces 15 137 12 [1,3,0,0,10,9,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26467⟩, step26468⟩, True.intro⟩, True.intro⟩, step26469⟩, True.intro⟩, step26470⟩, True.intro⟩, step26471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14920 : Forces 15 137 12 [1,3,0,0,10,9,0,0,11,6,0,8,5,2] [] Required := by
  refine priced 5002 [(345,p 0x74e5a872d265528e612728f34618830c2),(172,p 0x2d6b2278e73091c318818c2),(345,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step14921 : Forces 15 137 12 [1,3,0,0,10,9,0,0,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step6397 : Forces 15 137 11 [1,3,0,0,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14916⟩, step14917⟩, True.intro⟩, True.intro⟩, step14918⟩, step14919⟩, step14920⟩, True.intro⟩, step14921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
