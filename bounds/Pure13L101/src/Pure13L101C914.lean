import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32916 : Forces 13 101 9 [1,3,0,0,0,6,0,5,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step32917 : Forces 13 101 9 [1,3,8,0,0,6,0,5,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step70584 : Forces 13 101 10 [1,3,0,8,0,6,0,5,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70585 : Forces 13 101 10 [1,3,9,8,0,6,0,5,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step70586 : Forces 13 101 10 [1,3,0,8,9,6,0,5,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70587 : Forces 13 101 10 [1,3,0,8,0,6,9,5,7,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70588 : Forces 13 101 10 [1,3,0,8,0,6,0,5,7,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step128292 : Forces 13 101 11 [1,3,0,8,0,6,0,5,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step436936 : Forces 13 101 16 [1,3,10,8,0,6,0,5,7,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step436937 : Forces 13 101 16 [1,3,10,8,15,6,0,5,7,0,9,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step436938 : Forces 13 101 16 [1,3,10,8,0,6,15,5,7,0,9,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step436939 : Forces 13 101 16 [1,3,10,8,0,6,0,5,7,15,9,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step415425 : Forces 13 101 15 [1,3,10,8,0,6,0,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step436936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436937⟩, True.intro⟩, step436938⟩, True.intro⟩, True.intro⟩, step436939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371706 : Forces 13 101 14 [1,3,10,8,0,6,0,5,7,0,9,2] [] Required := by
  refine advance 0 3 ?_ step415425
  decide +kernel

theorem step293414 : Forces 13 101 13 [1,3,10,8,0,6,0,5,7,0,9,2] [] Required := by
  refine advance 1 3 ?_ step371706
  decide +kernel

theorem step202820 : Forces 13 101 12 [1,3,10,8,0,6,0,5,7,0,9,2] [] Required := by
  refine advance 7 9 ?_ step293414
  decide +kernel

theorem step128293 : Forces 13 101 11 [1,3,10,8,0,6,0,5,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202820
  decide +kernel

theorem step128294 : Forces 13 101 11 [1,3,0,8,10,6,0,5,7,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step371707 : Forces 13 101 14 [1,3,0,8,0,6,10,5,7,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371708 : Forces 13 101 14 [1,3,13,8,0,6,10,5,7,0,9,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step371709 : Forces 13 101 14 [1,3,0,8,13,6,10,5,7,0,9,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step371710 : Forces 13 101 14 [1,3,0,8,0,6,10,5,7,13,9,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step293415 : Forces 13 101 13 [1,3,0,8,0,6,10,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step371707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371708⟩, True.intro⟩, step371709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202821 : Forces 13 101 12 [1,3,0,8,0,6,10,5,7,0,9,2] [] Required := by
  refine advance 7 9 ?_ step293415
  decide +kernel

theorem step128295 : Forces 13 101 11 [1,3,0,8,0,6,10,5,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step202821
  decide +kernel

theorem step128296 : Forces 13 101 11 [1,3,0,8,0,6,0,5,7,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70589 : Forces 13 101 10 [1,3,0,8,0,6,0,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step128292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128293⟩, True.intro⟩, step128294⟩, True.intro⟩, step128295⟩, True.intro⟩, True.intro⟩, step128296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32918 : Forces 13 101 9 [1,3,0,8,0,6,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step70584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70585⟩, True.intro⟩, step70586⟩, True.intro⟩, step70587⟩, True.intro⟩, True.intro⟩, step70588⟩, step70589⟩, True.intro⟩
  decide +kernel

theorem step70590 : Forces 13 101 10 [1,3,0,0,8,6,0,5,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step70591 : Forces 13 101 10 [1,3,9,0,8,6,0,5,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step70592 : Forces 13 101 10 [1,3,0,9,8,6,0,5,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70593 : Forces 13 101 10 [1,3,0,0,8,6,9,5,7,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step70594 : Forces 13 101 10 [1,3,0,0,8,6,0,5,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step128297 : Forces 13 101 11 [1,3,0,0,8,6,0,5,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step128298 : Forces 13 101 11 [1,3,10,0,8,6,0,5,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step128299 : Forces 13 101 11 [1,3,0,10,8,6,0,5,7,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step128300 : Forces 13 101 11 [1,3,0,0,8,6,10,5,7,0,9,2] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520628e294614a29134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step371711 : Forces 13 101 14 [1,3,0,0,8,6,0,5,7,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step371712 : Forces 13 101 14 [1,3,13,0,8,6,0,5,7,10,9,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step371713 : Forces 13 101 14 [1,3,0,13,8,6,0,5,7,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step371714 : Forces 13 101 14 [1,3,0,0,8,6,13,5,7,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step293416 : Forces 13 101 13 [1,3,0,0,8,6,0,5,7,10,9,2] [] Required := by
  refine splitGap ?_ step371711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371712⟩, step371713⟩, True.intro⟩, True.intro⟩, step371714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202822 : Forces 13 101 12 [1,3,0,0,8,6,0,5,7,10,9,2] [] Required := by
  refine advance 7 9 ?_ step293416
  decide +kernel

theorem step128301 : Forces 13 101 11 [1,3,0,0,8,6,0,5,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202822
  decide +kernel

theorem step70595 : Forces 13 101 10 [1,3,0,0,8,6,0,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step128297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128298⟩, step128299⟩, True.intro⟩, True.intro⟩, step128300⟩, True.intro⟩, True.intro⟩, step128301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32919 : Forces 13 101 9 [1,3,0,0,8,6,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step70590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70591⟩, step70592⟩, True.intro⟩, True.intro⟩, step70593⟩, True.intro⟩, True.intro⟩, step70594⟩, step70595⟩, True.intro⟩
  decide +kernel

theorem step32920 : Forces 13 101 9 [1,3,0,0,0,6,8,5,7,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step32921 : Forces 13 101 9 [1,3,0,0,0,6,0,5,7,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step70596 : Forces 13 101 10 [1,3,0,0,0,6,0,5,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step70597 : Forces 13 101 10 [1,3,9,0,0,6,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step202823 : Forces 13 101 12 [1,3,0,9,0,6,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step371715 : Forces 13 101 14 [1,3,11,9,0,6,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446082 : Forces 13 101 17 [1,3,11,9,13,6,0,5,7,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446083 : Forces 13 101 17 [1,3,11,9,13,6,16,5,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step446084 : Forces 13 101 17 [1,3,11,9,13,6,0,5,7,16,8,2] [] Required := by
  refine collision 0 4 9 11 24 ?_
  decide +kernel

theorem step436940 : Forces 13 101 16 [1,3,11,9,13,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step446082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446083⟩, True.intro⟩, True.intro⟩, step446084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415426 : Forces 13 101 15 [1,3,11,9,13,6,0,5,7,0,8,2] [] Required := by
  refine advance 0 3 ?_ step436940
  decide +kernel

theorem step371716 : Forces 13 101 14 [1,3,11,9,13,6,0,5,7,0,8,2] [] Required := by
  refine advance 1 3 ?_ step415426
  decide +kernel

theorem step371717 : Forces 13 101 14 [1,3,11,9,0,6,13,5,7,0,8,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step371718 : Forces 13 101 14 [1,3,11,9,0,6,0,5,7,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step293417 : Forces 13 101 13 [1,3,11,9,0,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371716⟩, True.intro⟩, step371717⟩, True.intro⟩, True.intro⟩, step371718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202824 : Forces 13 101 12 [1,3,11,9,0,6,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293417
  decide +kernel

theorem step371719 : Forces 13 101 14 [1,3,0,9,11,6,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step371720 : Forces 13 101 14 [1,3,13,9,11,6,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step371721 : Forces 13 101 14 [1,3,0,9,11,6,13,5,7,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step371722 : Forces 13 101 14 [1,3,0,9,11,6,0,5,7,13,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step293418 : Forces 13 101 13 [1,3,0,9,11,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371721⟩, True.intro⟩, True.intro⟩, step371722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202825 : Forces 13 101 12 [1,3,0,9,11,6,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293418
  decide +kernel

theorem step371723 : Forces 13 101 14 [1,3,0,9,0,6,11,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371724 : Forces 13 101 14 [1,3,13,9,0,6,11,5,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371725 : Forces 13 101 14 [1,3,0,9,13,6,11,5,7,0,8,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step371726 : Forces 13 101 14 [1,3,0,9,0,6,11,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293419 : Forces 13 101 13 [1,3,0,9,0,6,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371724⟩, True.intro⟩, step371725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202826 : Forces 13 101 12 [1,3,0,9,0,6,11,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293419
  decide +kernel

theorem step202827 : Forces 13 101 12 [1,3,0,9,0,6,0,5,7,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128302 : Forces 13 101 11 [1,3,0,9,0,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202824⟩, True.intro⟩, step202825⟩, True.intro⟩, step202826⟩, True.intro⟩, True.intro⟩, step202827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70598 : Forces 13 101 10 [1,3,0,9,0,6,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128302
  decide +kernel

theorem step202828 : Forces 13 101 12 [1,3,0,0,9,6,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step202829 : Forces 13 101 12 [1,3,11,0,9,6,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step371727 : Forces 13 101 14 [1,3,0,11,9,6,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step371728 : Forces 13 101 14 [1,3,13,11,9,6,0,5,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step371729 : Forces 13 101 14 [1,3,0,11,9,6,13,5,7,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step371730 : Forces 13 101 14 [1,3,0,11,9,6,0,5,7,13,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step293420 : Forces 13 101 13 [1,3,0,11,9,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371729⟩, True.intro⟩, True.intro⟩, step371730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202830 : Forces 13 101 12 [1,3,0,11,9,6,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293420
  decide +kernel

theorem step371731 : Forces 13 101 14 [1,3,0,0,9,6,11,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371732 : Forces 13 101 14 [1,3,13,0,9,6,11,5,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371733 : Forces 13 101 14 [1,3,0,13,9,6,11,5,7,0,8,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step371734 : Forces 13 101 14 [1,3,0,0,9,6,11,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293421 : Forces 13 101 13 [1,3,0,0,9,6,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371732⟩, step371733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202831 : Forces 13 101 12 [1,3,0,0,9,6,11,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293421
  decide +kernel

theorem step371735 : Forces 13 101 14 [1,3,0,0,9,6,0,5,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step415427 : Forces 13 101 15 [1,3,13,0,9,6,0,5,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step415428 : Forces 13 101 15 [1,3,13,14,9,6,0,5,7,11,8,2] [] Required := by
  refine collision 0 4 7 11 31 ?_
  decide +kernel

theorem step415429 : Forces 13 101 15 [1,3,13,0,9,6,14,5,7,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step371736 : Forces 13 101 14 [1,3,13,0,9,6,0,5,7,11,8,2] [] Required := by
  refine splitGap ?_ step415427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415428⟩, True.intro⟩, True.intro⟩, step415429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371737 : Forces 13 101 14 [1,3,0,13,9,6,0,5,7,11,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step371738 : Forces 13 101 14 [1,3,0,0,9,6,13,5,7,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step293422 : Forces 13 101 13 [1,3,0,0,9,6,0,5,7,11,8,2] [] Required := by
  refine splitGap ?_ step371735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371736⟩, step371737⟩, True.intro⟩, True.intro⟩, step371738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202832 : Forces 13 101 12 [1,3,0,0,9,6,0,5,7,11,8,2] [] Required := by
  refine advance 7 9 ?_ step293422
  decide +kernel

theorem step128303 : Forces 13 101 11 [1,3,0,0,9,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202829⟩, step202830⟩, True.intro⟩, True.intro⟩, step202831⟩, True.intro⟩, True.intro⟩, step202832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70599 : Forces 13 101 10 [1,3,0,0,9,6,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128303
  decide +kernel

theorem step202833 : Forces 13 101 12 [1,3,0,0,0,6,9,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202834 : Forces 13 101 12 [1,3,11,0,0,6,9,5,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step371739 : Forces 13 101 14 [1,3,0,11,0,6,9,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371740 : Forces 13 101 14 [1,3,13,11,0,6,9,5,7,0,8,2] [] Required := by
  refine collision 1 4 5 9 27 ?_
  decide +kernel

theorem step371741 : Forces 13 101 14 [1,3,0,11,13,6,9,5,7,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step371742 : Forces 13 101 14 [1,3,0,11,0,6,9,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step293423 : Forces 13 101 13 [1,3,0,11,0,6,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371740⟩, True.intro⟩, step371741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202835 : Forces 13 101 12 [1,3,0,11,0,6,9,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293423
  decide +kernel

theorem step202836 : Forces 13 101 12 [1,3,0,0,11,6,9,5,7,0,8,2] [] Required := by
  refine priced 9999 [(577,p 0x64c5246290314714a31134618830c2),(192,p 0x326292314814a38d2c418820c2),(577,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step202837 : Forces 13 101 12 [1,3,0,0,0,6,9,5,7,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step128304 : Forces 13 101 11 [1,3,0,0,0,6,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202834⟩, step202835⟩, step202836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70600 : Forces 13 101 10 [1,3,0,0,0,6,9,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128304
  decide +kernel

theorem step70601 : Forces 13 101 10 [1,3,0,0,0,6,0,5,7,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step32922 : Forces 13 101 9 [1,3,0,0,0,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step70596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70597⟩, step70598⟩, step70599⟩, True.intro⟩, step70600⟩, True.intro⟩, True.intro⟩, step70601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14600 : Forces 13 101 8 [1,3,0,0,0,6,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step32916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32917⟩, step32918⟩, step32919⟩, True.intro⟩, step32920⟩, True.intro⟩, True.intro⟩, step32921⟩, step32922⟩, True.intro⟩
  decide +kernel

theorem step32923 : Forces 13 101 9 [1,3,0,0,0,6,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step70602 : Forces 13 101 10 [1,3,8,0,0,6,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step70603 : Forces 13 101 10 [1,3,8,9,0,6,0,5,0,7,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step128305 : Forces 13 101 11 [1,3,8,0,9,6,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128306 : Forces 13 101 11 [1,3,8,10,9,6,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128307 : Forces 13 101 11 [1,3,8,0,9,6,10,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128308 : Forces 13 101 11 [1,3,8,0,9,6,0,5,10,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128309 : Forces 13 101 11 [1,3,8,0,9,6,0,5,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70604 : Forces 13 101 10 [1,3,8,0,9,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128306⟩, True.intro⟩, True.intro⟩, step128307⟩, True.intro⟩, step128308⟩, True.intro⟩, step128309⟩, True.intro⟩
  decide +kernel

theorem step70605 : Forces 13 101 10 [1,3,8,0,0,6,9,5,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step70606 : Forces 13 101 10 [1,3,8,0,0,6,0,5,9,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step70607 : Forces 13 101 10 [1,3,8,0,0,6,0,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32924 : Forces 13 101 9 [1,3,8,0,0,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70603⟩, step70604⟩, True.intro⟩, step70605⟩, True.intro⟩, step70606⟩, True.intro⟩, step70607⟩, True.intro⟩
  decide +kernel

theorem step70608 : Forces 13 101 10 [1,3,0,8,0,6,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70609 : Forces 13 101 10 [1,3,9,8,0,6,0,5,0,7,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step128310 : Forces 13 101 11 [1,3,0,8,9,6,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128311 : Forces 13 101 11 [1,3,10,8,9,6,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128312 : Forces 13 101 11 [1,3,0,8,9,6,10,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128313 : Forces 13 101 11 [1,3,0,8,9,6,0,5,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step128314 : Forces 13 101 11 [1,3,0,8,9,6,0,5,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step70610 : Forces 13 101 10 [1,3,0,8,9,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128312⟩, True.intro⟩, step128313⟩, True.intro⟩, step128314⟩, True.intro⟩
  decide +kernel

theorem step128315 : Forces 13 101 11 [1,3,0,8,0,6,9,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128316 : Forces 13 101 11 [1,3,10,8,0,6,9,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step202838 : Forces 13 101 12 [1,3,0,8,10,6,9,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step202839 : Forces 13 101 12 [1,3,11,8,10,6,9,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step202840 : Forces 13 101 12 [1,3,0,8,10,6,9,5,11,7,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step202841 : Forces 13 101 12 [1,3,0,8,10,6,9,5,0,7,11,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step128317 : Forces 13 101 11 [1,3,0,8,10,6,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202840⟩, True.intro⟩, step202841⟩, True.intro⟩
  decide +kernel

theorem step128318 : Forces 13 101 11 [1,3,0,8,0,6,9,5,10,7,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step202842 : Forces 13 101 12 [1,3,0,8,0,6,9,5,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step202843 : Forces 13 101 12 [1,3,11,8,0,6,9,5,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step202844 : Forces 13 101 12 [1,3,0,8,11,6,9,5,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step202845 : Forces 13 101 12 [1,3,0,8,0,6,9,5,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step128319 : Forces 13 101 11 [1,3,0,8,0,6,9,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step202842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202843⟩, True.intro⟩, step202844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70611 : Forces 13 101 10 [1,3,0,8,0,6,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128316⟩, True.intro⟩, step128317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128318⟩, True.intro⟩, step128319⟩, True.intro⟩
  decide +kernel

theorem step70612 : Forces 13 101 10 [1,3,0,8,0,6,0,5,9,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step128320 : Forces 13 101 11 [1,3,0,8,0,6,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128321 : Forces 13 101 11 [1,3,10,8,0,6,0,5,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step128322 : Forces 13 101 11 [1,3,0,8,10,6,0,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step128323 : Forces 13 101 11 [1,3,0,8,0,6,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step128324 : Forces 13 101 11 [1,3,0,8,0,6,0,5,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70613 : Forces 13 101 10 [1,3,0,8,0,6,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128321⟩, True.intro⟩, step128322⟩, True.intro⟩, step128323⟩, True.intro⟩, step128324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32925 : Forces 13 101 9 [1,3,0,8,0,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70609⟩, True.intro⟩, step70610⟩, True.intro⟩, step70611⟩, True.intro⟩, step70612⟩, True.intro⟩, step70613⟩, True.intro⟩
  decide +kernel

theorem step70614 : Forces 13 101 10 [1,3,0,0,8,6,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128325 : Forces 13 101 11 [1,3,9,0,8,6,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128326 : Forces 13 101 11 [1,3,9,10,8,6,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step202846 : Forces 13 101 12 [1,3,9,0,8,6,10,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step202847 : Forces 13 101 12 [1,3,9,11,8,6,10,5,0,7,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step202848 : Forces 13 101 12 [1,3,9,0,8,6,10,5,11,7,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202849 : Forces 13 101 12 [1,3,9,0,8,6,10,5,0,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step128327 : Forces 13 101 11 [1,3,9,0,8,6,10,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202848⟩, True.intro⟩, step202849⟩, True.intro⟩
  decide +kernel

theorem step128328 : Forces 13 101 11 [1,3,9,0,8,6,0,5,10,7,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a94730839468c41862083102),(740,p 0x3262d44473982108),(371,p 0xc96b50739c2108)] ?_
  decide +kernel

theorem step128329 : Forces 13 101 11 [1,3,9,0,8,6,0,5,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step70615 : Forces 13 101 10 [1,3,9,0,8,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128326⟩, True.intro⟩, True.intro⟩, step128327⟩, True.intro⟩, step128328⟩, True.intro⟩, step128329⟩, True.intro⟩
  decide +kernel

theorem step128330 : Forces 13 101 11 [1,3,0,9,8,6,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128331 : Forces 13 101 11 [1,3,10,9,8,6,0,5,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step128332 : Forces 13 101 11 [1,3,0,9,8,6,10,5,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step128333 : Forces 13 101 11 [1,3,0,9,8,6,0,5,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step128334 : Forces 13 101 11 [1,3,0,9,8,6,0,5,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step70616 : Forces 13 101 10 [1,3,0,9,8,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128332⟩, True.intro⟩, step128333⟩, True.intro⟩, step128334⟩, True.intro⟩
  decide +kernel

theorem step70617 : Forces 13 101 10 [1,3,0,0,8,6,9,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step70618 : Forces 13 101 10 [1,3,0,0,8,6,0,5,9,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step128335 : Forces 13 101 11 [1,3,0,0,8,6,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128336 : Forces 13 101 11 [1,3,10,0,8,6,0,5,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step128337 : Forces 13 101 11 [1,3,0,10,8,6,0,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step128338 : Forces 13 101 11 [1,3,0,0,8,6,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step293424 : Forces 13 101 13 [1,3,0,0,8,6,0,5,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293425 : Forces 13 101 13 [1,3,12,0,8,6,0,5,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step293426 : Forces 13 101 13 [1,3,0,12,8,6,0,5,10,7,9,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step293427 : Forces 13 101 13 [1,3,0,0,8,6,12,5,10,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step202850 : Forces 13 101 12 [1,3,0,0,8,6,0,5,10,7,9,2] [] Required := by
  refine splitGap ?_ step293424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293425⟩, step293426⟩, True.intro⟩, True.intro⟩, step293427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128339 : Forces 13 101 11 [1,3,0,0,8,6,0,5,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step202850
  decide +kernel

theorem step70619 : Forces 13 101 10 [1,3,0,0,8,6,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128336⟩, step128337⟩, True.intro⟩, True.intro⟩, step128338⟩, True.intro⟩, step128339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32926 : Forces 13 101 9 [1,3,0,0,8,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70615⟩, step70616⟩, True.intro⟩, True.intro⟩, step70617⟩, True.intro⟩, step70618⟩, True.intro⟩, step70619⟩, True.intro⟩
  decide +kernel

theorem step70620 : Forces 13 101 10 [1,3,0,0,0,6,8,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70621 : Forces 13 101 10 [1,3,9,0,0,6,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step128340 : Forces 13 101 11 [1,3,0,9,0,6,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128341 : Forces 13 101 11 [1,3,10,9,0,6,8,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128342 : Forces 13 101 11 [1,3,0,9,10,6,8,5,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step128343 : Forces 13 101 11 [1,3,0,9,0,6,8,5,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step128344 : Forces 13 101 11 [1,3,0,9,0,6,8,5,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step70622 : Forces 13 101 10 [1,3,0,9,0,6,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128341⟩, True.intro⟩, step128342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128343⟩, True.intro⟩, step128344⟩, True.intro⟩
  decide +kernel

theorem step128345 : Forces 13 101 11 [1,3,0,0,9,6,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128346 : Forces 13 101 11 [1,3,10,0,9,6,8,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128347 : Forces 13 101 11 [1,3,0,10,9,6,8,5,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step128348 : Forces 13 101 11 [1,3,0,0,9,6,8,5,10,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128349 : Forces 13 101 11 [1,3,0,0,9,6,8,5,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step70623 : Forces 13 101 10 [1,3,0,0,9,6,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128346⟩, step128347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128348⟩, True.intro⟩, step128349⟩, True.intro⟩
  decide +kernel

theorem step70624 : Forces 13 101 10 [1,3,0,0,0,6,8,5,9,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step128350 : Forces 13 101 11 [1,3,0,0,0,6,8,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step128351 : Forces 13 101 11 [1,3,10,0,0,6,8,5,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step293428 : Forces 13 101 13 [1,3,0,10,0,6,8,5,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293429 : Forces 13 101 13 [1,3,12,10,0,6,8,5,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step293430 : Forces 13 101 13 [1,3,0,10,12,6,8,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step293431 : Forces 13 101 13 [1,3,0,10,0,6,8,5,12,7,9,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step202851 : Forces 13 101 12 [1,3,0,10,0,6,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step293428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293429⟩, True.intro⟩, step293430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128352 : Forces 13 101 11 [1,3,0,10,0,6,8,5,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step202851
  decide +kernel

theorem step128353 : Forces 13 101 11 [1,3,0,0,10,6,8,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step128354 : Forces 13 101 11 [1,3,0,0,0,6,8,5,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step70625 : Forces 13 101 10 [1,3,0,0,0,6,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128351⟩, step128352⟩, step128353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32927 : Forces 13 101 9 [1,3,0,0,0,6,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70621⟩, step70622⟩, step70623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70624⟩, True.intro⟩, step70625⟩, True.intro⟩
  decide +kernel

theorem step32928 : Forces 13 101 9 [1,3,0,0,0,6,0,5,8,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step70626 : Forces 13 101 10 [1,3,0,0,0,6,0,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step202852 : Forces 13 101 12 [1,3,9,0,0,6,0,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step202853 : Forces 13 101 12 [1,3,9,11,0,6,0,5,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step202854 : Forces 13 101 12 [1,3,9,0,11,6,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step202855 : Forces 13 101 12 [1,3,9,0,0,6,11,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step202856 : Forces 13 101 12 [1,3,9,0,0,6,0,5,11,7,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e61a58841842082102),(833,p 0x4483986922106)] ?_
  decide +kernel

theorem step128355 : Forces 13 101 11 [1,3,9,0,0,6,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step202852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202853⟩, step202854⟩, True.intro⟩, step202855⟩, True.intro⟩, step202856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70627 : Forces 13 101 10 [1,3,9,0,0,6,0,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step128355
  decide +kernel

theorem step202857 : Forces 13 101 12 [1,3,0,9,0,6,0,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202858 : Forces 13 101 12 [1,3,11,9,0,6,0,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step202859 : Forces 13 101 12 [1,3,0,9,11,6,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step202860 : Forces 13 101 12 [1,3,0,9,0,6,11,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step202861 : Forces 13 101 12 [1,3,0,9,0,6,0,5,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128356 : Forces 13 101 11 [1,3,0,9,0,6,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step202857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202858⟩, True.intro⟩, step202859⟩, True.intro⟩, step202860⟩, True.intro⟩, step202861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70628 : Forces 13 101 10 [1,3,0,9,0,6,0,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step128356
  decide +kernel

theorem step70629 : Forces 13 101 10 [1,3,0,0,9,6,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step70630 : Forces 13 101 10 [1,3,0,0,0,6,9,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step70631 : Forces 13 101 10 [1,3,0,0,0,6,0,5,9,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step32929 : Forces 13 101 9 [1,3,0,0,0,6,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step70626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70627⟩, step70628⟩, step70629⟩, True.intro⟩, step70630⟩, True.intro⟩, step70631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14601 : Forces 13 101 8 [1,3,0,0,0,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step32923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32924⟩, step32925⟩, step32926⟩, True.intro⟩, step32927⟩, True.intro⟩, step32928⟩, True.intro⟩, step32929⟩, True.intro⟩
  decide +kernel

end Pure13L101
