import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6242 : Forces 15 137 11 [1,3,0,0,0,8,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6243 : Forces 15 137 11 [1,3,10,0,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step14502 : Forces 15 137 12 [1,3,0,10,0,8,0,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step14503 : Forces 15 137 12 [1,3,11,10,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step14504 : Forces 15 137 12 [1,3,0,10,11,8,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(308,p 0x74e5a8caea94730939441c834618830c2),(77,p 0x74e5a8caea92730839439c834618830c2),(461,p 0x74e5a8caea92730839439c834518828c2),(77,p 0x74e5a8baaa90730739439c834518828c2)] ?_
  decide +kernel

theorem step25776 : Forces 15 137 13 [1,3,0,10,0,8,11,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25777 : Forces 15 137 13 [1,3,12,10,0,8,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25778 : Forces 15 137 13 [1,3,0,10,12,8,11,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33427 : Forces 15 137 14 [1,3,0,10,0,8,11,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33428 : Forces 15 137 14 [1,3,13,10,0,8,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33429 : Forces 15 137 14 [1,3,0,10,13,8,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step33430 : Forces 15 137 14 [1,3,0,10,0,8,11,12,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33431 : Forces 15 137 14 [1,3,0,10,0,8,11,12,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step25779 : Forces 15 137 13 [1,3,0,10,0,8,11,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33428⟩, True.intro⟩, step33429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33430⟩, True.intro⟩, step33431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33432 : Forces 15 137 14 [1,3,0,10,0,8,11,0,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33433 : Forces 15 137 14 [1,3,13,10,0,8,11,0,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33434 : Forces 15 137 14 [1,3,0,10,13,8,11,0,12,6,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step39976 : Forces 15 137 16 [1,3,0,10,0,8,11,13,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39977 : Forces 15 137 16 [1,3,15,10,0,8,11,13,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39978 : Forces 15 137 16 [1,3,0,10,15,8,11,13,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step39979 : Forces 15 137 16 [1,3,0,10,0,8,11,13,12,6,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37634 : Forces 15 137 15 [1,3,0,10,0,8,11,13,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step39976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39977⟩, True.intro⟩, step39978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33435 : Forces 15 137 14 [1,3,0,10,0,8,11,13,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37634
  decide +kernel

theorem step33436 : Forces 15 137 14 [1,3,0,10,0,8,11,0,12,6,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step25780 : Forces 15 137 13 [1,3,0,10,0,8,11,0,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33433⟩, True.intro⟩, step33434⟩, True.intro⟩, True.intro⟩, step33435⟩, True.intro⟩, True.intro⟩, step33436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25781 : Forces 15 137 13 [1,3,0,10,0,8,11,0,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14505 : Forces 15 137 12 [1,3,0,10,0,8,11,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25777⟩, True.intro⟩, step25778⟩, True.intro⟩, True.intro⟩, step25779⟩, step25780⟩, True.intro⟩, step25781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25782 : Forces 15 137 13 [1,3,0,10,0,8,0,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25783 : Forces 15 137 13 [1,3,12,10,0,8,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25784 : Forces 15 137 13 [1,3,0,10,12,8,0,11,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33437 : Forces 15 137 14 [1,3,0,10,0,8,12,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33438 : Forces 15 137 14 [1,3,13,10,0,8,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33439 : Forces 15 137 14 [1,3,0,10,13,8,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39980 : Forces 15 137 16 [1,3,0,10,0,8,12,11,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39981 : Forces 15 137 16 [1,3,15,10,0,8,12,11,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39982 : Forces 15 137 16 [1,3,0,10,15,8,12,11,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39983 : Forces 15 137 16 [1,3,0,10,0,8,12,11,13,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step37635 : Forces 15 137 15 [1,3,0,10,0,8,12,11,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step39980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39981⟩, True.intro⟩, step39982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33440 : Forces 15 137 14 [1,3,0,10,0,8,12,11,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37635
  decide +kernel

theorem step33441 : Forces 15 137 14 [1,3,0,10,0,8,12,11,0,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25785 : Forces 15 137 13 [1,3,0,10,0,8,12,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33438⟩, True.intro⟩, step33439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33440⟩, True.intro⟩, step33441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33442 : Forces 15 137 14 [1,3,0,10,0,8,0,11,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33443 : Forces 15 137 14 [1,3,13,10,0,8,0,11,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33444 : Forces 15 137 14 [1,3,0,10,13,8,0,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39984 : Forces 15 137 16 [1,3,0,10,0,8,13,11,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39985 : Forces 15 137 16 [1,3,15,10,0,8,13,11,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39986 : Forces 15 137 16 [1,3,0,10,15,8,13,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39987 : Forces 15 137 16 [1,3,0,10,0,8,13,11,12,6,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37636 : Forces 15 137 15 [1,3,0,10,0,8,13,11,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step39984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39985⟩, True.intro⟩, step39986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33445 : Forces 15 137 14 [1,3,0,10,0,8,13,11,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37636
  decide +kernel

theorem step33446 : Forces 15 137 14 [1,3,0,10,0,8,0,11,12,6,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step25786 : Forces 15 137 13 [1,3,0,10,0,8,0,11,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33443⟩, True.intro⟩, step33444⟩, True.intro⟩, step33445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25787 : Forces 15 137 13 [1,3,0,10,0,8,0,11,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14506 : Forces 15 137 12 [1,3,0,10,0,8,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25783⟩, True.intro⟩, step25784⟩, True.intro⟩, step25785⟩, True.intro⟩, step25786⟩, True.intro⟩, step25787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25788 : Forces 15 137 13 [1,3,0,10,0,8,0,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step25789 : Forces 15 137 13 [1,3,12,10,0,8,0,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25790 : Forces 15 137 13 [1,3,0,10,12,8,0,0,11,6,0,9,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step33447 : Forces 15 137 14 [1,3,0,10,0,8,12,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33448 : Forces 15 137 14 [1,3,13,10,0,8,12,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33449 : Forces 15 137 14 [1,3,0,10,13,8,12,0,11,6,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step39988 : Forces 15 137 16 [1,3,0,10,0,8,12,13,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39989 : Forces 15 137 16 [1,3,15,10,0,8,12,13,11,6,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step39990 : Forces 15 137 16 [1,3,0,10,15,8,12,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step39991 : Forces 15 137 16 [1,3,0,10,0,8,12,13,11,6,15,9,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step37637 : Forces 15 137 15 [1,3,0,10,0,8,12,13,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step39988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39989⟩, True.intro⟩, step39990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33450 : Forces 15 137 14 [1,3,0,10,0,8,12,13,11,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37637
  decide +kernel

theorem step33451 : Forces 15 137 14 [1,3,0,10,0,8,12,0,11,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25791 : Forces 15 137 13 [1,3,0,10,0,8,12,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33448⟩, True.intro⟩, step33449⟩, True.intro⟩, True.intro⟩, step33450⟩, True.intro⟩, True.intro⟩, step33451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33452 : Forces 15 137 14 [1,3,0,10,0,8,0,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33453 : Forces 15 137 14 [1,3,13,10,0,8,0,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33454 : Forces 15 137 14 [1,3,0,10,13,8,0,12,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39992 : Forces 15 137 16 [1,3,0,10,0,8,13,12,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39993 : Forces 15 137 16 [1,3,15,10,0,8,13,12,11,6,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step39994 : Forces 15 137 16 [1,3,0,10,15,8,13,12,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39995 : Forces 15 137 16 [1,3,0,10,0,8,13,12,11,6,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37638 : Forces 15 137 15 [1,3,0,10,0,8,13,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step39992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39993⟩, True.intro⟩, step39994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33455 : Forces 15 137 14 [1,3,0,10,0,8,13,12,11,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37638
  decide +kernel

theorem step33456 : Forces 15 137 14 [1,3,0,10,0,8,0,12,11,6,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step25792 : Forces 15 137 13 [1,3,0,10,0,8,0,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33453⟩, True.intro⟩, step33454⟩, True.intro⟩, step33455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25793 : Forces 15 137 13 [1,3,0,10,0,8,0,0,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step14507 : Forces 15 137 12 [1,3,0,10,0,8,0,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25789⟩, True.intro⟩, step25790⟩, True.intro⟩, step25791⟩, step25792⟩, True.intro⟩, True.intro⟩, step25793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14508 : Forces 15 137 12 [1,3,0,10,0,8,0,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step6244 : Forces 15 137 11 [1,3,0,10,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14503⟩, True.intro⟩, step14504⟩, True.intro⟩, step14505⟩, step14506⟩, step14507⟩, True.intro⟩, step14508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14509 : Forces 15 137 12 [1,3,0,0,10,8,0,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step14510 : Forces 15 137 12 [1,3,11,0,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step14511 : Forces 15 137 12 [1,3,0,11,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(308,p 0x74e5a8caea94730939441c834618830c2),(77,p 0x74e5a8caea92730839439c834618830c2),(461,p 0x74e5a8caea92730839439c834518828c2),(77,p 0x74e5a8baaa90730739439c834518828c2)] ?_
  decide +kernel

theorem step25794 : Forces 15 137 13 [1,3,0,0,10,8,11,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step25795 : Forces 15 137 13 [1,3,12,0,10,8,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25796 : Forces 15 137 13 [1,3,0,12,10,8,11,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33457 : Forces 15 137 14 [1,3,0,0,10,8,11,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33458 : Forces 15 137 14 [1,3,13,0,10,8,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33459 : Forces 15 137 14 [1,3,0,13,10,8,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step33460 : Forces 15 137 14 [1,3,0,0,10,8,11,12,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33461 : Forces 15 137 14 [1,3,0,0,10,8,11,12,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step25797 : Forces 15 137 13 [1,3,0,0,10,8,11,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33458⟩, step33459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33460⟩, True.intro⟩, step33461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25798 : Forces 15 137 13 [1,3,0,0,10,8,11,0,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25799 : Forces 15 137 13 [1,3,0,0,10,8,11,0,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step14512 : Forces 15 137 12 [1,3,0,0,10,8,11,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25795⟩, step25796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25797⟩, step25798⟩, True.intro⟩, step25799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25800 : Forces 15 137 13 [1,3,0,0,10,8,0,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25801 : Forces 15 137 13 [1,3,12,0,10,8,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25802 : Forces 15 137 13 [1,3,0,12,10,8,0,11,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33462 : Forces 15 137 14 [1,3,0,0,10,8,12,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33463 : Forces 15 137 14 [1,3,13,0,10,8,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33464 : Forces 15 137 14 [1,3,0,13,10,8,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step33465 : Forces 15 137 14 [1,3,0,0,10,8,12,11,13,6,0,9,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step33466 : Forces 15 137 14 [1,3,0,0,10,8,12,11,0,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x325a50292712930f34518828c2),(2,p 0x17292812938d24418820c2),(2,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step25803 : Forces 15 137 13 [1,3,0,0,10,8,12,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33463⟩, step33464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33465⟩, True.intro⟩, step33466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25804 : Forces 15 137 13 [1,3,0,0,10,8,0,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25805 : Forces 15 137 13 [1,3,0,0,10,8,0,11,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step14513 : Forces 15 137 12 [1,3,0,0,10,8,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25801⟩, step25802⟩, True.intro⟩, True.intro⟩, step25803⟩, True.intro⟩, step25804⟩, True.intro⟩, step25805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14514 : Forces 15 137 12 [1,3,0,0,10,8,0,0,11,6,0,9,5,2] [] Required := by
  refine priced 5002 [(345,p 0x74e5a872d265528e612728f34618830c2),(172,p 0x2d6b2278e73091c318818c2),(345,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step14515 : Forces 15 137 12 [1,3,0,0,10,8,0,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e610728f34518828c2),(2,p 0x1755320e60e728d24418820c2),(2,p 0xaa688e73091c318818c2)] ?_
  decide +kernel

theorem step6245 : Forces 15 137 11 [1,3,0,0,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14510⟩, step14511⟩, True.intro⟩, True.intro⟩, step14512⟩, step14513⟩, step14514⟩, True.intro⟩, step14515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14516 : Forces 15 137 12 [1,3,0,0,0,8,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step14517 : Forces 15 137 12 [1,3,11,0,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step25806 : Forces 15 137 13 [1,3,0,11,0,8,10,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25807 : Forces 15 137 13 [1,3,12,11,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25808 : Forces 15 137 13 [1,3,0,11,12,8,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step33467 : Forces 15 137 14 [1,3,0,11,0,8,10,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33468 : Forces 15 137 14 [1,3,13,11,0,8,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33469 : Forces 15 137 14 [1,3,0,11,13,8,10,12,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step39996 : Forces 15 137 16 [1,3,0,11,0,8,10,12,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39997 : Forces 15 137 16 [1,3,15,11,0,8,10,12,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42387 : Forces 15 137 18 [1,3,0,11,15,8,10,12,13,6,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42388 : Forces 15 137 18 [1,3,17,11,15,8,10,12,13,6,0,9,5,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step42389 : Forces 15 137 18 [1,3,0,11,15,8,10,12,13,6,17,9,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step41631 : Forces 15 137 17 [1,3,0,11,15,8,10,12,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39998 : Forces 15 137 16 [1,3,0,11,15,8,10,12,13,6,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41631
  decide +kernel

theorem step39999 : Forces 15 137 16 [1,3,0,11,0,8,10,12,13,6,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37639 : Forces 15 137 15 [1,3,0,11,0,8,10,12,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step39996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39997⟩, True.intro⟩, step39998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33470 : Forces 15 137 14 [1,3,0,11,0,8,10,12,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37639
  decide +kernel

theorem step33471 : Forces 15 137 14 [1,3,0,11,0,8,10,12,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step25809 : Forces 15 137 13 [1,3,0,11,0,8,10,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33468⟩, True.intro⟩, step33469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33470⟩, True.intro⟩, step33471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25810 : Forces 15 137 13 [1,3,0,11,0,8,10,0,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25811 : Forces 15 137 13 [1,3,0,11,0,8,10,0,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step14518 : Forces 15 137 12 [1,3,0,11,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25807⟩, True.intro⟩, step25808⟩, True.intro⟩, True.intro⟩, step25809⟩, step25810⟩, True.intro⟩, step25811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25812 : Forces 15 137 13 [1,3,0,0,11,8,10,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step25813 : Forces 15 137 13 [1,3,12,0,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25814 : Forces 15 137 13 [1,3,0,12,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step33472 : Forces 15 137 14 [1,3,0,0,11,8,10,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33473 : Forces 15 137 14 [1,3,13,0,11,8,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33474 : Forces 15 137 14 [1,3,0,13,11,8,10,12,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33475 : Forces 15 137 14 [1,3,0,0,11,8,10,12,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33476 : Forces 15 137 14 [1,3,0,0,11,8,10,12,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step25815 : Forces 15 137 13 [1,3,0,0,11,8,10,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33473⟩, step33474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33475⟩, True.intro⟩, step33476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25816 : Forces 15 137 13 [1,3,0,0,11,8,10,0,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25817 : Forces 15 137 13 [1,3,0,0,11,8,10,0,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step14519 : Forces 15 137 12 [1,3,0,0,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25813⟩, step25814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25815⟩, step25816⟩, True.intro⟩, step25817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25818 : Forces 15 137 13 [1,3,0,0,0,8,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25819 : Forces 15 137 13 [1,3,12,0,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33477 : Forces 15 137 14 [1,3,0,12,0,8,10,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33478 : Forces 15 137 14 [1,3,13,12,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33479 : Forces 15 137 14 [1,3,0,12,13,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step40000 : Forces 15 137 16 [1,3,0,12,0,8,10,11,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40001 : Forces 15 137 16 [1,3,15,12,0,8,10,11,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42390 : Forces 15 137 18 [1,3,0,12,15,8,10,11,13,6,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42391 : Forces 15 137 18 [1,3,17,12,15,8,10,11,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step42392 : Forces 15 137 18 [1,3,0,12,15,8,10,11,13,6,17,9,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step41632 : Forces 15 137 17 [1,3,0,12,15,8,10,11,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40002 : Forces 15 137 16 [1,3,0,12,15,8,10,11,13,6,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41632
  decide +kernel

theorem step40003 : Forces 15 137 16 [1,3,0,12,0,8,10,11,13,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step37640 : Forces 15 137 15 [1,3,0,12,0,8,10,11,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40001⟩, True.intro⟩, step40002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33480 : Forces 15 137 14 [1,3,0,12,0,8,10,11,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37640
  decide +kernel

theorem step33481 : Forces 15 137 14 [1,3,0,12,0,8,10,11,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step25820 : Forces 15 137 13 [1,3,0,12,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33478⟩, True.intro⟩, step33479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33480⟩, True.intro⟩, step33481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33482 : Forces 15 137 14 [1,3,0,0,12,8,10,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33483 : Forces 15 137 14 [1,3,13,0,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33484 : Forces 15 137 14 [1,3,0,13,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33485 : Forces 15 137 14 [1,3,0,0,12,8,10,11,13,6,0,9,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step33486 : Forces 15 137 14 [1,3,0,0,12,8,10,11,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step25821 : Forces 15 137 13 [1,3,0,0,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33483⟩, step33484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33485⟩, True.intro⟩, step33486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25822 : Forces 15 137 13 [1,3,0,0,0,8,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25823 : Forces 15 137 13 [1,3,0,0,0,8,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step14520 : Forces 15 137 12 [1,3,0,0,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25819⟩, step25820⟩, step25821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25822⟩, True.intro⟩, step25823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25824 : Forces 15 137 13 [1,3,0,0,0,8,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step25825 : Forces 15 137 13 [1,3,12,0,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33487 : Forces 15 137 14 [1,3,0,12,0,8,10,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33488 : Forces 15 137 14 [1,3,13,12,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33489 : Forces 15 137 14 [1,3,0,12,13,8,10,0,11,6,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step40004 : Forces 15 137 16 [1,3,0,12,0,8,10,13,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40005 : Forces 15 137 16 [1,3,15,12,0,8,10,13,11,6,0,9,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step40006 : Forces 15 137 16 [1,3,0,12,15,8,10,13,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40007 : Forces 15 137 16 [1,3,0,12,0,8,10,13,11,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step37641 : Forces 15 137 15 [1,3,0,12,0,8,10,13,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40005⟩, True.intro⟩, step40006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33490 : Forces 15 137 14 [1,3,0,12,0,8,10,13,11,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37641
  decide +kernel

theorem step33491 : Forces 15 137 14 [1,3,0,12,0,8,10,0,11,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25826 : Forces 15 137 13 [1,3,0,12,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33488⟩, True.intro⟩, step33489⟩, True.intro⟩, True.intro⟩, step33490⟩, True.intro⟩, True.intro⟩, step33491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25827 : Forces 15 137 13 [1,3,0,0,12,8,10,0,11,6,0,9,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25828 : Forces 15 137 13 [1,3,0,0,0,8,10,12,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step25829 : Forces 15 137 13 [1,3,0,0,0,8,10,0,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step14521 : Forces 15 137 12 [1,3,0,0,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25825⟩, step25826⟩, step25827⟩, True.intro⟩, True.intro⟩, step25828⟩, True.intro⟩, True.intro⟩, step25829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14522 : Forces 15 137 12 [1,3,0,0,0,8,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step6246 : Forces 15 137 11 [1,3,0,0,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14517⟩, step14518⟩, step14519⟩, True.intro⟩, True.intro⟩, step14520⟩, step14521⟩, True.intro⟩, step14522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14523 : Forces 15 137 12 [1,3,0,0,0,8,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14524 : Forces 15 137 12 [1,3,11,0,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step25830 : Forces 15 137 13 [1,3,0,11,0,8,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25831 : Forces 15 137 13 [1,3,12,11,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25832 : Forces 15 137 13 [1,3,0,11,12,8,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step33492 : Forces 15 137 14 [1,3,0,11,0,8,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33493 : Forces 15 137 14 [1,3,13,11,0,8,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33494 : Forces 15 137 14 [1,3,0,11,13,8,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step40008 : Forces 15 137 16 [1,3,0,11,0,8,12,10,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40009 : Forces 15 137 16 [1,3,15,11,0,8,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step40010 : Forces 15 137 16 [1,3,0,11,15,8,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step40011 : Forces 15 137 16 [1,3,0,11,0,8,12,10,13,6,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37642 : Forces 15 137 15 [1,3,0,11,0,8,12,10,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40009⟩, True.intro⟩, step40010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33495 : Forces 15 137 14 [1,3,0,11,0,8,12,10,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37642
  decide +kernel

theorem step33496 : Forces 15 137 14 [1,3,0,11,0,8,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step25833 : Forces 15 137 13 [1,3,0,11,0,8,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33493⟩, True.intro⟩, step33494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33495⟩, True.intro⟩, step33496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33497 : Forces 15 137 14 [1,3,0,11,0,8,0,10,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33498 : Forces 15 137 14 [1,3,13,11,0,8,0,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33499 : Forces 15 137 14 [1,3,0,11,13,8,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40012 : Forces 15 137 16 [1,3,0,11,0,8,13,10,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40013 : Forces 15 137 16 [1,3,15,11,0,8,13,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step40014 : Forces 15 137 16 [1,3,0,11,15,8,13,10,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40015 : Forces 15 137 16 [1,3,0,11,0,8,13,10,12,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step37643 : Forces 15 137 15 [1,3,0,11,0,8,13,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40013⟩, True.intro⟩, step40014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33500 : Forces 15 137 14 [1,3,0,11,0,8,13,10,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37643
  decide +kernel

theorem step33501 : Forces 15 137 14 [1,3,0,11,0,8,0,10,12,6,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step25834 : Forces 15 137 13 [1,3,0,11,0,8,0,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33498⟩, True.intro⟩, step33499⟩, True.intro⟩, step33500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25835 : Forces 15 137 13 [1,3,0,11,0,8,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14525 : Forces 15 137 12 [1,3,0,11,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25831⟩, True.intro⟩, step25832⟩, True.intro⟩, step25833⟩, True.intro⟩, step25834⟩, True.intro⟩, step25835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25836 : Forces 15 137 13 [1,3,0,0,11,8,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25837 : Forces 15 137 13 [1,3,12,0,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25838 : Forces 15 137 13 [1,3,0,12,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step33502 : Forces 15 137 14 [1,3,0,0,11,8,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33503 : Forces 15 137 14 [1,3,13,0,11,8,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33504 : Forces 15 137 14 [1,3,0,13,11,8,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33505 : Forces 15 137 14 [1,3,0,0,11,8,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33506 : Forces 15 137 14 [1,3,0,0,11,8,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step25839 : Forces 15 137 13 [1,3,0,0,11,8,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33503⟩, step33504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33505⟩, True.intro⟩, step33506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25840 : Forces 15 137 13 [1,3,0,0,11,8,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e614729134618830c2),(666,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step25841 : Forces 15 137 13 [1,3,0,0,11,8,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14526 : Forces 15 137 12 [1,3,0,0,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25837⟩, step25838⟩, True.intro⟩, True.intro⟩, step25839⟩, True.intro⟩, step25840⟩, True.intro⟩, step25841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25842 : Forces 15 137 13 [1,3,0,0,0,8,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step25843 : Forces 15 137 13 [1,3,12,0,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33507 : Forces 15 137 14 [1,3,0,12,0,8,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33508 : Forces 15 137 14 [1,3,13,12,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33509 : Forces 15 137 14 [1,3,0,12,13,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step33510 : Forces 15 137 14 [1,3,0,12,0,8,11,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33511 : Forces 15 137 14 [1,3,0,12,0,8,11,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step25844 : Forces 15 137 13 [1,3,0,12,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33508⟩, True.intro⟩, step33509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33510⟩, True.intro⟩, step33511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33512 : Forces 15 137 14 [1,3,0,0,12,8,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33513 : Forces 15 137 14 [1,3,13,0,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33514 : Forces 15 137 14 [1,3,0,13,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33515 : Forces 15 137 14 [1,3,0,0,12,8,11,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33516 : Forces 15 137 14 [1,3,0,0,12,8,11,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step25845 : Forces 15 137 13 [1,3,0,0,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33513⟩, step33514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33515⟩, True.intro⟩, step33516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25846 : Forces 15 137 13 [1,3,0,0,0,8,11,10,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step25847 : Forces 15 137 13 [1,3,0,0,0,8,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step14527 : Forces 15 137 12 [1,3,0,0,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25843⟩, step25844⟩, step25845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25846⟩, True.intro⟩, step25847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25848 : Forces 15 137 13 [1,3,0,0,0,8,0,10,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step25849 : Forces 15 137 13 [1,3,12,0,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33517 : Forces 15 137 14 [1,3,0,12,0,8,0,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33518 : Forces 15 137 14 [1,3,13,12,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33519 : Forces 15 137 14 [1,3,0,12,13,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step33520 : Forces 15 137 14 [1,3,0,12,0,8,13,10,11,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33521 : Forces 15 137 14 [1,3,0,12,0,8,0,10,11,6,13,9,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step25850 : Forces 15 137 13 [1,3,0,12,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33518⟩, True.intro⟩, step33519⟩, True.intro⟩, step33520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25851 : Forces 15 137 13 [1,3,0,0,12,8,0,10,11,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e614729134618830c2),(666,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step25852 : Forces 15 137 13 [1,3,0,0,0,8,12,10,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step25853 : Forces 15 137 13 [1,3,0,0,0,8,0,10,11,6,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step14528 : Forces 15 137 12 [1,3,0,0,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25849⟩, step25850⟩, step25851⟩, True.intro⟩, step25852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14529 : Forces 15 137 12 [1,3,0,0,0,8,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step6247 : Forces 15 137 11 [1,3,0,0,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14524⟩, step14525⟩, step14526⟩, True.intro⟩, step14527⟩, True.intro⟩, step14528⟩, True.intro⟩, step14529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6248 : Forces 15 137 11 [1,3,0,0,0,8,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step6249 : Forces 15 137 11 [1,3,0,0,0,8,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 9 11 11 14 16 ?_
  decide +kernel

theorem step2597 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step6242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6243⟩, step6244⟩, step6245⟩, True.intro⟩, step6246⟩, step6247⟩, step6248⟩, True.intro⟩, step6249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2598 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32b94839344f34518828c2),(2,p 0x75d2d6a2ea9283913cd24418820c2),(2,p 0x1d2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
