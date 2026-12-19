import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14810 : Forces 15 137 12 [1,3,0,0,0,0,10,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d2814939344f34518828c2),(2,p 0xe96b51729281293913cd24418820c2),(2,p 0xb5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step14811 : Forces 15 137 12 [1,3,11,0,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step26280 : Forces 15 137 13 [1,3,0,11,0,0,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26281 : Forces 15 137 13 [1,3,12,11,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26282 : Forces 15 137 13 [1,3,0,11,12,0,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33799 : Forces 15 137 14 [1,3,0,11,0,12,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33800 : Forces 15 137 14 [1,3,13,11,0,12,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33801 : Forces 15 137 14 [1,3,0,11,13,12,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33802 : Forces 15 137 14 [1,3,0,11,0,12,10,8,13,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a862d22d682239482c518828c2),(834,p 0xb5ac294a1c318818c2),(833,p 0x294a)] ?_
  decide +kernel

theorem step33803 : Forces 15 137 14 [1,3,0,11,0,12,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step26283 : Forces 15 137 13 [1,3,0,11,0,12,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33800⟩, True.intro⟩, step33801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33802⟩, True.intro⟩, step33803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26284 : Forces 15 137 13 [1,3,0,11,0,0,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26285 : Forces 15 137 13 [1,3,0,11,0,0,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step14812 : Forces 15 137 12 [1,3,0,11,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26281⟩, True.intro⟩, step26282⟩, step26283⟩, True.intro⟩, True.intro⟩, step26284⟩, True.intro⟩, step26285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26286 : Forces 15 137 13 [1,3,0,0,11,0,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26287 : Forces 15 137 13 [1,3,12,0,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26288 : Forces 15 137 13 [1,3,0,12,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33804 : Forces 15 137 14 [1,3,0,0,11,12,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33805 : Forces 15 137 14 [1,3,13,0,11,12,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33806 : Forces 15 137 14 [1,3,0,13,11,12,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33807 : Forces 15 137 14 [1,3,0,0,11,12,10,8,13,6,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d2316816b39134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step33808 : Forces 15 137 14 [1,3,0,0,11,12,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step26289 : Forces 15 137 13 [1,3,0,0,11,12,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33805⟩, step33806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33807⟩, True.intro⟩, step33808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26290 : Forces 15 137 13 [1,3,0,0,11,0,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26291 : Forces 15 137 13 [1,3,0,0,11,0,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step14813 : Forces 15 137 12 [1,3,0,0,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26287⟩, step26288⟩, True.intro⟩, step26289⟩, True.intro⟩, True.intro⟩, step26290⟩, True.intro⟩, step26291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26292 : Forces 15 137 13 [1,3,0,0,0,11,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26293 : Forces 15 137 13 [1,3,12,0,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33809 : Forces 15 137 14 [1,3,0,12,0,11,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33810 : Forces 15 137 14 [1,3,13,12,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33811 : Forces 15 137 14 [1,3,0,12,13,11,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33812 : Forces 15 137 14 [1,3,0,12,0,11,10,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33813 : Forces 15 137 14 [1,3,0,12,0,11,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step26294 : Forces 15 137 13 [1,3,0,12,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33810⟩, True.intro⟩, step33811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33812⟩, True.intro⟩, step33813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33814 : Forces 15 137 14 [1,3,0,0,12,11,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33815 : Forces 15 137 14 [1,3,13,0,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33816 : Forces 15 137 14 [1,3,0,13,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33817 : Forces 15 137 14 [1,3,0,0,12,11,10,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33818 : Forces 15 137 14 [1,3,0,0,12,11,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step26295 : Forces 15 137 13 [1,3,0,0,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33815⟩, step33816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33817⟩, True.intro⟩, step33818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26296 : Forces 15 137 13 [1,3,0,0,0,11,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26297 : Forces 15 137 13 [1,3,0,0,0,11,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14814 : Forces 15 137 12 [1,3,0,0,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26293⟩, step26294⟩, step26295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26296⟩, True.intro⟩, step26297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14815 : Forces 15 137 12 [1,3,0,0,0,0,10,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a72d4316916b41544f2c518828c2),(834,p 0x16b58f2c91c318818c2)] ?_
  decide +kernel

theorem step14816 : Forces 15 137 12 [1,3,0,0,0,0,10,8,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d2814939344f34518828c2),(2,p 0x1729281293913cd24418820c2),(2,p 0xa92940f3491c318818c2)] ?_
  decide +kernel

theorem step6343 : Forces 15 137 11 [1,3,0,0,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14811⟩, step14812⟩, step14813⟩, step14814⟩, True.intro⟩, True.intro⟩, step14815⟩, True.intro⟩, step14816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6344 : Forces 15 137 11 [1,3,0,0,0,0,0,8,10,6,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step6345 : Forces 15 137 11 [1,3,0,0,0,0,0,8,0,6,10,9,5,2] [] Required := by
  refine collision 9 11 11 14 16 ?_
  decide +kernel

theorem step2616 : Forces 15 137 10 [1,3,0,0,0,0,0,0,8,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a18b49755344f34518828c2),(2,p 0x75d2d6a16b4954d13cd24418820c2),(2,p 0xe96b59344f3491c318818c2)] ?_
  decide +kernel

theorem step2617 : Forces 15 137 10 [1,3,9,0,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac89e6962108)] ?_
  decide +kernel

theorem step6346 : Forces 15 137 11 [1,3,0,9,0,0,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa9a2394834518828c2),(2,p 0x3ae96b50b5a4aa689e314824418820c2),(2,p 0x1d2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step6347 : Forces 15 137 11 [1,3,10,9,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step6348 : Forces 15 137 11 [1,3,0,9,10,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1d74e5a872d25d5549314398834618830c2),(85,p 0x1d74e5a862d25d54c831439882c518828c2),(342,p 0x1d74c5a85ad255544731431882c518828c2),(598,p 0x318c2239ce)] ?_
  decide +kernel

theorem step6349 : Forces 15 137 11 [1,3,0,9,0,10,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5a872d25d528e622394834618830c2),(256,p 0x1d74e5a862d25d528e62239482c518828c2),(257,p 0xeae5ad45511ce61a294824418820c2),(512,p 0x318c2239ce)] ?_
  decide +kernel

theorem step14817 : Forces 15 137 12 [1,3,0,9,0,0,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14818 : Forces 15 137 12 [1,3,11,9,0,0,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step14819 : Forces 15 137 12 [1,3,0,9,11,0,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d439692e520e549314398834618830c2),(326,p 0xeba72d431692e520e4c831439882c518828c2),(36,p 0xeba62d42d692a520e44731431882c518828c2),(254,p 0x3ab96b51525071e318a24418820c2)] ?_
  decide +kernel

theorem step26298 : Forces 15 137 13 [1,3,0,9,0,11,10,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26299 : Forces 15 137 13 [1,3,12,9,0,11,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step26300 : Forces 15 137 13 [1,3,0,9,12,11,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step26301 : Forces 15 137 13 [1,3,0,9,0,11,10,12,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step26302 : Forces 15 137 13 [1,3,0,9,0,11,10,0,8,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step33819 : Forces 15 137 14 [1,3,0,9,0,11,10,0,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33820 : Forces 15 137 14 [1,3,13,9,0,11,10,0,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33821 : Forces 15 137 14 [1,3,0,9,13,11,10,0,8,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33822 : Forces 15 137 14 [1,3,0,9,0,11,10,13,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33823 : Forces 15 137 14 [1,3,0,9,0,11,10,0,8,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step26303 : Forces 15 137 13 [1,3,0,9,0,11,10,0,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33820⟩, True.intro⟩, step33821⟩, True.intro⟩, True.intro⟩, step33822⟩, True.intro⟩, True.intro⟩, step33823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14820 : Forces 15 137 12 [1,3,0,9,0,11,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26299⟩, True.intro⟩, step26300⟩, True.intro⟩, True.intro⟩, step26301⟩, True.intro⟩, True.intro⟩, step26302⟩, step26303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14821 : Forces 15 137 12 [1,3,0,9,0,0,10,11,8,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0x75d396a18b48b5a0aa239482c518828c2),(2,p 0x3ae9ab50b5a4aa239482c518828c2),(3,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step14822 : Forces 15 137 12 [1,3,0,9,0,0,10,0,8,6,11,0,5,2] [] Required := by
  refine priced 10000 [(182,p 0xe9cc58e628731264b41cba2394834618830c2),(182,p 0xe9cc58e62873125cb41caa2394834518828c2),(363,p 0xe9cc58e62863125ca41c9a2394834518828c2),(182,p 0xe9cc58e62863125ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step26304 : Forces 15 137 13 [1,3,0,9,0,0,10,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26305 : Forces 15 137 13 [1,3,12,9,0,0,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33824 : Forces 15 137 14 [1,3,0,9,12,0,10,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33825 : Forces 15 137 14 [1,3,13,9,12,0,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33826 : Forces 15 137 14 [1,3,0,9,12,13,10,0,8,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33827 : Forces 15 137 14 [1,3,0,9,12,0,10,13,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step33828 : Forces 15 137 14 [1,3,0,9,12,0,10,0,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step26306 : Forces 15 137 13 [1,3,0,9,12,0,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33825⟩, True.intro⟩, True.intro⟩, step33826⟩, True.intro⟩, step33827⟩, True.intro⟩, True.intro⟩, step33828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33829 : Forces 15 137 14 [1,3,0,9,0,12,10,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33830 : Forces 15 137 14 [1,3,13,9,0,12,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33831 : Forces 15 137 14 [1,3,0,9,13,12,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step40088 : Forces 15 137 16 [1,3,0,9,0,12,10,13,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40089 : Forces 15 137 16 [1,3,15,9,0,12,10,13,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 14 18 ?_
  decide +kernel

theorem step40090 : Forces 15 137 16 [1,3,0,9,15,12,10,13,8,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step40091 : Forces 15 137 16 [1,3,0,9,0,12,10,13,8,6,15,11,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step37705 : Forces 15 137 15 [1,3,0,9,0,12,10,13,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step40088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40089⟩, True.intro⟩, step40090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33832 : Forces 15 137 14 [1,3,0,9,0,12,10,13,8,6,0,11,5,2] [] Required := by
  refine advance 8 10 ?_ step37705
  decide +kernel

theorem step33833 : Forces 15 137 14 [1,3,0,9,0,12,10,0,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26307 : Forces 15 137 13 [1,3,0,9,0,12,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33830⟩, True.intro⟩, step33831⟩, True.intro⟩, True.intro⟩, step33832⟩, True.intro⟩, True.intro⟩, step33833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26308 : Forces 15 137 13 [1,3,0,9,0,0,10,12,8,6,0,11,5,2] [] Required := by
  refine priced 10000 [(571,p 0x1d396a18b48b5a0aa2394834518828c2),(286,p 0x1d396a18b48b5a0aa239482c518828c2),(286,p 0x5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step26309 : Forces 15 137 13 [1,3,0,9,0,0,10,0,8,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14823 : Forces 15 137 12 [1,3,0,9,0,0,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26305⟩, True.intro⟩, step26306⟩, step26307⟩, True.intro⟩, step26308⟩, True.intro⟩, True.intro⟩, step26309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6350 : Forces 15 137 11 [1,3,0,9,0,0,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14818⟩, True.intro⟩, step14819⟩, step14820⟩, True.intro⟩, step14821⟩, True.intro⟩, True.intro⟩, step14822⟩, step14823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6351 : Forces 15 137 11 [1,3,0,9,0,0,0,10,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(286,p 0x1d74e5a872d231682eaa6414834618830c2),(47,p 0x1d74e5a872d231682aaa2394834618830c2),(381,p 0x1d74e5a862d22d682aaa239482c518828c2),(429,p 0x7572d6a2279a294824418820c2)] ?_
  decide +kernel

theorem step6352 : Forces 15 137 11 [1,3,0,9,0,0,0,0,8,6,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1d398b1cc50e624baea9e394834618830c2)] ?_
  decide +kernel

theorem step6353 : Forces 15 137 11 [1,3,0,9,0,0,0,0,8,6,0,10,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cb50e5a4baaaa2394834618830c2),(476,p 0xe9cb50e5a4baaaa2394834518828c2),(238,p 0x64b5a8aa679a294824418820c2),(953,p 0x44f34529418c6)] ?_
  decide +kernel

theorem step2618 : Forces 15 137 10 [1,3,0,9,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6347⟩, True.intro⟩, step6348⟩, step6349⟩, step6350⟩, step6351⟩, True.intro⟩, True.intro⟩, step6352⟩, step6353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6354 : Forces 15 137 11 [1,3,0,0,9,0,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa990628f34518828c2),(2,p 0x3ae96b50b5a4aa688e628d24418820c2),(2,p 0x74b5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step6355 : Forces 15 137 11 [1,3,10,0,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step6356 : Forces 15 137 11 [1,3,0,10,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1d74e5a872d25d5549314398834618830c2),(85,p 0x1d74e5a862d25d54c831439882c518828c2),(342,p 0x1d74c5a85ad255544731431882c518828c2),(598,p 0x318c2239ce)] ?_
  decide +kernel

theorem step6357 : Forces 15 137 11 [1,3,0,0,9,10,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step14824 : Forces 15 137 12 [1,3,0,0,9,0,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14825 : Forces 15 137 12 [1,3,11,0,9,0,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step14826 : Forces 15 137 12 [1,3,0,11,9,0,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0xeba72d439692e520e549314398834618830c2),(85,p 0xeba72d431692e520e4c831439882c518828c2),(342,p 0xeba62d42d692a520e44731431882c518828c2),(598,p 0xc6304210)] ?_
  decide +kernel

theorem step14827 : Forces 15 137 12 [1,3,0,0,9,11,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14828 : Forces 15 137 12 [1,3,0,0,9,0,10,11,8,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0a90628f2c518828c2),(1,p 0x1d5cb5a878c628b24318818c2)] ?_
  decide +kernel

theorem step14829 : Forces 15 137 12 [1,3,0,0,9,0,10,0,8,6,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step26310 : Forces 15 137 13 [1,3,0,0,9,0,10,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step26311 : Forces 15 137 13 [1,3,12,0,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33834 : Forces 15 137 14 [1,3,0,12,9,0,10,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33835 : Forces 15 137 14 [1,3,13,12,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33836 : Forces 15 137 14 [1,3,0,12,9,13,10,0,8,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33837 : Forces 15 137 14 [1,3,0,12,9,0,10,13,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step33838 : Forces 15 137 14 [1,3,0,12,9,0,10,0,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step26312 : Forces 15 137 13 [1,3,0,12,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33835⟩, True.intro⟩, True.intro⟩, step33836⟩, True.intro⟩, step33837⟩, True.intro⟩, True.intro⟩, step33838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26313 : Forces 15 137 13 [1,3,0,0,9,12,10,0,8,6,0,11,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step26314 : Forces 15 137 13 [1,3,0,0,9,0,10,12,8,6,0,11,5,2] [] Required := by
  refine priced 10002 [(185,p 0x3a72d4396918b40b59ca94629134618830c2),(556,p 0x1d396a18b48b5a0990628f2c518828c2),(185,p 0x5cb5a878c628b1c318818c2),(741,p 0xb5ac68c628b1c318818c2)] ?_
  decide +kernel

theorem step26315 : Forces 15 137 13 [1,3,0,0,9,0,10,0,8,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14830 : Forces 15 137 12 [1,3,0,0,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26311⟩, step26312⟩, True.intro⟩, step26313⟩, True.intro⟩, step26314⟩, True.intro⟩, True.intro⟩, step26315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6358 : Forces 15 137 11 [1,3,0,0,9,0,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14825⟩, step14826⟩, True.intro⟩, step14827⟩, True.intro⟩, step14828⟩, True.intro⟩, True.intro⟩, step14829⟩, step14830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6359 : Forces 15 137 11 [1,3,0,0,9,0,0,10,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x1d74e5a872d231682ea94629134618830c2),(445,p 0x1d74e5a862d22d682a990628f34518828c2),(222,p 0x7572d6a2278c628b24318818c2),(667,p 0x7572d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6360 : Forces 15 137 11 [1,3,0,0,9,0,0,0,8,6,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step6361 : Forces 15 137 11 [1,3,0,0,9,0,0,0,8,6,0,10,5,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a4baaa90628f34518828c2),(385,p 0x2278c63091c318818c2),(1154,p 0x44f18c61218c6)] ?_
  decide +kernel

theorem step2619 : Forces 15 137 10 [1,3,0,0,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6355⟩, step6356⟩, True.intro⟩, step6357⟩, step6358⟩, step6359⟩, True.intro⟩, True.intro⟩, step6360⟩, step6361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6362 : Forces 15 137 11 [1,3,0,0,0,9,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa49cc44f34518828c2),(2,p 0x3ae96b50b5a4aa641cc3cd24418820c2),(2,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6363 : Forces 15 137 11 [1,3,10,0,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step14831 : Forces 15 137 12 [1,3,0,10,0,9,0,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step14832 : Forces 15 137 12 [1,3,11,10,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step14833 : Forces 15 137 12 [1,3,0,10,11,9,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xeba72d439692ea94730a39441c834618830c2),(1,p 0xeba72d431692ea92730839439c834618830c2),(1,p 0xeba72d431692aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step26316 : Forces 15 137 13 [1,3,0,10,0,9,11,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26317 : Forces 15 137 13 [1,3,12,10,0,9,11,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step26318 : Forces 15 137 13 [1,3,0,10,12,9,11,0,8,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step26319 : Forces 15 137 13 [1,3,0,10,0,9,11,12,8,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26320 : Forces 15 137 13 [1,3,0,10,0,9,11,0,8,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step33839 : Forces 15 137 14 [1,3,0,10,0,9,11,0,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33840 : Forces 15 137 14 [1,3,13,10,0,9,11,0,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33841 : Forces 15 137 14 [1,3,0,10,13,9,11,0,8,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step40092 : Forces 15 137 16 [1,3,0,10,0,9,11,13,8,6,0,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40093 : Forces 15 137 16 [1,3,15,10,0,9,11,13,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 14 19 ?_
  decide +kernel

theorem step40094 : Forces 15 137 16 [1,3,0,10,15,9,11,13,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step40095 : Forces 15 137 16 [1,3,0,10,0,9,11,13,8,6,15,12,5,2] [] Required := by
  refine collision 6 9 10 13 32 ?_
  decide +kernel

theorem step37706 : Forces 15 137 15 [1,3,0,10,0,9,11,13,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step40092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40093⟩, True.intro⟩, step40094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33842 : Forces 15 137 14 [1,3,0,10,0,9,11,13,8,6,0,12,5,2] [] Required := by
  refine advance 8 10 ?_ step37706
  decide +kernel

theorem step33843 : Forces 15 137 14 [1,3,0,10,0,9,11,0,8,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step26321 : Forces 15 137 13 [1,3,0,10,0,9,11,0,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33840⟩, True.intro⟩, step33841⟩, True.intro⟩, True.intro⟩, step33842⟩, True.intro⟩, True.intro⟩, step33843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14834 : Forces 15 137 12 [1,3,0,10,0,9,11,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26317⟩, True.intro⟩, step26318⟩, True.intro⟩, True.intro⟩, step26319⟩, True.intro⟩, True.intro⟩, step26320⟩, step26321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14835 : Forces 15 137 12 [1,3,0,10,0,9,0,11,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(286,p 0xeba72d4396918b41728e626414834618830c2),(47,p 0xeba72d4396918b41528e622394834618830c2),(381,p 0xeba72d4316916b41528e62239482c518828c2),(429,p 0x3ab96b5111ce61a294824418820c2)] ?_
  decide +kernel

theorem step14836 : Forces 15 137 12 [1,3,0,10,0,9,0,0,8,6,11,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e62873125d524e622394834518828c2),(577,p 0xe9cc58e62863125d524e622394834518828c2),(193,p 0xe9cc58e62863125d524e61e31482c518828c2)] ?_
  decide +kernel

theorem step14837 : Forces 15 137 12 [1,3,0,10,0,9,0,0,8,6,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e622394834618830c2),(370,p 0x16b5933c7398294a1c318818c2),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step6364 : Forces 15 137 11 [1,3,0,10,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14832⟩, True.intro⟩, step14833⟩, True.intro⟩, step14834⟩, step14835⟩, True.intro⟩, True.intro⟩, step14836⟩, step14837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6365 : Forces 15 137 11 [1,3,0,0,10,9,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step14838 : Forces 15 137 12 [1,3,0,0,0,9,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step14839 : Forces 15 137 12 [1,3,11,0,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26322 : Forces 15 137 13 [1,3,0,11,0,9,10,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26323 : Forces 15 137 13 [1,3,12,11,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step26324 : Forces 15 137 13 [1,3,0,11,12,9,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step26325 : Forces 15 137 13 [1,3,0,11,0,9,10,12,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step26326 : Forces 15 137 13 [1,3,0,11,0,9,10,0,8,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step26327 : Forces 15 137 13 [1,3,0,11,0,9,10,0,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14840 : Forces 15 137 12 [1,3,0,11,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26323⟩, True.intro⟩, step26324⟩, True.intro⟩, True.intro⟩, step26325⟩, True.intro⟩, True.intro⟩, step26326⟩, step26327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14841 : Forces 15 137 12 [1,3,0,0,11,9,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14842 : Forces 15 137 12 [1,3,0,0,0,9,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step14843 : Forces 15 137 12 [1,3,0,0,0,9,10,0,8,6,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step14844 : Forces 15 137 12 [1,3,0,0,0,9,10,0,8,6,0,11,5,2] [] Required := by
  refine priced 10004 [(541,p 0x74e5a872d25ca41c520c4cf34618830c2),(180,p 0x74e5a872d25ca41c520c44f2c518828c2),(270,p 0x2d6b26420e2c91c318818c2),(360,p 0xb5ac4a102c91c318818c2)] ?_
  decide +kernel

theorem step6366 : Forces 15 137 11 [1,3,0,0,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14839⟩, step14840⟩, step14841⟩, True.intro⟩, True.intro⟩, step14842⟩, True.intro⟩, True.intro⟩, step14843⟩, step14844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6367 : Forces 15 137 11 [1,3,0,0,0,9,0,10,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x1d74e5a872d235682e51cc4d134618830c2),(181,p 0x1d74e5a872d231682a51cc4cf34618830c2),(364,p 0x7592d6a2641cc34b24418820c2),(182,p 0x7572d6a2239cc34b24318818c2),(182,p 0x74b5ac41ce3491c318818c2)] ?_
  decide +kernel

theorem step6368 : Forces 15 137 11 [1,3,0,0,0,9,0,0,8,6,10,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x1d398b1cc50e624cae59cc44f34618830c2),(3,p 0x1d398b1cc50c624baa49cc44f34518828c2),(1,p 0x74c62c89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step6369 : Forces 15 137 11 [1,3,0,0,0,9,0,0,8,6,0,10,5,2] [] Required := by
  refine priced 10003 [(370,p 0xe9cb50e5a4baa51cc44f34618830c2),(371,p 0xe9cb50e5a4baa51cc44f2c518828c2),(370,p 0xb5ac99e39cc2c91c318818c2),(1111,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step2620 : Forces 15 137 10 [1,3,0,0,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6363⟩, step6364⟩, step6365⟩, True.intro⟩, step6366⟩, step6367⟩, True.intro⟩, True.intro⟩, step6368⟩, step6369⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
