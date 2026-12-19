import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4842 : Forces 15 137 11 [1,3,0,0,6,0,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa990628f34518828c2),(2,p 0x1d2d6a2eaa688e628d24418820c2),(2,p 0x2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step4843 : Forces 15 137 11 [1,3,10,0,6,0,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step4844 : Forces 15 137 11 [1,3,0,10,6,0,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cb5195d54c8314398834518828c2),(257,p 0xe98b51555344731439882c518828c2),(512,p 0x2689e318c)] ?_
  decide +kernel

theorem step10778 : Forces 15 137 12 [1,3,0,0,6,10,0,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step10779 : Forces 15 137 12 [1,3,11,0,6,10,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10780 : Forces 15 137 12 [1,3,0,11,6,10,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8caea92730839439c834518828c2),(434,p 0x2d6b2a9a239cc1c318818c2)] ?_
  decide +kernel

theorem step10781 : Forces 15 137 12 [1,3,0,0,6,10,11,0,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(233,p 0x74e5a8eae520e290612829134618830c2),(232,p 0x74e5a8caa520e250610828f34518828c2),(233,p 0x74e5a8baa520e250610828f2c518828c2),(814,p 0x192d6a2a990838b1c318818c2),(116,p 0x2d6b2a990838b1c318818c2)] ?_
  decide +kernel

theorem step20272 : Forces 15 137 13 [1,3,0,0,6,10,0,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20273 : Forces 15 137 13 [1,3,12,0,6,10,0,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20274 : Forces 15 137 13 [1,3,0,12,6,10,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20275 : Forces 15 137 13 [1,3,0,0,6,10,12,11,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x3a72d474b4a0524e292612929134618830c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(715,p 0x64b5a8a92940b1c318818c2),(238,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step20276 : Forces 15 137 13 [1,3,0,0,6,10,0,11,12,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20277 : Forces 15 137 13 [1,3,0,0,6,10,0,11,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10782 : Forces 15 137 12 [1,3,0,0,6,10,0,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20273⟩, step20274⟩, True.intro⟩, True.intro⟩, step20275⟩, True.intro⟩, step20276⟩, True.intro⟩, step20277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10783 : Forces 15 137 12 [1,3,0,0,6,10,0,0,11,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step10784 : Forces 15 137 12 [1,3,0,0,6,10,0,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e610728f34518828c2),(2,p 0x1755320e60e728d24418820c2),(2,p 0xaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4845 : Forces 15 137 11 [1,3,0,0,6,10,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step10778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10779⟩, step10780⟩, True.intro⟩, True.intro⟩, step10781⟩, step10782⟩, step10783⟩, True.intro⟩, step10784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4846 : Forces 15 137 11 [1,3,0,0,6,0,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb51954a41c990628f2c518828c2),(417,p 0xc96b5154c841c78c628b1c318818c2),(417,p 0x16b5954c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10785 : Forces 15 137 12 [1,3,0,0,6,0,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10786 : Forces 15 137 12 [1,3,11,0,6,0,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10787 : Forces 15 137 12 [1,3,0,11,6,0,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c9694154c8314398834518828c2),(1,p 0x74e5a8b9494154c8314398834518828c2)] ?_
  decide +kernel

theorem step20278 : Forces 15 137 13 [1,3,0,0,6,11,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20279 : Forces 15 137 13 [1,3,12,0,6,11,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20280 : Forces 15 137 13 [1,3,0,12,6,11,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step36077 : Forces 15 137 15 [1,3,0,0,6,11,12,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36078 : Forces 15 137 15 [1,3,14,0,6,11,12,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step36079 : Forces 15 137 15 [1,3,0,14,6,11,12,10,0,9,0,8,5,2] [] Required := by
  refine priced 99 [(2,p 0xe9cb51d312814938a4984a4a34618830c2),(1,p 0xe9cb5192d2814938a4984a4a34618830c2),(6,p 0x74e5a8b96940a49c4a4c34518828c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step36080 : Forces 15 137 15 [1,3,0,0,6,11,12,10,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step36081 : Forces 15 137 15 [1,3,0,0,6,11,12,10,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step30239 : Forces 15 137 14 [1,3,0,0,6,11,12,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36078⟩, step36079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36080⟩, True.intro⟩, step36081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20281 : Forces 15 137 13 [1,3,0,0,6,11,12,10,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step30239
  decide +kernel

theorem step20282 : Forces 15 137 13 [1,3,0,0,6,11,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20283 : Forces 15 137 13 [1,3,0,0,6,11,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10788 : Forces 15 137 12 [1,3,0,0,6,11,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20279⟩, step20280⟩, True.intro⟩, True.intro⟩, step20281⟩, True.intro⟩, step20282⟩, True.intro⟩, step20283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20284 : Forces 15 137 13 [1,3,0,0,6,0,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20285 : Forces 15 137 13 [1,3,12,0,6,0,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20286 : Forces 15 137 13 [1,3,0,12,6,0,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step36082 : Forces 15 137 15 [1,3,0,0,6,12,11,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36083 : Forces 15 137 15 [1,3,14,0,6,12,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step36084 : Forces 15 137 15 [1,3,0,14,6,12,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step36085 : Forces 15 137 15 [1,3,0,0,6,12,11,10,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step36086 : Forces 15 137 15 [1,3,0,0,6,12,11,10,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step30240 : Forces 15 137 14 [1,3,0,0,6,12,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36083⟩, step36084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36085⟩, True.intro⟩, step36086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20287 : Forces 15 137 13 [1,3,0,0,6,12,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step30240
  decide +kernel

theorem step20288 : Forces 15 137 13 [1,3,0,0,6,0,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20289 : Forces 15 137 13 [1,3,0,0,6,0,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step10789 : Forces 15 137 12 [1,3,0,0,6,0,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20285⟩, step20286⟩, True.intro⟩, step20287⟩, True.intro⟩, True.intro⟩, step20288⟩, True.intro⟩, step20289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20290 : Forces 15 137 13 [1,3,0,0,6,0,0,10,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a990628f34518828c2),(2,p 0x3a5ad42d692688e628d24418820c2),(2,p 0x2d6b2278c62891c318818c2)] ?_
  decide +kernel

theorem step20291 : Forces 15 137 13 [1,3,12,0,6,0,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20292 : Forces 15 137 13 [1,3,0,12,6,0,0,10,11,9,0,8,5,2] [] Required := by
  refine priced 10002 [(127,p 0x3a72d4396918b415549314418834618830c2),(506,p 0x3a72d4316916b4154c8314398834518828c2),(253,p 0x1d396a16b4954c831439882c518828c2),(380,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step20293 : Forces 15 137 13 [1,3,0,0,6,12,0,10,11,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20294 : Forces 15 137 13 [1,3,0,0,6,0,12,10,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20295 : Forces 15 137 13 [1,3,0,0,6,0,0,10,11,9,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step10790 : Forces 15 137 12 [1,3,0,0,6,0,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20291⟩, step20292⟩, True.intro⟩, step20293⟩, step20294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10791 : Forces 15 137 12 [1,3,0,0,6,0,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4847 : Forces 15 137 11 [1,3,0,0,6,0,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step10785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10786⟩, step10787⟩, True.intro⟩, step10788⟩, step10789⟩, True.intro⟩, step10790⟩, True.intro⟩, step10791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10792 : Forces 15 137 12 [1,3,0,0,6,0,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa990628f34518828c2),(2,p 0xe96b50b5a4aa688e628d24418820c2),(2,p 0xb5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step10793 : Forces 15 137 12 [1,3,11,0,6,0,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10794 : Forces 15 137 12 [1,3,0,11,6,0,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 10001 [(141,p 0x74e5a872d25d5549314418834618830c2),(704,p 0x74e5a862d25d54c8314398834518828c2),(423,p 0x2d6b2679a318a1c318818c2)] ?_
  decide +kernel

theorem step10795 : Forces 15 137 12 [1,3,0,0,6,11,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step20296 : Forces 15 137 13 [1,3,0,0,6,0,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20297 : Forces 15 137 13 [1,3,12,0,6,0,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20298 : Forces 15 137 13 [1,3,0,12,6,0,11,0,10,9,0,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step20299 : Forces 15 137 13 [1,3,0,0,6,12,11,0,10,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step20300 : Forces 15 137 13 [1,3,0,0,6,0,11,12,10,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20301 : Forces 15 137 13 [1,3,0,0,6,0,11,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10796 : Forces 15 137 12 [1,3,0,0,6,0,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20297⟩, step20298⟩, True.intro⟩, step20299⟩, True.intro⟩, step20300⟩, True.intro⟩, True.intro⟩, step20301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10797 : Forces 15 137 12 [1,3,0,0,6,0,0,11,10,9,0,8,5,2] [] Required := by
  refine priced 10000 [(141,p 0x74e5a872d239682ea94629134618830c2),(141,p 0x74e5a872d231682aa92629134618830c2),(47,p 0x74e5a86ad22d682a990628f2c518828c2),(328,p 0x74e5a862d22d682a990628f2c518828c2),(47,p 0x74e5a862d22d682a990628d2c518828c2),(939,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10798 : Forces 15 137 12 [1,3,0,0,6,0,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step4848 : Forces 15 137 11 [1,3,0,0,6,0,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step10792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10793⟩, step10794⟩, True.intro⟩, step10795⟩, step10796⟩, step10797⟩, True.intro⟩, True.intro⟩, step10798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4849 : Forces 15 137 11 [1,3,0,0,6,0,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa990628f34518828c2),(2,p 0x2eaa688e628d24418820c2),(2,p 0x2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2299 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step4842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4843⟩, step4844⟩, True.intro⟩, step4845⟩, step4846⟩, step4847⟩, step4848⟩, True.intro⟩, step4849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2300 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 10002 [(6,p 0xebacaa992628f3c618830c2),(16,p 0xebabaa992628f3c618830c2),(6,p 0xebabaa992628f34618830c2),(747,p 0xeb2baa990628f34518828c2),(16,p 0xeb2aaa990628f34518828c2),(7,p 0xeb2aa6990628f34518828c2),(164,p 0xaaa9a678e628b1c318818c2),(88,p 0xaaa9a278e628b1c318818c2),(234,p 0xaaa9a268c628b1c318818c2),(87,p 0xaa69a268c628b1c318818c2),(31,p 0x2a9a279a318a1c318818c2),(102,p 0x55344f34631418c6),(30,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step1469 : Forces 15 137 9 [1,3,0,0,0,6,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0xebaeb2baa49cc44f34518828c2),(2,p 0xebabaeaa641cc3cd24418820c2),(2,p 0xeaeaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1470 : Forces 15 137 9 [1,3,8,0,0,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195d54d11ce7162108)] ?_
  decide +kernel

theorem step2301 : Forces 15 137 10 [1,3,0,8,0,6,0,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595d524e622394834518828c2),(2,p 0x75d5d755320e61e314824418820c2),(2,p 0x1d5d5553447398314a1c318818c2)] ?_
  decide +kernel

theorem step2302 : Forces 15 137 10 [1,3,9,8,0,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(48,p 0x3aebaeb2b9473131ca40e51862883142),(248,p 0x3aebaeaeb9473131ca40e51862883142),(49,p 0x3aebaeaea94731118a40c51862883142),(169,p 0x3aebabae992731118a40c51862883142),(103,p 0xebacaeaa649cc3c62903146),(30,p 0xebacaeaa641cc3c62903146),(103,p 0xebacaeaa641cc3c62902946),(30,p 0x1d657555448398314a),(521,p 0x1d657553448398314a),(30,p 0x1d5d75533c7398314a),(115,p 0x1d5d54d33c7398314a)] ?_
  decide +kernel

theorem step2303 : Forces 15 137 10 [1,3,0,8,9,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(189,p 0x3aebacaea92730939441c83c618830c2),(566,p 0x3aebacaea92730839439c834518828c2),(188,p 0x3aebabaaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step4850 : Forces 15 137 11 [1,3,0,8,0,6,9,0,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e250622394834518828c2),(2,p 0x3aeaebaa4a0e21061e314824418820c2),(2,p 0x7575554c841c314a1c318818c2)] ?_
  decide +kernel

theorem step4851 : Forces 15 137 11 [1,3,10,8,0,6,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x1d5d755321071a2948)] ?_
  decide +kernel

theorem step4852 : Forces 15 137 11 [1,3,0,8,10,6,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0xebaebab9483894184a0a34618830c2),(454,p 0xebaeb2b9483894184a0a34518828c2),(182,p 0xebaeb2a948389418420a2c518828c2),(182,p 0xebacaea928388418420a2c518828c2),(182,p 0x3acaeaa6420e1c318818c2),(182,p 0x3abaaaa6420e1c318818c2)] ?_
  decide +kernel

theorem step4853 : Forces 15 137 11 [1,3,0,8,0,6,9,10,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step10799 : Forces 15 137 12 [1,3,0,8,0,6,9,0,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10800 : Forces 15 137 12 [1,3,11,8,0,6,9,0,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10801 : Forces 15 137 12 [1,3,0,8,11,6,9,0,10,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xebae9ca49729071483094144a083c718838c2),(1,p 0x75d74c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step10802 : Forces 15 137 12 [1,3,0,8,0,6,9,11,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step20302 : Forces 15 137 13 [1,3,0,8,0,6,9,0,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20303 : Forces 15 137 13 [1,3,12,8,0,6,9,0,10,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step20304 : Forces 15 137 13 [1,3,0,8,12,6,9,0,10,11,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a18b497290714830941442083c718838c2),(615,p 0x3ae9cb50c5a4b948389418420a34518828c2),(154,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step20305 : Forces 15 137 13 [1,3,0,8,0,6,9,12,10,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20306 : Forces 15 137 13 [1,3,0,8,0,6,9,0,10,11,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30241 : Forces 15 137 14 [1,3,0,8,0,6,9,0,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30242 : Forces 15 137 14 [1,3,13,8,0,6,9,0,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30243 : Forces 15 137 14 [1,3,0,8,13,6,9,0,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30244 : Forces 15 137 14 [1,3,0,8,0,6,9,13,10,11,0,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a5ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step30245 : Forces 15 137 14 [1,3,0,8,0,6,9,0,10,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20307 : Forces 15 137 13 [1,3,0,8,0,6,9,0,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step30241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30242⟩, True.intro⟩, step30243⟩, True.intro⟩, True.intro⟩, step30244⟩, True.intro⟩, True.intro⟩, step30245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10803 : Forces 15 137 12 [1,3,0,8,0,6,9,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20303⟩, True.intro⟩, step20304⟩, True.intro⟩, True.intro⟩, step20305⟩, True.intro⟩, True.intro⟩, step20306⟩, step20307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10804 : Forces 15 137 12 [1,3,0,8,0,6,9,0,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10805 : Forces 15 137 12 [1,3,0,8,0,6,9,0,10,0,0,11,5,2] [] Required := by
  refine priced 10002 [(204,p 0x75d39492e520e29062641483c618830c2),(612,p 0x7592d492a4a0e25061e394824418820c2),(613,p 0x7572949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4854 : Forces 15 137 11 [1,3,0,8,0,6,9,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10800⟩, True.intro⟩, step10801⟩, True.intro⟩, True.intro⟩, step10802⟩, True.intro⟩, step10803⟩, step10804⟩, step10805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10806 : Forces 15 137 12 [1,3,0,8,0,6,9,0,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10807 : Forces 15 137 12 [1,3,11,8,0,6,9,0,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10808 : Forces 15 137 12 [1,3,0,8,11,6,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(126,p 0xeba72d46d72907148309414420834618830c2),(379,p 0x75d396a36b94838a418420a34618830c2),(189,p 0x75d356a2ea928389418420a24418820c2),(32,p 0x3ae98b51754941c420c24418820c2),(220,p 0x3ae96b51754941c420c24418820c2),(32,p 0x3ae96b51554841c420c24418820c2),(158,p 0x3ac96b5154c841c420c24318818c2),(63,p 0x74c5acaa6420e1c318818c2),(31,p 0x1d316b264a101c318818c2),(63,p 0x1d2d6b264a101c318818c2)] ?_
  decide +kernel

theorem step10809 : Forces 15 137 12 [1,3,0,8,0,6,9,11,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(278,p 0xeba72d464b4a0524e292622414834618830c2),(555,p 0xeba62d45ca4a04a4e25261e394824418820c2),(278,p 0x75d2d6a2e525025271e314824418820c2),(278,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step20308 : Forces 15 137 13 [1,3,0,8,0,6,9,0,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20309 : Forces 15 137 13 [1,3,12,8,0,6,9,0,11,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step20310 : Forces 15 137 13 [1,3,0,8,12,6,9,0,11,10,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a18b497290714830941442083c718838c2),(615,p 0x3ae9cb50c5a4b948389418420a34518828c2),(154,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step20311 : Forces 15 137 13 [1,3,0,8,0,6,9,12,11,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20312 : Forces 15 137 13 [1,3,0,8,0,6,9,0,11,10,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30246 : Forces 15 137 14 [1,3,0,8,0,6,9,0,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30247 : Forces 15 137 14 [1,3,13,8,0,6,9,0,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30248 : Forces 15 137 14 [1,3,0,8,13,6,9,0,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step36087 : Forces 15 137 15 [1,3,0,8,0,6,9,13,11,10,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36088 : Forces 15 137 15 [1,3,14,8,0,6,9,13,11,10,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step36089 : Forces 15 137 15 [1,3,0,8,14,6,9,13,11,10,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step36090 : Forces 15 137 15 [1,3,0,8,0,6,9,13,11,10,14,12,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step30249 : Forces 15 137 14 [1,3,0,8,0,6,9,13,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step36087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36088⟩, True.intro⟩, step36089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30250 : Forces 15 137 14 [1,3,0,8,0,6,9,0,11,10,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20313 : Forces 15 137 13 [1,3,0,8,0,6,9,0,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step30246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30247⟩, True.intro⟩, step30248⟩, True.intro⟩, True.intro⟩, step30249⟩, True.intro⟩, True.intro⟩, step30250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10810 : Forces 15 137 12 [1,3,0,8,0,6,9,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20309⟩, True.intro⟩, step20310⟩, True.intro⟩, True.intro⟩, step20311⟩, True.intro⟩, True.intro⟩, step20312⟩, step20313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10811 : Forces 15 137 12 [1,3,0,8,0,6,9,0,0,10,11,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20314 : Forces 15 137 13 [1,3,0,8,0,6,9,0,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20315 : Forces 15 137 13 [1,3,12,8,0,6,9,0,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20316 : Forces 15 137 13 [1,3,0,8,12,6,9,0,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20317 : Forces 15 137 13 [1,3,0,8,0,6,9,12,0,10,0,11,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a72d464b4a0524e292622414834618830c2),(714,p 0x3a62d45ca4a04a4e25261e394824418820c2),(477,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30251 : Forces 15 137 14 [1,3,0,8,0,6,9,0,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30252 : Forces 15 137 14 [1,3,13,8,0,6,9,0,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30253 : Forces 15 137 14 [1,3,0,8,13,6,9,0,12,10,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step30254 : Forces 15 137 14 [1,3,0,8,0,6,9,13,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step30255 : Forces 15 137 14 [1,3,0,8,0,6,9,0,12,10,13,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x2e520e290622394834618830c2),(527,p 0x2a4a0e21061e314824418820c2),(526,p 0x10840529418c6)] ?_
  decide +kernel

theorem step20318 : Forces 15 137 13 [1,3,0,8,0,6,9,0,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step30251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30252⟩, True.intro⟩, step30253⟩, True.intro⟩, True.intro⟩, step30254⟩, True.intro⟩, True.intro⟩, step30255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20319 : Forces 15 137 13 [1,3,0,8,0,6,9,0,0,10,12,11,5,2] [] Required := by
  refine priced 10001 [(611,p 0xcae520e250622394834518828c2),(534,p 0xbaa4a0e21061e314824418820c2),(76,p 0x174c941c394a1c318818c2),(77,p 0x134c841c314a1c318818c2),(76,p 0x4c9420314a1c318818c2)] ?_
  decide +kernel

theorem step10812 : Forces 15 137 12 [1,3,0,8,0,6,9,0,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20315⟩, True.intro⟩, step20316⟩, True.intro⟩, True.intro⟩, step20317⟩, step20318⟩, True.intro⟩, step20319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4855 : Forces 15 137 11 [1,3,0,8,0,6,9,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10807⟩, True.intro⟩, step10808⟩, True.intro⟩, True.intro⟩, step10809⟩, step10810⟩, True.intro⟩, step10811⟩, step10812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4856 : Forces 15 137 11 [1,3,0,8,0,6,9,0,0,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e250622394834518828c2),(1,p 0x1d398b2ebaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4857 : Forces 15 137 11 [1,3,0,8,0,6,9,0,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step2304 : Forces 15 137 10 [1,3,0,8,0,6,9,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4851⟩, True.intro⟩, step4852⟩, True.intro⟩, True.intro⟩, step4853⟩, step4854⟩, step4855⟩, step4856⟩, step4857⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
