import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6370 : Forces 15 137 11 [1,3,0,0,0,0,9,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step6371 : Forces 15 137 11 [1,3,10,0,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step14845 : Forces 15 137 12 [1,3,0,10,0,0,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14846 : Forces 15 137 12 [1,3,11,10,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26328 : Forces 15 137 13 [1,3,0,10,11,0,9,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c8314398834518828c2),(2,p 0xeba5ad42d692a4a0e447314318824418820c2),(2,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step26329 : Forces 15 137 13 [1,3,12,10,11,0,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step26330 : Forces 15 137 13 [1,3,0,10,11,12,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step26331 : Forces 15 137 13 [1,3,0,10,11,0,9,12,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step26332 : Forces 15 137 13 [1,3,0,10,11,0,9,0,8,6,12,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x74e62c731431892e520e4c8314398834518828c2),(434,p 0x1cc61321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33844 : Forces 15 137 14 [1,3,0,10,11,0,9,0,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33845 : Forces 15 137 14 [1,3,13,10,11,0,9,0,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33846 : Forces 15 137 14 [1,3,0,10,11,13,9,0,8,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33847 : Forces 15 137 14 [1,3,0,10,11,0,9,13,8,6,0,12,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step33848 : Forces 15 137 14 [1,3,0,10,11,0,9,0,8,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step26333 : Forces 15 137 13 [1,3,0,10,11,0,9,0,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33845⟩, True.intro⟩, True.intro⟩, step33846⟩, True.intro⟩, step33847⟩, True.intro⟩, True.intro⟩, step33848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14847 : Forces 15 137 12 [1,3,0,10,11,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26329⟩, True.intro⟩, True.intro⟩, step26330⟩, True.intro⟩, step26331⟩, True.intro⟩, True.intro⟩, step26332⟩, step26333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26334 : Forces 15 137 13 [1,3,0,10,0,11,9,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26335 : Forces 15 137 13 [1,3,12,10,0,11,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step26336 : Forces 15 137 13 [1,3,0,10,12,11,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step26337 : Forces 15 137 13 [1,3,0,10,0,11,9,12,8,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26338 : Forces 15 137 13 [1,3,0,10,0,11,9,0,8,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step33849 : Forces 15 137 14 [1,3,0,10,0,11,9,0,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33850 : Forces 15 137 14 [1,3,13,10,0,11,9,0,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33851 : Forces 15 137 14 [1,3,0,10,13,11,9,0,8,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33852 : Forces 15 137 14 [1,3,0,10,0,11,9,13,8,6,0,12,5,2] [] Required := by
  refine priced 10000 [(571,p 0x74e5a862d22d6822394834518828c2),(286,p 0x74e5a862d22d682239482c518828c2),(286,p 0x172d6a1a294824418820c2)] ?_
  decide +kernel

theorem step33853 : Forces 15 137 14 [1,3,0,10,0,11,9,0,8,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step26339 : Forces 15 137 13 [1,3,0,10,0,11,9,0,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33850⟩, True.intro⟩, step33851⟩, True.intro⟩, True.intro⟩, step33852⟩, True.intro⟩, True.intro⟩, step33853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14848 : Forces 15 137 12 [1,3,0,10,0,11,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26335⟩, True.intro⟩, step26336⟩, True.intro⟩, True.intro⟩, step26337⟩, True.intro⟩, True.intro⟩, step26338⟩, step26339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14849 : Forces 15 137 12 [1,3,0,10,0,0,9,11,8,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0x75d396a18b48b5a0aa239482c518828c2),(2,p 0x3ae9ab50b5a4aa239482c518828c2),(3,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step14850 : Forces 15 137 12 [1,3,0,10,0,0,9,0,8,6,11,0,5,2] [] Required := by
  refine priced 10000 [(182,p 0xe9cc58e628731264b41cba2394834618830c2),(182,p 0xe9cc58e62873125cb41caa2394834518828c2),(363,p 0xe9cc58e62863125ca41c9a2394834518828c2),(182,p 0xe9cc58e62863125ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step26340 : Forces 15 137 13 [1,3,0,10,0,0,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26341 : Forces 15 137 13 [1,3,12,10,0,0,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33854 : Forces 15 137 14 [1,3,0,10,12,0,9,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33855 : Forces 15 137 14 [1,3,13,10,12,0,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33856 : Forces 15 137 14 [1,3,0,10,12,13,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step33857 : Forces 15 137 14 [1,3,0,10,12,0,9,13,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step33858 : Forces 15 137 14 [1,3,0,10,12,0,9,0,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step26342 : Forces 15 137 13 [1,3,0,10,12,0,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33855⟩, True.intro⟩, True.intro⟩, step33856⟩, True.intro⟩, step33857⟩, True.intro⟩, True.intro⟩, step33858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33859 : Forces 15 137 14 [1,3,0,10,0,12,9,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33860 : Forces 15 137 14 [1,3,13,10,0,12,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33861 : Forces 15 137 14 [1,3,0,10,13,12,9,0,8,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33862 : Forces 15 137 14 [1,3,0,10,0,12,9,13,8,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step33863 : Forces 15 137 14 [1,3,0,10,0,12,9,0,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26343 : Forces 15 137 13 [1,3,0,10,0,12,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33860⟩, True.intro⟩, step33861⟩, True.intro⟩, True.intro⟩, step33862⟩, True.intro⟩, True.intro⟩, step33863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26344 : Forces 15 137 13 [1,3,0,10,0,0,9,12,8,6,0,11,5,2] [] Required := by
  refine priced 10000 [(571,p 0x1d396a18b48b5a0aa2394834518828c2),(286,p 0x1d396a18b48b5a0aa239482c518828c2),(286,p 0x5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step26345 : Forces 15 137 13 [1,3,0,10,0,0,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14851 : Forces 15 137 12 [1,3,0,10,0,0,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26341⟩, True.intro⟩, step26342⟩, step26343⟩, True.intro⟩, step26344⟩, True.intro⟩, True.intro⟩, step26345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6372 : Forces 15 137 11 [1,3,0,10,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14846⟩, True.intro⟩, step14847⟩, step14848⟩, True.intro⟩, step14849⟩, True.intro⟩, True.intro⟩, step14850⟩, step14851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14852 : Forces 15 137 12 [1,3,0,0,10,0,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14853 : Forces 15 137 12 [1,3,11,0,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26346 : Forces 15 137 13 [1,3,0,11,10,0,9,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c8314398834518828c2),(2,p 0xeba5ad42d692a4a0e447314318824418820c2),(2,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step26347 : Forces 15 137 13 [1,3,12,11,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step26348 : Forces 15 137 13 [1,3,0,11,10,12,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step26349 : Forces 15 137 13 [1,3,0,11,10,0,9,12,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step26350 : Forces 15 137 13 [1,3,0,11,10,0,9,0,8,6,12,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x74e62c731431892e520e4c8314398834518828c2),(434,p 0x1cc61321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33864 : Forces 15 137 14 [1,3,0,11,10,0,9,0,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33865 : Forces 15 137 14 [1,3,13,11,10,0,9,0,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33866 : Forces 15 137 14 [1,3,0,11,10,13,9,0,8,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33867 : Forces 15 137 14 [1,3,0,11,10,0,9,13,8,6,0,12,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step33868 : Forces 15 137 14 [1,3,0,11,10,0,9,0,8,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step26351 : Forces 15 137 13 [1,3,0,11,10,0,9,0,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33865⟩, True.intro⟩, True.intro⟩, step33866⟩, True.intro⟩, step33867⟩, True.intro⟩, True.intro⟩, step33868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14854 : Forces 15 137 12 [1,3,0,11,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26347⟩, True.intro⟩, True.intro⟩, step26348⟩, True.intro⟩, step26349⟩, True.intro⟩, True.intro⟩, step26350⟩, step26351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14855 : Forces 15 137 12 [1,3,0,0,10,11,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14856 : Forces 15 137 12 [1,3,0,0,10,0,9,11,8,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0a90628f2c518828c2),(1,p 0x1d5cb5a878c628b24318818c2)] ?_
  decide +kernel

theorem step14857 : Forces 15 137 12 [1,3,0,0,10,0,9,0,8,6,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step26352 : Forces 15 137 13 [1,3,0,0,10,0,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step26353 : Forces 15 137 13 [1,3,12,0,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33869 : Forces 15 137 14 [1,3,0,12,10,0,9,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33870 : Forces 15 137 14 [1,3,13,12,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33871 : Forces 15 137 14 [1,3,0,12,10,13,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step33872 : Forces 15 137 14 [1,3,0,12,10,0,9,13,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step33873 : Forces 15 137 14 [1,3,0,12,10,0,9,0,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step26354 : Forces 15 137 13 [1,3,0,12,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33870⟩, True.intro⟩, True.intro⟩, step33871⟩, True.intro⟩, step33872⟩, True.intro⟩, True.intro⟩, step33873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26355 : Forces 15 137 13 [1,3,0,0,10,12,9,0,8,6,0,11,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step26356 : Forces 15 137 13 [1,3,0,0,10,0,9,12,8,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a18b48b5a0a90628f2c518828c2),(1,p 0x5cb5a878c628b24318818c2)] ?_
  decide +kernel

theorem step26357 : Forces 15 137 13 [1,3,0,0,10,0,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14858 : Forces 15 137 12 [1,3,0,0,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26353⟩, step26354⟩, True.intro⟩, step26355⟩, True.intro⟩, step26356⟩, True.intro⟩, True.intro⟩, step26357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6373 : Forces 15 137 11 [1,3,0,0,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14853⟩, step14854⟩, True.intro⟩, step14855⟩, True.intro⟩, step14856⟩, True.intro⟩, True.intro⟩, step14857⟩, step14858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14859 : Forces 15 137 12 [1,3,0,0,0,10,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step14860 : Forces 15 137 12 [1,3,11,0,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26358 : Forces 15 137 13 [1,3,0,11,0,10,9,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26359 : Forces 15 137 13 [1,3,12,11,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step26360 : Forces 15 137 13 [1,3,0,11,12,10,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step26361 : Forces 15 137 13 [1,3,0,11,0,10,9,12,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step26362 : Forces 15 137 13 [1,3,0,11,0,10,9,0,8,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step26363 : Forces 15 137 13 [1,3,0,11,0,10,9,0,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14861 : Forces 15 137 12 [1,3,0,11,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26359⟩, True.intro⟩, step26360⟩, True.intro⟩, True.intro⟩, step26361⟩, True.intro⟩, True.intro⟩, step26362⟩, step26363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14862 : Forces 15 137 12 [1,3,0,0,11,10,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14863 : Forces 15 137 12 [1,3,0,0,0,10,9,11,8,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step14864 : Forces 15 137 12 [1,3,0,0,0,10,9,0,8,6,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step26364 : Forces 15 137 13 [1,3,0,0,0,10,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step26365 : Forces 15 137 13 [1,3,12,0,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step33874 : Forces 15 137 14 [1,3,0,12,0,10,9,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33875 : Forces 15 137 14 [1,3,13,12,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33876 : Forces 15 137 14 [1,3,0,12,13,10,9,0,8,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33877 : Forces 15 137 14 [1,3,0,12,0,10,9,13,8,6,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a862d22d682239482c518828c2),(834,p 0xb5ac294a1c318818c2),(833,p 0x294a)] ?_
  decide +kernel

theorem step33878 : Forces 15 137 14 [1,3,0,12,0,10,9,0,8,6,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step26366 : Forces 15 137 13 [1,3,0,12,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33875⟩, True.intro⟩, step33876⟩, True.intro⟩, True.intro⟩, step33877⟩, True.intro⟩, True.intro⟩, step33878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26367 : Forces 15 137 13 [1,3,0,0,12,10,9,0,8,6,0,11,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step26368 : Forces 15 137 13 [1,3,0,0,0,10,9,12,8,6,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26369 : Forces 15 137 13 [1,3,0,0,0,10,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14865 : Forces 15 137 12 [1,3,0,0,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26365⟩, step26366⟩, step26367⟩, True.intro⟩, True.intro⟩, step26368⟩, True.intro⟩, True.intro⟩, step26369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6374 : Forces 15 137 11 [1,3,0,0,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14860⟩, step14861⟩, step14862⟩, True.intro⟩, True.intro⟩, step14863⟩, True.intro⟩, True.intro⟩, step14864⟩, step14865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6375 : Forces 15 137 11 [1,3,0,0,0,0,9,10,8,6,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step6376 : Forces 15 137 11 [1,3,0,0,0,0,9,0,8,6,10,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step6377 : Forces 15 137 11 [1,3,0,0,0,0,9,0,8,6,0,10,5,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a4b94839544f34518828c2),(385,p 0x10840d2c91c318818c2),(1154,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step2621 : Forces 15 137 10 [1,3,0,0,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6371⟩, step6372⟩, step6373⟩, step6374⟩, True.intro⟩, step6375⟩, True.intro⟩, True.intro⟩, step6376⟩, step6377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2622 : Forces 15 137 10 [1,3,0,0,0,0,0,9,8,6,0,0,5,2] [] Required := by
  refine priced 10000 [(42,p 0x3ae9cb50e5a472d05d54d134618830c2),(464,p 0x3ae9cb50e5a462d05d54d134618830c2),(85,p 0x3ae9cb50c5a45ad055344d2c518828c2),(337,p 0xeb25ad44cf34b24418820c2),(85,p 0x3a5ad644f34b1c318818c2),(84,p 0x3a5ad644f3491c318818c2),(84,p 0x3a5ad644d2c91c318818c2),(127,p 0x3a5ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step2623 : Forces 15 137 10 [1,3,0,0,0,0,0,0,8,6,9,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x3a7316398a1cc4975d544f34518828c2),(606,p 0x3a7316398a18c49755344f34518828c2),(151,p 0x3a7316398a18c4975533cd2c518828c2),(152,p 0x1cc61344f3491c318818c2),(151,p 0x18c6113cf2c91c318818c2),(152,p 0x3c631818c6)] ?_
  decide +kernel

theorem step2624 : Forces 15 137 10 [1,3,0,0,0,0,0,0,8,6,0,9,5,2] [] Required := by
  refine collision 8 10 11 13 14 ?_
  decide +kernel

theorem step1517 : Forces 15 137 9 [1,3,0,0,0,0,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 10002 [(27,p 0x74e62c73146575d544f34518828c2),(782,p 0x74e62c731465755344f34518828c2),(27,p 0x74e62c731465755344d2c518828c2),(119,p 0x74e62c73145d75513cb24418820c2),(66,p 0x73185d344f3491c318818c2),(53,p 0x731855344f3491c318818c2),(67,p 0x6b1855144f2c91c318818c2),(13,p 0x63184d144f2c91c318818c2),(66,p 0x63184d13cf2c91c318818c2),(53,p 0x89e318c1c318818c2)] ?_
  decide +kernel

theorem step2625 : Forces 15 137 10 [1,3,0,0,0,0,0,0,0,6,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3a72d465755344f34518828c2),(2,p 0x3a5ad45d54d13cd24418820c2),(2,p 0x5ad655344f3491c318818c2)] ?_
  decide +kernel

theorem step2626 : Forces 15 137 10 [1,3,9,0,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

end Pure15L137
