import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4530 : Forces 15 137 11 [1,3,0,6,0,9,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4531 : Forces 15 137 11 [1,3,10,6,0,9,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8caea9273111ca40c51852882942),(2,p 0x3ae96b51755320e61e3148),(2,p 0x3a5ad6553447398314a)] ?_
  decide +kernel

theorem step4532 : Forces 15 137 11 [1,3,0,6,10,9,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8caea92730839439c834518828c2),(434,p 0x1d2d6b2a9a239cc1c318818c2)] ?_
  decide +kernel

theorem step9938 : Forces 15 137 12 [1,3,0,6,0,9,10,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9939 : Forces 15 137 12 [1,3,11,6,0,9,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad455321071a2948)] ?_
  decide +kernel

theorem step9940 : Forces 15 137 12 [1,3,0,6,11,9,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0xeba72d4657290712830841442083c718838c2),(615,p 0x75d396a32b948389418420a34518828c2),(154,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step18994 : Forces 15 137 13 [1,3,0,6,0,9,10,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step18995 : Forces 15 137 13 [1,3,12,6,0,9,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step18996 : Forces 15 137 13 [1,3,0,6,12,9,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step29522 : Forces 15 137 14 [1,3,0,6,0,9,10,11,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29523 : Forces 15 137 14 [1,3,13,6,0,9,10,11,12,8,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step29524 : Forces 15 137 14 [1,3,0,6,13,9,10,11,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step29525 : Forces 15 137 14 [1,3,0,6,0,9,10,11,12,8,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step29526 : Forces 15 137 14 [1,3,0,6,0,9,10,11,12,8,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step18997 : Forces 15 137 13 [1,3,0,6,0,9,10,11,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step29522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29523⟩, True.intro⟩, step29524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29525⟩, step29526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18998 : Forces 15 137 13 [1,3,0,6,0,9,10,11,0,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731464b4a0524e252622394834518828c2),(1,p 0x1d398b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step18999 : Forces 15 137 13 [1,3,0,6,0,9,10,11,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step9941 : Forces 15 137 12 [1,3,0,6,0,9,10,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step18994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18995⟩, True.intro⟩, step18996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18997⟩, True.intro⟩, step18998⟩, step18999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9942 : Forces 15 137 12 [1,3,0,6,0,9,10,0,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step9943 : Forces 15 137 12 [1,3,0,6,0,9,10,0,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step19000 : Forces 15 137 13 [1,3,0,6,0,9,10,0,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19001 : Forces 15 137 13 [1,3,12,6,0,9,10,0,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step19002 : Forces 15 137 13 [1,3,0,6,12,9,10,0,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29527 : Forces 15 137 14 [1,3,0,6,0,9,10,12,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29528 : Forces 15 137 14 [1,3,13,6,0,9,10,12,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29529 : Forces 15 137 14 [1,3,0,6,13,9,10,12,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step35766 : Forces 15 137 15 [1,3,0,6,0,9,10,12,13,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35767 : Forces 15 137 15 [1,3,14,6,0,9,10,12,13,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35768 : Forces 15 137 15 [1,3,0,6,14,9,10,12,13,8,0,11,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step35769 : Forces 15 137 15 [1,3,0,6,0,9,10,12,13,8,14,11,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step29530 : Forces 15 137 14 [1,3,0,6,0,9,10,12,13,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step35766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35767⟩, True.intro⟩, step35768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29531 : Forces 15 137 14 [1,3,0,6,0,9,10,12,0,8,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step19003 : Forces 15 137 13 [1,3,0,6,0,9,10,12,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29528⟩, True.intro⟩, step29529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29530⟩, True.intro⟩, step29531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29532 : Forces 15 137 14 [1,3,0,6,0,9,10,0,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29533 : Forces 15 137 14 [1,3,13,6,0,9,10,0,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29534 : Forces 15 137 14 [1,3,0,6,13,9,10,0,12,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step35770 : Forces 15 137 15 [1,3,0,6,0,9,10,13,12,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35771 : Forces 15 137 15 [1,3,14,6,0,9,10,13,12,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35772 : Forces 15 137 15 [1,3,0,6,14,9,10,13,12,8,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35773 : Forces 15 137 15 [1,3,0,6,0,9,10,13,12,8,14,11,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step29535 : Forces 15 137 14 [1,3,0,6,0,9,10,13,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step35770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35771⟩, True.intro⟩, step35772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29536 : Forces 15 137 14 [1,3,0,6,0,9,10,0,12,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19004 : Forces 15 137 13 [1,3,0,6,0,9,10,0,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29533⟩, True.intro⟩, step29534⟩, True.intro⟩, True.intro⟩, step29535⟩, True.intro⟩, True.intro⟩, step29536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19005 : Forces 15 137 13 [1,3,0,6,0,9,10,0,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9944 : Forces 15 137 12 [1,3,0,6,0,9,10,0,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step19000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19001⟩, True.intro⟩, step19002⟩, True.intro⟩, True.intro⟩, step19003⟩, step19004⟩, True.intro⟩, step19005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4533 : Forces 15 137 11 [1,3,0,6,0,9,10,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step9938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9939⟩, True.intro⟩, step9940⟩, True.intro⟩, True.intro⟩, step9941⟩, step9942⟩, True.intro⟩, step9943⟩, step9944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9945 : Forces 15 137 12 [1,3,0,6,0,9,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9946 : Forces 15 137 12 [1,3,11,6,0,9,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0xeba72d464b4a0a9273111ca40c51852882942),(270,p 0x7592d6a2a5250448398314a),(270,p 0x1d2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step9947 : Forces 15 137 12 [1,3,0,6,11,9,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step19006 : Forces 15 137 13 [1,3,0,6,0,9,11,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step19007 : Forces 15 137 13 [1,3,12,6,0,9,11,10,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step19008 : Forces 15 137 13 [1,3,0,6,12,9,11,10,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step19009 : Forces 15 137 13 [1,3,0,6,0,9,11,10,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19010 : Forces 15 137 13 [1,3,0,6,0,9,11,10,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step29537 : Forces 15 137 14 [1,3,0,6,0,9,11,10,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29538 : Forces 15 137 14 [1,3,13,6,0,9,11,10,0,8,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29539 : Forces 15 137 14 [1,3,0,6,13,9,11,10,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step29540 : Forces 15 137 14 [1,3,0,6,0,9,11,10,13,8,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29541 : Forces 15 137 14 [1,3,0,6,0,9,11,10,0,8,13,12,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step19011 : Forces 15 137 13 [1,3,0,6,0,9,11,10,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step29537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29538⟩, True.intro⟩, step29539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29540⟩, True.intro⟩, step29541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9948 : Forces 15 137 12 [1,3,0,6,0,9,11,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19007⟩, True.intro⟩, step19008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19009⟩, True.intro⟩, step19010⟩, step19011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19012 : Forces 15 137 13 [1,3,0,6,0,9,0,10,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step19013 : Forces 15 137 13 [1,3,12,6,0,9,0,10,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step19014 : Forces 15 137 13 [1,3,0,6,12,9,0,10,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19015 : Forces 15 137 13 [1,3,0,6,0,9,12,10,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19016 : Forces 15 137 13 [1,3,0,6,0,9,0,10,11,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step19017 : Forces 15 137 13 [1,3,0,6,0,9,0,10,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step9949 : Forces 15 137 12 [1,3,0,6,0,9,0,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19013⟩, True.intro⟩, step19014⟩, True.intro⟩, step19015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19016⟩, step19017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9950 : Forces 15 137 12 [1,3,0,6,0,9,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0x74e62cb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step19018 : Forces 15 137 13 [1,3,0,6,0,9,0,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19019 : Forces 15 137 13 [1,3,12,6,0,9,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step19020 : Forces 15 137 13 [1,3,0,6,12,9,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29542 : Forces 15 137 14 [1,3,0,6,0,9,12,10,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29543 : Forces 15 137 14 [1,3,13,6,0,9,12,10,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29544 : Forces 15 137 14 [1,3,0,6,13,9,12,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step29545 : Forces 15 137 14 [1,3,0,6,0,9,12,10,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29546 : Forces 15 137 14 [1,3,0,6,0,9,12,10,0,8,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step19021 : Forces 15 137 13 [1,3,0,6,0,9,12,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29543⟩, True.intro⟩, step29544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29545⟩, True.intro⟩, step29546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29547 : Forces 15 137 14 [1,3,0,6,0,9,0,10,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29548 : Forces 15 137 14 [1,3,13,6,0,9,0,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29549 : Forces 15 137 14 [1,3,0,6,13,9,0,10,12,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step29550 : Forces 15 137 14 [1,3,0,6,0,9,13,10,12,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step29551 : Forces 15 137 14 [1,3,0,6,0,9,0,10,12,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step19022 : Forces 15 137 13 [1,3,0,6,0,9,0,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29548⟩, True.intro⟩, step29549⟩, True.intro⟩, step29550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19023 : Forces 15 137 13 [1,3,0,6,0,9,0,10,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9951 : Forces 15 137 12 [1,3,0,6,0,9,0,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step19018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19019⟩, True.intro⟩, step19020⟩, True.intro⟩, step19021⟩, True.intro⟩, step19022⟩, True.intro⟩, step19023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4534 : Forces 15 137 11 [1,3,0,6,0,9,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step9945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9946⟩, True.intro⟩, step9947⟩, True.intro⟩, step9948⟩, True.intro⟩, step9949⟩, True.intro⟩, step9950⟩, step9951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9952 : Forces 15 137 12 [1,3,0,6,0,9,0,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step9953 : Forces 15 137 12 [1,3,11,6,0,9,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad44d11ce61a2948)] ?_
  decide +kernel

theorem step9954 : Forces 15 137 12 [1,3,0,6,11,9,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 87 [(1,p 0xeba72d439692ea94730939449c83c718838c2),(1,p 0xeba72d431692ea92730839439c834618830c2),(5,p 0xeba72d431692ea92730839439c834518828c2),(1,p 0xeba6ad42d692aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step19024 : Forces 15 137 13 [1,3,0,6,0,9,11,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19025 : Forces 15 137 13 [1,3,12,6,0,9,11,0,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step19026 : Forces 15 137 13 [1,3,0,6,12,9,11,0,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step29552 : Forces 15 137 14 [1,3,0,6,0,9,11,12,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29553 : Forces 15 137 14 [1,3,13,6,0,9,11,12,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step29554 : Forces 15 137 14 [1,3,0,6,13,9,11,12,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step29555 : Forces 15 137 14 [1,3,0,6,0,9,11,12,10,8,13,0,5,2] [] Required := by
  refine priced 9998 [(107,p 0xe9cc58e628731231882641483c618830c2),(214,p 0x74e62c731439892239483c618830c2),(107,p 0x74e62c7314398922394834618830c2),(53,p 0x74e62c731435892239482c418820c2),(695,p 0x1d398b1e314824418820c2)] ?_
  decide +kernel

theorem step29556 : Forces 15 137 14 [1,3,0,6,0,9,11,12,10,8,0,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step19027 : Forces 15 137 13 [1,3,0,6,0,9,11,12,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step29552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29553⟩, True.intro⟩, step29554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29555⟩, step29556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19028 : Forces 15 137 13 [1,3,0,6,0,9,11,0,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step29557 : Forces 15 137 14 [1,3,0,6,0,9,11,0,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29558 : Forces 15 137 14 [1,3,13,6,0,9,11,0,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29559 : Forces 15 137 14 [1,3,0,6,13,9,11,0,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35774 : Forces 15 137 15 [1,3,0,6,0,9,11,13,10,8,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35775 : Forces 15 137 15 [1,3,14,6,0,9,11,13,10,8,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35776 : Forces 15 137 15 [1,3,0,6,14,9,11,13,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step35777 : Forces 15 137 15 [1,3,0,6,0,9,11,13,10,8,14,12,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step29560 : Forces 15 137 14 [1,3,0,6,0,9,11,13,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step35774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35775⟩, True.intro⟩, step35776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29561 : Forces 15 137 14 [1,3,0,6,0,9,11,0,10,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19029 : Forces 15 137 13 [1,3,0,6,0,9,11,0,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step29557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29558⟩, True.intro⟩, step29559⟩, True.intro⟩, True.intro⟩, step29560⟩, True.intro⟩, True.intro⟩, step29561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9955 : Forces 15 137 12 [1,3,0,6,0,9,11,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19025⟩, True.intro⟩, step19026⟩, True.intro⟩, True.intro⟩, step19027⟩, True.intro⟩, True.intro⟩, step19028⟩, step19029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19030 : Forces 15 137 13 [1,3,0,6,0,9,0,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step19031 : Forces 15 137 13 [1,3,12,6,0,9,0,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step19032 : Forces 15 137 13 [1,3,0,6,12,9,0,11,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step19033 : Forces 15 137 13 [1,3,0,6,0,9,12,11,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19034 : Forces 15 137 13 [1,3,0,6,0,9,0,11,10,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step29562 : Forces 15 137 14 [1,3,0,6,0,9,0,11,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29563 : Forces 15 137 14 [1,3,13,6,0,9,0,11,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29564 : Forces 15 137 14 [1,3,0,6,13,9,0,11,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35778 : Forces 15 137 15 [1,3,0,6,0,9,13,11,10,8,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35779 : Forces 15 137 15 [1,3,14,6,0,9,13,11,10,8,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35780 : Forces 15 137 15 [1,3,0,6,14,9,13,11,10,8,0,12,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step35781 : Forces 15 137 15 [1,3,0,6,0,9,13,11,10,8,14,12,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step29565 : Forces 15 137 14 [1,3,0,6,0,9,13,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step35778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35779⟩, True.intro⟩, step35780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29566 : Forces 15 137 14 [1,3,0,6,0,9,0,11,10,8,13,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step19035 : Forces 15 137 13 [1,3,0,6,0,9,0,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step29562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29563⟩, True.intro⟩, step29564⟩, True.intro⟩, step29565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9956 : Forces 15 137 12 [1,3,0,6,0,9,0,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19031⟩, True.intro⟩, step19032⟩, True.intro⟩, step19033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19034⟩, step19035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9957 : Forces 15 137 12 [1,3,0,6,0,9,0,0,10,8,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125d524e622394834518828c2),(1,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step9958 : Forces 15 137 12 [1,3,0,6,0,9,0,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4535 : Forces 15 137 11 [1,3,0,6,0,9,0,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step9952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9953⟩, True.intro⟩, step9954⟩, True.intro⟩, step9955⟩, step9956⟩, True.intro⟩, True.intro⟩, step9957⟩, step9958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4536 : Forces 15 137 11 [1,3,0,6,0,9,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5195d524e622394834518828c2),(1,p 0xe9cc59755320e61e314824418820c2)] ?_
  decide +kernel

theorem step9959 : Forces 15 137 12 [1,3,0,6,0,9,0,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step9960 : Forces 15 137 12 [1,3,11,6,0,9,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9961 : Forces 15 137 12 [1,3,0,6,11,9,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step19036 : Forces 15 137 13 [1,3,0,6,0,9,11,0,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19037 : Forces 15 137 13 [1,3,12,6,0,9,11,0,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19038 : Forces 15 137 13 [1,3,0,6,12,9,11,0,0,8,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d396a32a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step29567 : Forces 15 137 14 [1,3,0,6,0,9,11,12,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29568 : Forces 15 137 14 [1,3,13,6,0,9,11,12,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29569 : Forces 15 137 14 [1,3,0,6,13,9,11,12,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step35782 : Forces 15 137 15 [1,3,0,6,0,9,11,12,13,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35783 : Forces 15 137 15 [1,3,14,6,0,9,11,12,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35784 : Forces 15 137 15 [1,3,0,6,14,9,11,12,13,8,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step35785 : Forces 15 137 15 [1,3,0,6,0,9,11,12,13,8,14,10,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step29570 : Forces 15 137 14 [1,3,0,6,0,9,11,12,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35783⟩, True.intro⟩, step35784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29571 : Forces 15 137 14 [1,3,0,6,0,9,11,12,0,8,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step19039 : Forces 15 137 13 [1,3,0,6,0,9,11,12,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29568⟩, True.intro⟩, step29569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29570⟩, True.intro⟩, step29571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19040 : Forces 15 137 13 [1,3,0,6,0,9,11,0,12,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19041 : Forces 15 137 13 [1,3,0,6,0,9,11,0,0,8,12,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step9962 : Forces 15 137 12 [1,3,0,6,0,9,11,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19037⟩, True.intro⟩, step19038⟩, True.intro⟩, True.intro⟩, step19039⟩, step19040⟩, True.intro⟩, step19041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19042 : Forces 15 137 13 [1,3,0,6,0,9,0,11,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19043 : Forces 15 137 13 [1,3,12,6,0,9,0,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19044 : Forces 15 137 13 [1,3,0,6,12,9,0,11,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step29572 : Forces 15 137 14 [1,3,0,6,0,9,12,11,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29573 : Forces 15 137 14 [1,3,13,6,0,9,12,11,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29574 : Forces 15 137 14 [1,3,0,6,13,9,12,11,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step29575 : Forces 15 137 14 [1,3,0,6,0,9,12,11,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29576 : Forces 15 137 14 [1,3,0,6,0,9,12,11,0,8,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step19045 : Forces 15 137 13 [1,3,0,6,0,9,12,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29573⟩, True.intro⟩, step29574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29575⟩, True.intro⟩, step29576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29577 : Forces 15 137 14 [1,3,0,6,0,9,0,11,12,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29578 : Forces 15 137 14 [1,3,13,6,0,9,0,11,12,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29579 : Forces 15 137 14 [1,3,0,6,13,9,0,11,12,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d396a18b48b5a0a94730839441c834618830c2),(454,p 0x1d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step35786 : Forces 15 137 15 [1,3,0,6,0,9,13,11,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35787 : Forces 15 137 15 [1,3,14,6,0,9,13,11,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35788 : Forces 15 137 15 [1,3,0,6,14,9,13,11,12,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35789 : Forces 15 137 15 [1,3,0,6,0,9,13,11,12,8,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step29580 : Forces 15 137 14 [1,3,0,6,0,9,13,11,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35787⟩, True.intro⟩, step35788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29581 : Forces 15 137 14 [1,3,0,6,0,9,0,11,12,8,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step19046 : Forces 15 137 13 [1,3,0,6,0,9,0,11,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29578⟩, True.intro⟩, step29579⟩, True.intro⟩, step29580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19047 : Forces 15 137 13 [1,3,0,6,0,9,0,11,0,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9963 : Forces 15 137 12 [1,3,0,6,0,9,0,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19043⟩, True.intro⟩, step19044⟩, True.intro⟩, step19045⟩, True.intro⟩, step19046⟩, True.intro⟩, step19047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19048 : Forces 15 137 13 [1,3,0,6,0,9,0,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step19049 : Forces 15 137 13 [1,3,12,6,0,9,0,0,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19050 : Forces 15 137 13 [1,3,0,6,12,9,0,0,11,8,0,10,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step29582 : Forces 15 137 14 [1,3,0,6,0,9,12,0,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29583 : Forces 15 137 14 [1,3,13,6,0,9,12,0,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29584 : Forces 15 137 14 [1,3,0,6,13,9,12,0,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35790 : Forces 15 137 15 [1,3,0,6,0,9,12,13,11,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35791 : Forces 15 137 15 [1,3,14,6,0,9,12,13,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35792 : Forces 15 137 15 [1,3,0,6,14,9,12,13,11,8,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a45ad034618830c2),(370,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step35793 : Forces 15 137 15 [1,3,0,6,0,9,12,13,11,8,14,10,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step29585 : Forces 15 137 14 [1,3,0,6,0,9,12,13,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35791⟩, True.intro⟩, step35792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29586 : Forces 15 137 14 [1,3,0,6,0,9,12,0,11,8,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step19051 : Forces 15 137 13 [1,3,0,6,0,9,12,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29583⟩, True.intro⟩, step29584⟩, True.intro⟩, True.intro⟩, step29585⟩, True.intro⟩, True.intro⟩, step29586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29587 : Forces 15 137 14 [1,3,0,6,0,9,0,12,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29588 : Forces 15 137 14 [1,3,13,6,0,9,0,12,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29589 : Forces 15 137 14 [1,3,0,6,13,9,0,12,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35794 : Forces 15 137 15 [1,3,0,6,0,9,13,12,11,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35795 : Forces 15 137 15 [1,3,14,6,0,9,13,12,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35796 : Forces 15 137 15 [1,3,0,6,14,9,13,12,11,8,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step35797 : Forces 15 137 15 [1,3,0,6,0,9,13,12,11,8,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step29590 : Forces 15 137 14 [1,3,0,6,0,9,13,12,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35795⟩, True.intro⟩, step35796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29591 : Forces 15 137 14 [1,3,0,6,0,9,0,12,11,8,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step19052 : Forces 15 137 13 [1,3,0,6,0,9,0,12,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29588⟩, True.intro⟩, step29589⟩, True.intro⟩, step29590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19053 : Forces 15 137 13 [1,3,0,6,0,9,0,0,11,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9964 : Forces 15 137 12 [1,3,0,6,0,9,0,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19049⟩, True.intro⟩, step19050⟩, True.intro⟩, step19051⟩, step19052⟩, True.intro⟩, True.intro⟩, step19053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9965 : Forces 15 137 12 [1,3,0,6,0,9,0,0,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4537 : Forces 15 137 11 [1,3,0,6,0,9,0,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step9959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9960⟩, True.intro⟩, step9961⟩, True.intro⟩, step9962⟩, step9963⟩, step9964⟩, True.intro⟩, step9965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2223 : Forces 15 137 10 [1,3,0,6,0,9,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4531⟩, True.intro⟩, step4532⟩, True.intro⟩, step4533⟩, step4534⟩, step4535⟩, True.intro⟩, step4536⟩, step4537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4538 : Forces 15 137 11 [1,3,0,6,0,0,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a2394834518828c2),(2,p 0x3ae96b51754941c89e314824418820c2),(2,p 0x3a5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step4539 : Forces 15 137 11 [1,3,10,6,0,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4d11ca40c51852882942),(2,p 0x3ae96b51754941c89e3148),(2,p 0x3a5ad655321071e314a)] ?_
  decide +kernel

theorem step4540 : Forces 15 137 11 [1,3,0,6,10,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(851,p 0x1d74e5a8cae520e4c8314398834518828c2),(213,p 0x1d64b5a8aaa4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step9966 : Forces 15 137 12 [1,3,0,6,0,10,9,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9967 : Forces 15 137 12 [1,3,11,6,0,10,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad455321071a2948)] ?_
  decide +kernel

theorem step9968 : Forces 15 137 12 [1,3,0,6,11,10,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0xeba72d4657290712830841442083c718838c2),(615,p 0x75d396a32b948389418420a34518828c2),(154,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step19054 : Forces 15 137 13 [1,3,0,6,0,10,9,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step19055 : Forces 15 137 13 [1,3,12,6,0,10,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51525281a2948)] ?_
  decide +kernel

theorem step19056 : Forces 15 137 13 [1,3,0,6,12,10,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c96940a49c4a4c34518828c2),(434,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step19057 : Forces 15 137 13 [1,3,0,6,0,10,9,11,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19058 : Forces 15 137 13 [1,3,0,6,0,10,9,11,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step19059 : Forces 15 137 13 [1,3,0,6,0,10,9,11,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step9969 : Forces 15 137 12 [1,3,0,6,0,10,9,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19055⟩, True.intro⟩, step19056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19057⟩, True.intro⟩, step19058⟩, step19059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9970 : Forces 15 137 12 [1,3,0,6,0,10,9,0,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step9971 : Forces 15 137 12 [1,3,0,6,0,10,9,0,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step9972 : Forces 15 137 12 [1,3,0,6,0,10,9,0,0,8,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8baa520e25061e39482c518828c2),(1,p 0x264210)] ?_
  decide +kernel

theorem step4541 : Forces 15 137 11 [1,3,0,6,0,10,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step9966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9967⟩, True.intro⟩, step9968⟩, True.intro⟩, True.intro⟩, step9969⟩, step9970⟩, True.intro⟩, step9971⟩, step9972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4542 : Forces 15 137 11 [1,3,0,6,0,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1d74e5a8c96940a49caa239482c518828c2),(152,p 0x1d74e5a8c96940a49c9a239482c518828c2),(454,p 0x1d74e5a8b94940a49c9a239482c518828c2),(303,p 0x1d64b5a8a94940949c89a294824418820c2),(152,p 0xc630318c)] ?_
  decide +kernel

theorem step9973 : Forces 15 137 12 [1,3,0,6,0,0,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9974 : Forces 15 137 12 [1,3,11,6,0,0,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 10004 [(380,p 0xeba72d439692e5a0e55120a40e51872883942),(126,p 0xeb25ad44c841c7962948),(1519,p 0xeae5ad44c841c7962948),(127,p 0x3ab96b5084207962948)] ?_
  decide +kernel

theorem step9975 : Forces 15 137 12 [1,3,0,6,11,0,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step19060 : Forces 15 137 13 [1,3,0,6,0,11,9,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19061 : Forces 15 137 13 [1,3,12,6,0,11,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step19062 : Forces 15 137 13 [1,3,0,6,12,11,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step29592 : Forces 15 137 14 [1,3,0,6,0,11,9,12,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29593 : Forces 15 137 14 [1,3,13,6,0,11,9,12,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step29594 : Forces 15 137 14 [1,3,0,6,13,11,9,12,10,8,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step29595 : Forces 15 137 14 [1,3,0,6,0,11,9,12,10,8,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step29596 : Forces 15 137 14 [1,3,0,6,0,11,9,12,10,8,0,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step19063 : Forces 15 137 13 [1,3,0,6,0,11,9,12,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step29592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29593⟩, True.intro⟩, step29594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29595⟩, step29596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19064 : Forces 15 137 13 [1,3,0,6,0,11,9,0,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step29597 : Forces 15 137 14 [1,3,0,6,0,11,9,0,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29598 : Forces 15 137 14 [1,3,13,6,0,11,9,0,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29599 : Forces 15 137 14 [1,3,0,6,13,11,9,0,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35798 : Forces 15 137 15 [1,3,0,6,0,11,9,13,10,8,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35799 : Forces 15 137 15 [1,3,14,6,0,11,9,13,10,8,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35800 : Forces 15 137 15 [1,3,0,6,14,11,9,13,10,8,0,12,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step35801 : Forces 15 137 15 [1,3,0,6,0,11,9,13,10,8,14,12,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step29600 : Forces 15 137 14 [1,3,0,6,0,11,9,13,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step35798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35799⟩, True.intro⟩, step35800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29601 : Forces 15 137 14 [1,3,0,6,0,11,9,0,10,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19065 : Forces 15 137 13 [1,3,0,6,0,11,9,0,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step29597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29598⟩, True.intro⟩, step29599⟩, True.intro⟩, True.intro⟩, step29600⟩, True.intro⟩, True.intro⟩, step29601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9976 : Forces 15 137 12 [1,3,0,6,0,11,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19061⟩, True.intro⟩, step19062⟩, True.intro⟩, True.intro⟩, step19063⟩, True.intro⟩, True.intro⟩, step19064⟩, step19065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9977 : Forces 15 137 12 [1,3,0,6,0,0,9,11,10,8,0,0,5,2] [] Required := by
  refine priced 10002 [(645,p 0x75d396a18b48b5a0aa239482c518828c2),(323,p 0x3ae98b50b5a499e39482c518828c2),(215,p 0x1d64b5a889a294824418820c2),(107,p 0xc630318c)] ?_
  decide +kernel

theorem step9978 : Forces 15 137 12 [1,3,0,6,0,0,9,0,10,8,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125ca41c9a2394834518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step9979 : Forces 15 137 12 [1,3,0,6,0,0,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4543 : Forces 15 137 11 [1,3,0,6,0,0,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step9973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9974⟩, True.intro⟩, step9975⟩, step9976⟩, True.intro⟩, step9977⟩, True.intro⟩, True.intro⟩, step9978⟩, step9979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4544 : Forces 15 137 11 [1,3,0,6,0,0,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5195ca41c9a2394834518828c2),(1,p 0xe9cc59754941c89e314824418820c2)] ?_
  decide +kernel

theorem step4545 : Forces 15 137 11 [1,3,0,6,0,0,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cb51754a41c99e39482c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step2224 : Forces 15 137 10 [1,3,0,6,0,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4539⟩, True.intro⟩, step4540⟩, step4541⟩, True.intro⟩, step4542⟩, step4543⟩, True.intro⟩, step4544⟩, step4545⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
