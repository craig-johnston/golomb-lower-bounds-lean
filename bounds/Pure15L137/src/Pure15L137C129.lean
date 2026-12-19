import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5218 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5219 : Forces 15 137 11 [1,3,10,0,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step11849 : Forces 15 137 12 [1,3,0,10,0,6,0,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step11850 : Forces 15 137 12 [1,3,11,10,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11851 : Forces 15 137 12 [1,3,0,10,11,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(467,p 0x74e5a8eaea94730939441c83c618830c2),(94,p 0x74e5a8caea92730839439c834618830c2),(187,p 0x74e5a8caea92730839439c834518828c2),(93,p 0x74e5a8baa990730739439c834518828c2)] ?_
  decide +kernel

theorem step21923 : Forces 15 137 13 [1,3,0,10,0,6,11,0,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21924 : Forces 15 137 13 [1,3,12,10,0,6,11,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21925 : Forces 15 137 13 [1,3,0,10,12,6,11,0,0,9,0,8,5,2] [] Required := by
  refine priced 10005 [(435,p 0x3a72d4757290714830941442083c618830c2),(217,p 0x1d396a32b948389418420a34518828c2),(218,p 0x1d396a2ea948389418420a34518828c2)] ?_
  decide +kernel

theorem step21926 : Forces 15 137 13 [1,3,0,10,0,6,11,12,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36462 : Forces 15 137 15 [1,3,0,10,0,6,11,0,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36463 : Forces 15 137 15 [1,3,14,10,0,6,11,0,12,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step36464 : Forces 15 137 15 [1,3,0,10,14,6,11,0,12,9,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40954 : Forces 15 137 17 [1,3,0,10,0,6,11,14,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40955 : Forces 15 137 17 [1,3,16,10,0,6,11,14,12,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step40956 : Forces 15 137 17 [1,3,0,10,16,6,11,14,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step40957 : Forces 15 137 17 [1,3,0,10,0,6,11,14,12,9,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39165 : Forces 15 137 16 [1,3,0,10,0,6,11,14,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40955⟩, True.intro⟩, step40956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36465 : Forces 15 137 15 [1,3,0,10,0,6,11,14,12,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39165
  decide +kernel

theorem step36466 : Forces 15 137 15 [1,3,0,10,0,6,11,0,12,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31083 : Forces 15 137 14 [1,3,0,10,0,6,11,0,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36463⟩, True.intro⟩, step36464⟩, True.intro⟩, True.intro⟩, step36465⟩, True.intro⟩, True.intro⟩, step36466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21927 : Forces 15 137 13 [1,3,0,10,0,6,11,0,12,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31083
  decide +kernel

theorem step21928 : Forces 15 137 13 [1,3,0,10,0,6,11,0,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11852 : Forces 15 137 12 [1,3,0,10,0,6,11,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21924⟩, True.intro⟩, step21925⟩, True.intro⟩, True.intro⟩, step21926⟩, step21927⟩, True.intro⟩, step21928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21929 : Forces 15 137 13 [1,3,0,10,0,6,0,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21930 : Forces 15 137 13 [1,3,12,10,0,6,0,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21931 : Forces 15 137 13 [1,3,0,10,12,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(614,p 0x3a72d46cb4a0a94730939441c834618830c2),(175,p 0x3a72d464b4a0992730839439c834618830c2),(88,p 0x1d356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step21932 : Forces 15 137 13 [1,3,0,10,0,6,12,11,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36467 : Forces 15 137 15 [1,3,0,10,0,6,0,11,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36468 : Forces 15 137 15 [1,3,14,10,0,6,0,11,12,9,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36469 : Forces 15 137 15 [1,3,0,10,14,6,0,11,12,9,0,8,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(277,p 0xe9cb50c5a4a92730839439c834618830c2)] ?_
  decide +kernel

theorem step40958 : Forces 15 137 17 [1,3,0,10,0,6,14,11,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40959 : Forces 15 137 17 [1,3,16,10,0,6,14,11,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step40960 : Forces 15 137 17 [1,3,0,10,16,6,14,11,12,9,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step40961 : Forces 15 137 17 [1,3,0,10,0,6,14,11,12,9,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39166 : Forces 15 137 16 [1,3,0,10,0,6,14,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40959⟩, True.intro⟩, step40960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36470 : Forces 15 137 15 [1,3,0,10,0,6,14,11,12,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39166
  decide +kernel

theorem step36471 : Forces 15 137 15 [1,3,0,10,0,6,0,11,12,9,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step31084 : Forces 15 137 14 [1,3,0,10,0,6,0,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36468⟩, True.intro⟩, step36469⟩, True.intro⟩, step36470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21933 : Forces 15 137 13 [1,3,0,10,0,6,0,11,12,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31084
  decide +kernel

theorem step21934 : Forces 15 137 13 [1,3,0,10,0,6,0,11,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11853 : Forces 15 137 12 [1,3,0,10,0,6,0,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21930⟩, True.intro⟩, step21931⟩, True.intro⟩, step21932⟩, True.intro⟩, step21933⟩, True.intro⟩, step21934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21935 : Forces 15 137 13 [1,3,0,10,0,6,0,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21936 : Forces 15 137 13 [1,3,12,10,0,6,0,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21937 : Forces 15 137 13 [1,3,0,10,12,6,0,0,11,9,0,8,5,2] [] Required := by
  refine priced 9997 [(625,p 0x3a72d439692ea94730939441c834618830c2),(156,p 0x3a72d435692aa92730839439c834618830c2),(156,p 0xb5ac89e39cc24318818c2)] ?_
  decide +kernel

theorem step36472 : Forces 15 137 15 [1,3,0,10,0,6,12,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36473 : Forces 15 137 15 [1,3,14,10,0,6,12,0,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36474 : Forces 15 137 15 [1,3,0,10,14,6,12,0,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step40962 : Forces 15 137 17 [1,3,0,10,0,6,12,14,11,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40963 : Forces 15 137 17 [1,3,16,10,0,6,12,14,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step40964 : Forces 15 137 17 [1,3,0,10,16,6,12,14,11,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step40965 : Forces 15 137 17 [1,3,0,10,0,6,12,14,11,9,16,8,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step39167 : Forces 15 137 16 [1,3,0,10,0,6,12,14,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40963⟩, True.intro⟩, step40964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36475 : Forces 15 137 15 [1,3,0,10,0,6,12,14,11,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39167
  decide +kernel

theorem step36476 : Forces 15 137 15 [1,3,0,10,0,6,12,0,11,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31085 : Forces 15 137 14 [1,3,0,10,0,6,12,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36473⟩, True.intro⟩, step36474⟩, True.intro⟩, True.intro⟩, step36475⟩, True.intro⟩, True.intro⟩, step36476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21938 : Forces 15 137 13 [1,3,0,10,0,6,12,0,11,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31085
  decide +kernel

theorem step36477 : Forces 15 137 15 [1,3,0,10,0,6,0,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36478 : Forces 15 137 15 [1,3,14,10,0,6,0,12,11,9,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36479 : Forces 15 137 15 [1,3,0,10,14,6,0,12,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36480 : Forces 15 137 15 [1,3,0,10,0,6,14,12,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36481 : Forces 15 137 15 [1,3,0,10,0,6,0,12,11,9,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step31086 : Forces 15 137 14 [1,3,0,10,0,6,0,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36478⟩, True.intro⟩, step36479⟩, True.intro⟩, step36480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21939 : Forces 15 137 13 [1,3,0,10,0,6,0,12,11,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31086
  decide +kernel

theorem step21940 : Forces 15 137 13 [1,3,0,10,0,6,0,0,11,9,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step11854 : Forces 15 137 12 [1,3,0,10,0,6,0,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21936⟩, True.intro⟩, step21937⟩, True.intro⟩, step21938⟩, step21939⟩, True.intro⟩, True.intro⟩, step21940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11855 : Forces 15 137 12 [1,3,0,10,0,6,0,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step5220 : Forces 15 137 11 [1,3,0,10,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step11849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11850⟩, True.intro⟩, step11851⟩, True.intro⟩, step11852⟩, step11853⟩, step11854⟩, True.intro⟩, step11855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11856 : Forces 15 137 12 [1,3,0,0,10,6,0,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step11857 : Forces 15 137 12 [1,3,11,0,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11858 : Forces 15 137 12 [1,3,0,11,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(467,p 0x74e5a8eaea94730939441c83c618830c2),(94,p 0x74e5a8caea92730839439c834618830c2),(187,p 0x74e5a8caea92730839439c834518828c2),(93,p 0x74e5a8baa990730739439c834518828c2)] ?_
  decide +kernel

theorem step11859 : Forces 15 137 12 [1,3,0,0,10,6,11,0,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b59321081218c6)] ?_
  decide +kernel

theorem step21941 : Forces 15 137 13 [1,3,0,0,10,6,0,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21942 : Forces 15 137 13 [1,3,12,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21943 : Forces 15 137 13 [1,3,0,12,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(614,p 0x3a72d46cb4a0a94730939441c834618830c2),(175,p 0x3a72d464b4a0992730839439c834618830c2),(88,p 0x1d356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step21944 : Forces 15 137 13 [1,3,0,0,10,6,12,11,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad625291218c6)] ?_
  decide +kernel

theorem step21945 : Forces 15 137 13 [1,3,0,0,10,6,0,11,12,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21946 : Forces 15 137 13 [1,3,0,0,10,6,0,11,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11860 : Forces 15 137 12 [1,3,0,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21942⟩, step21943⟩, True.intro⟩, True.intro⟩, step21944⟩, True.intro⟩, step21945⟩, True.intro⟩, step21946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11861 : Forces 15 137 12 [1,3,0,0,10,6,0,0,11,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step11862 : Forces 15 137 12 [1,3,0,0,10,6,0,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e610728f34518828c2),(2,p 0x1755320e60e728d24418820c2),(2,p 0xaa688e73091c318818c2)] ?_
  decide +kernel

theorem step5221 : Forces 15 137 11 [1,3,0,0,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step11856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11857⟩, step11858⟩, True.intro⟩, True.intro⟩, step11859⟩, step11860⟩, step11861⟩, True.intro⟩, step11862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11863 : Forces 15 137 12 [1,3,0,0,0,6,10,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11864 : Forces 15 137 12 [1,3,11,0,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21947 : Forces 15 137 13 [1,3,0,11,0,6,10,0,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21948 : Forces 15 137 13 [1,3,12,11,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21949 : Forces 15 137 13 [1,3,0,11,12,6,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 10005 [(435,p 0x3a72d4757290714830941442083c618830c2),(217,p 0x1d396a32b948389418420a34518828c2),(218,p 0x1d396a2ea948389418420a34518828c2)] ?_
  decide +kernel

theorem step21950 : Forces 15 137 13 [1,3,0,11,0,6,10,12,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36482 : Forces 15 137 15 [1,3,0,11,0,6,10,0,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36483 : Forces 15 137 15 [1,3,14,11,0,6,10,0,12,9,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a5ad42d692a4a0e21061e3148),(953,p 0xe96b51325071e3148),(476,p 0x5ad64c841c314a),(1905,p 0x16b588420294a)] ?_
  decide +kernel

theorem step36484 : Forces 15 137 15 [1,3,0,11,14,6,10,0,12,9,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step42194 : Forces 15 137 18 [1,3,0,11,0,6,10,14,12,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step42195 : Forces 15 137 18 [1,3,17,11,0,6,10,14,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42473 : Forces 15 137 19 [1,3,0,11,17,6,10,14,12,9,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42474 : Forces 15 137 19 [1,3,18,11,17,6,10,14,12,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42475 : Forces 15 137 19 [1,3,0,11,17,6,10,14,12,9,18,8,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step42196 : Forces 15 137 18 [1,3,0,11,17,6,10,14,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42197 : Forces 15 137 18 [1,3,0,11,0,6,10,14,12,9,17,8,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step40966 : Forces 15 137 17 [1,3,0,11,0,6,10,14,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42195⟩, True.intro⟩, step42196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39168 : Forces 15 137 16 [1,3,0,11,0,6,10,14,12,9,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step40966
  decide +kernel

theorem step36485 : Forces 15 137 15 [1,3,0,11,0,6,10,14,12,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39168
  decide +kernel

theorem step36486 : Forces 15 137 15 [1,3,0,11,0,6,10,0,12,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31087 : Forces 15 137 14 [1,3,0,11,0,6,10,0,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36483⟩, True.intro⟩, step36484⟩, True.intro⟩, True.intro⟩, step36485⟩, True.intro⟩, True.intro⟩, step36486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21951 : Forces 15 137 13 [1,3,0,11,0,6,10,0,12,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31087
  decide +kernel

theorem step21952 : Forces 15 137 13 [1,3,0,11,0,6,10,0,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11865 : Forces 15 137 12 [1,3,0,11,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21948⟩, True.intro⟩, step21949⟩, True.intro⟩, True.intro⟩, step21950⟩, step21951⟩, True.intro⟩, step21952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11866 : Forces 15 137 12 [1,3,0,0,11,6,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b59321081218c6)] ?_
  decide +kernel

theorem step11867 : Forces 15 137 12 [1,3,0,0,0,6,10,11,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(513,p 0x74e5a8b94940a49c4a4c44f24418820c2),(769,p 0x3a62d454a4a04a4e3cd24418820c2),(128,p 0x2d6b2a4a503491c318818c2),(641,p 0xb5ac4a523491c318818c2),(1026,p 0x2529162108)] ?_
  decide +kernel

theorem step21953 : Forces 15 137 13 [1,3,0,0,0,6,10,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step21954 : Forces 15 137 13 [1,3,12,0,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36487 : Forces 15 137 15 [1,3,0,12,0,6,10,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36488 : Forces 15 137 15 [1,3,14,12,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a5ad42d692a4a0e21061e3148),(953,p 0xe96b51325071e3148),(476,p 0x5ad64c841c314a),(1905,p 0x16b588420294a)] ?_
  decide +kernel

theorem step36489 : Forces 15 137 15 [1,3,0,12,14,6,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step42198 : Forces 15 137 18 [1,3,0,12,0,6,10,14,11,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step42199 : Forces 15 137 18 [1,3,17,12,0,6,10,14,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42200 : Forces 15 137 18 [1,3,0,12,17,6,10,14,11,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 35 ?_
  decide +kernel

theorem step42201 : Forces 15 137 18 [1,3,0,12,0,6,10,14,11,9,17,8,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step40967 : Forces 15 137 17 [1,3,0,12,0,6,10,14,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42199⟩, True.intro⟩, step42200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39169 : Forces 15 137 16 [1,3,0,12,0,6,10,14,11,9,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step40967
  decide +kernel

theorem step36490 : Forces 15 137 15 [1,3,0,12,0,6,10,14,11,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39169
  decide +kernel

theorem step36491 : Forces 15 137 15 [1,3,0,12,0,6,10,0,11,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31088 : Forces 15 137 14 [1,3,0,12,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36488⟩, True.intro⟩, step36489⟩, True.intro⟩, True.intro⟩, step36490⟩, True.intro⟩, True.intro⟩, step36491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21955 : Forces 15 137 13 [1,3,0,12,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31088
  decide +kernel

theorem step21956 : Forces 15 137 13 [1,3,0,0,12,6,10,0,11,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step21957 : Forces 15 137 13 [1,3,0,0,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21958 : Forces 15 137 13 [1,3,0,0,0,6,10,0,11,9,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step11868 : Forces 15 137 12 [1,3,0,0,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21954⟩, step21955⟩, step21956⟩, True.intro⟩, True.intro⟩, step21957⟩, True.intro⟩, True.intro⟩, step21958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11869 : Forces 15 137 12 [1,3,0,0,0,6,10,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5222 : Forces 15 137 11 [1,3,0,0,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step11863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11864⟩, step11865⟩, step11866⟩, True.intro⟩, True.intro⟩, step11867⟩, step11868⟩, True.intro⟩, step11869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11870 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11871 : Forces 15 137 12 [1,3,11,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21959 : Forces 15 137 13 [1,3,0,11,0,6,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21960 : Forces 15 137 13 [1,3,12,11,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21961 : Forces 15 137 13 [1,3,0,11,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(614,p 0x3a72d46cb4a0a94730939441c834618830c2),(175,p 0x3a72d464b4a0992730839439c834618830c2),(88,p 0x1d356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step21962 : Forces 15 137 13 [1,3,0,11,0,6,12,10,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36492 : Forces 15 137 15 [1,3,0,11,0,6,0,10,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36493 : Forces 15 137 15 [1,3,14,11,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36494 : Forces 15 137 15 [1,3,0,11,14,6,0,10,12,9,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step40968 : Forces 15 137 17 [1,3,0,11,0,6,14,10,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40969 : Forces 15 137 17 [1,3,16,11,0,6,14,10,12,9,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step40970 : Forces 15 137 17 [1,3,0,11,16,6,14,10,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step40971 : Forces 15 137 17 [1,3,0,11,0,6,14,10,12,9,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39170 : Forces 15 137 16 [1,3,0,11,0,6,14,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40969⟩, True.intro⟩, step40970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36495 : Forces 15 137 15 [1,3,0,11,0,6,14,10,12,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39170
  decide +kernel

theorem step36496 : Forces 15 137 15 [1,3,0,11,0,6,0,10,12,9,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step31089 : Forces 15 137 14 [1,3,0,11,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36493⟩, True.intro⟩, step36494⟩, True.intro⟩, step36495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21963 : Forces 15 137 13 [1,3,0,11,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31089
  decide +kernel

theorem step21964 : Forces 15 137 13 [1,3,0,11,0,6,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11872 : Forces 15 137 12 [1,3,0,11,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21960⟩, True.intro⟩, step21961⟩, True.intro⟩, step21962⟩, True.intro⟩, step21963⟩, True.intro⟩, step21964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21965 : Forces 15 137 13 [1,3,0,0,11,6,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21966 : Forces 15 137 13 [1,3,12,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21967 : Forces 15 137 13 [1,3,0,12,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(614,p 0x3a72d46cb4a0a94730939441c834618830c2),(175,p 0x3a72d464b4a0992730839439c834618830c2),(88,p 0x1d356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step36497 : Forces 15 137 15 [1,3,0,0,11,6,12,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36498 : Forces 15 137 15 [1,3,14,0,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36499 : Forces 15 137 15 [1,3,0,14,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step36500 : Forces 15 137 15 [1,3,0,0,11,6,12,10,14,9,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41134618830c2),(666,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step36501 : Forces 15 137 15 [1,3,0,0,11,6,12,10,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step31090 : Forces 15 137 14 [1,3,0,0,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36498⟩, step36499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36500⟩, True.intro⟩, step36501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21968 : Forces 15 137 13 [1,3,0,0,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31090
  decide +kernel

theorem step21969 : Forces 15 137 13 [1,3,0,0,11,6,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21970 : Forces 15 137 13 [1,3,0,0,11,6,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11873 : Forces 15 137 12 [1,3,0,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21966⟩, step21967⟩, True.intro⟩, True.intro⟩, step21968⟩, True.intro⟩, step21969⟩, True.intro⟩, step21970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21971 : Forces 15 137 13 [1,3,0,0,0,6,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21972 : Forces 15 137 13 [1,3,12,0,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21973 : Forces 15 137 13 [1,3,0,12,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36502 : Forces 15 137 15 [1,3,0,0,12,6,11,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36503 : Forces 15 137 15 [1,3,14,0,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step40972 : Forces 15 137 17 [1,3,0,14,12,6,11,10,0,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step40973 : Forces 15 137 17 [1,3,16,14,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a62d454a4a04a4e),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step40974 : Forces 15 137 17 [1,3,0,14,12,6,11,10,16,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step40975 : Forces 15 137 17 [1,3,0,14,12,6,11,10,0,9,16,8,5,2] [] Required := by
  refine collision 4 7 10 13 29 ?_
  decide +kernel

theorem step39171 : Forces 15 137 16 [1,3,0,14,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40974⟩, True.intro⟩, step40975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36504 : Forces 15 137 15 [1,3,0,14,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39171
  decide +kernel

theorem step36505 : Forces 15 137 15 [1,3,0,0,12,6,11,10,14,9,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xc96b50b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step36506 : Forces 15 137 15 [1,3,0,0,12,6,11,10,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step31091 : Forces 15 137 14 [1,3,0,0,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36503⟩, step36504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36505⟩, True.intro⟩, step36506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21974 : Forces 15 137 13 [1,3,0,0,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31091
  decide +kernel

theorem step21975 : Forces 15 137 13 [1,3,0,0,0,6,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step21976 : Forces 15 137 13 [1,3,0,0,0,6,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 5 8 10 14 27 ?_
  decide +kernel

theorem step11874 : Forces 15 137 12 [1,3,0,0,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21972⟩, step21973⟩, step21974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21975⟩, True.intro⟩, step21976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21977 : Forces 15 137 13 [1,3,0,0,0,6,0,10,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21978 : Forces 15 137 13 [1,3,12,0,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36507 : Forces 15 137 15 [1,3,0,12,0,6,0,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36508 : Forces 15 137 15 [1,3,14,12,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step36509 : Forces 15 137 15 [1,3,0,12,14,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36510 : Forces 15 137 15 [1,3,0,12,0,6,14,10,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36511 : Forces 15 137 15 [1,3,0,12,0,6,0,10,11,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31092 : Forces 15 137 14 [1,3,0,12,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36508⟩, True.intro⟩, step36509⟩, True.intro⟩, step36510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21979 : Forces 15 137 13 [1,3,0,12,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31092
  decide +kernel

theorem step21980 : Forces 15 137 13 [1,3,0,0,12,6,0,10,11,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21981 : Forces 15 137 13 [1,3,0,0,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21982 : Forces 15 137 13 [1,3,0,0,0,6,0,10,11,9,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step11875 : Forces 15 137 12 [1,3,0,0,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21978⟩, step21979⟩, step21980⟩, True.intro⟩, step21981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11876 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5223 : Forces 15 137 11 [1,3,0,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step11870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11871⟩, step11872⟩, step11873⟩, True.intro⟩, step11874⟩, True.intro⟩, step11875⟩, True.intro⟩, step11876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
