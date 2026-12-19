import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53405 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53406 : Forces 17 181 13 [1,3,12,0,0,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad644739c2108)] ?_
  decide +kernel

theorem step53407 : Forces 17 181 13 [1,3,0,12,0,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x85d64c5a85ad255320e61e314824418820c2),(834,p 0x85d64c5a85ad25511ce61e314824418820c2),(1666,p 0x325ad644739c294a)] ?_
  decide +kernel

theorem step89954 : Forces 17 181 15 [1,3,0,0,12,10,0,0,9,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e612728f34618830c2),(4,p 0x86184d5a862d25d728e610728f34618830c2),(12,p 0x86174d5a862d25d524e610728f34518828c2),(8,p 0x85b64c5a85ad255320e60e728b24418820c2),(4,p 0x1b6592d6a2288e73091c318818c2),(2,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89955 : Forces 17 181 15 [1,3,14,0,12,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112790 : Forces 17 181 16 [1,3,0,14,12,10,0,0,9,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad4316932b94730939439c834618830c2),(4,p 0x430c26ad431692eb94730839439c834618830c2),(12,p 0x430ba6ad431692ea92730839439c834518828c2),(8,p 0x216d9316a16b4954c839839ca24418820c2),(4,p 0x6d964b5a88a239cc1c318818c2),(2,p 0x6d92d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step112791 : Forces 17 181 16 [1,3,15,14,12,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c26ad4316932b94730939439c8),(4,p 0x430c26ad431692eb94730839439c8),(12,p 0x430ba6ad431692ea92730839439c8),(8,p 0x216d9316a16b4954c839839ca),(4,p 0x6d964b5a88a239cc),(2,p 0x6d92d6b2239ce)] ?_
  decide +kernel

theorem step112792 : Forces 17 181 16 [1,3,0,14,12,10,15,0,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x85d64c5a85ad254941c420c24418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step112793 : Forces 17 181 16 [1,3,0,14,12,10,0,15,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x85d64c5a85ad24c839839ca24418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step112794 : Forces 17 181 16 [1,3,0,14,12,10,0,0,9,8,15,0,0,6,5,2] [] Required := by
  refine priced 10004 [(145,p 0x2185062c8314398932b96730a39441c83c718838c2),(290,p 0x2185062c7314318932b94730939439c834618830c2),(435,p 0x85b318b18c51544739839ca24418820c2),(579,p 0x74c63099e39cc1c318818c2),(580,p 0x318c2239ce)] ?_
  decide +kernel

theorem step112795 : Forces 17 181 16 [1,3,0,14,12,10,0,0,9,8,0,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(834,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step112796 : Forces 17 181 16 [1,3,0,14,12,10,0,0,9,8,0,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89956 : Forces 17 181 15 [1,3,0,14,12,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112792⟩, step112793⟩, True.intro⟩, True.intro⟩, step112794⟩, step112795⟩, step112796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112797 : Forces 17 181 16 [1,3,0,0,12,10,14,0,9,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step112798 : Forces 17 181 16 [1,3,15,0,12,10,14,0,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884202108)] ?_
  decide +kernel

theorem step112799 : Forces 17 181 16 [1,3,0,15,12,10,14,0,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x85d64c5a85ad254941c420c24418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step112800 : Forces 17 181 16 [1,3,0,0,12,10,14,15,9,8,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step112801 : Forces 17 181 16 [1,3,0,0,12,10,14,0,9,8,15,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2185062c83143989325a0e2d061482913c718838c2),(1,p 0x2184d62c631431892e520e250610828f2c518828c2),(3,p 0x1d318c12840b1c318818c2)] ?_
  decide +kernel

theorem step142715 : Forces 17 181 17 [1,3,0,0,12,10,14,0,9,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step142716 : Forces 17 181 17 [1,3,16,0,12,10,14,0,9,8,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step175122 : Forces 17 181 19 [1,3,0,16,12,10,14,0,9,8,0,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step175123 : Forces 17 181 19 [1,3,18,16,12,10,14,0,9,8,0,15,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step175124 : Forces 17 181 19 [1,3,0,16,12,10,14,18,9,8,0,15,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x8506b0e9ab50c5a45ad034518828c2),(1,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step177422 : Forces 17 181 20 [1,3,0,16,12,10,14,0,9,8,18,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177423 : Forces 17 181 20 [1,3,19,16,12,10,14,0,9,8,18,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 50 ?_
  decide +kernel

theorem step177424 : Forces 17 181 20 [1,3,0,16,12,10,14,19,9,8,18,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 33 ?_
  decide +kernel

theorem step177425 : Forces 17 181 20 [1,3,0,16,12,10,14,0,9,8,18,15,19,6,5,2] [] Required := by
  refine collision 3 7 10 13 52 ?_
  decide +kernel

theorem step175125 : Forces 17 181 19 [1,3,0,16,12,10,14,0,9,8,18,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175126 : Forces 17 181 19 [1,3,0,16,12,10,14,0,9,8,0,15,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step165789 : Forces 17 181 18 [1,3,0,16,12,10,14,0,9,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175124⟩, True.intro⟩, True.intro⟩, step175125⟩, True.intro⟩, step175126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142717 : Forces 17 181 17 [1,3,0,16,12,10,14,0,9,8,0,15,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step165789
  decide +kernel

theorem step142718 : Forces 17 181 17 [1,3,0,0,12,10,14,16,9,8,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42835884e5a862d2316816b39134618830c2),(392,p 0x2141ac3662d4316916b40f2c518828c2),(392,p 0xe6b4b96b5091c318818c2),(197,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step142719 : Forces 17 181 17 [1,3,0,0,12,10,14,0,9,8,16,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142720 : Forces 17 181 17 [1,3,0,0,12,10,14,0,9,8,0,15,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step112802 : Forces 17 181 16 [1,3,0,0,12,10,14,0,9,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step142715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142716⟩, step142717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142718⟩, True.intro⟩, True.intro⟩, step142719⟩, True.intro⟩, step142720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112803 : Forces 17 181 16 [1,3,0,0,12,10,14,0,9,8,0,0,15,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10ba6ad431692e520e250610828f34518828c2),(1,p 0x195cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step89957 : Forces 17 181 15 [1,3,0,0,12,10,14,0,9,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112798⟩, step112799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112800⟩, True.intro⟩, True.intro⟩, step112801⟩, step112802⟩, step112803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89958 : Forces 17 181 15 [1,3,0,0,12,10,0,14,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 9997 [(333,p 0x430c272d4316918b41728e612728f34618830c2),(334,p 0x430b662d4316916b41524e610728f2c518828c2),(166,p 0x430b662d4316916b41524e610728d2c518828c2),(334,p 0x7595cb5a878e730b1c318818c2),(166,p 0x1b6572d6a0e73891c318818c2)] ?_
  decide +kernel

theorem step89959 : Forces 17 181 15 [1,3,0,0,12,10,0,0,9,8,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step112804 : Forces 17 181 16 [1,3,0,0,12,10,0,0,9,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step112805 : Forces 17 181 16 [1,3,15,0,12,10,0,0,9,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step142721 : Forces 17 181 17 [1,3,0,15,12,10,0,0,9,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step142722 : Forces 17 181 17 [1,3,16,15,12,10,0,0,9,8,0,14,0,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x2141ac426ad4316932b94730939439c8),(137,p 0x2141ac426ad431692eb94730839439c8),(409,p 0x2141ac3a6ad431692ea92730839439c8),(273,p 0x109ad619316a16b4954c839839ca),(136,p 0x6b5a64b5a88a239cc),(454,p 0x6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step175127 : Forces 17 181 19 [1,3,0,15,12,10,16,0,9,8,0,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step175128 : Forces 17 181 19 [1,3,18,15,12,10,16,0,9,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step175129 : Forces 17 181 19 [1,3,0,15,12,10,16,18,9,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step175130 : Forces 17 181 19 [1,3,0,15,12,10,16,0,9,8,18,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step175131 : Forces 17 181 19 [1,3,0,15,12,10,16,0,9,8,0,14,18,6,5,2] [] Required := by
  refine collision 4 7 11 14 38 ?_
  decide +kernel

theorem step165790 : Forces 17 181 18 [1,3,0,15,12,10,16,0,9,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175129⟩, True.intro⟩, True.intro⟩, step175130⟩, True.intro⟩, step175131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142723 : Forces 17 181 17 [1,3,0,15,12,10,16,0,9,8,0,14,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step165790
  decide +kernel

theorem step142724 : Forces 17 181 17 [1,3,0,15,12,10,0,16,9,8,0,14,0,6,5,2] [] Required := by
  refine priced 10007 [(313,p 0x10a0d621396a18b48c5a0a94730939439c834618830c2),(625,p 0x10a0d61b316a18b48b5a0a92730839439c834518828c2),(625,p 0x5ad6)] ?_
  decide +kernel

theorem step142725 : Forces 17 181 17 [1,3,0,15,12,10,0,0,9,8,16,14,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd61544739839ca24418820c2),(3333,p 0x2239ce)] ?_
  decide +kernel

theorem step142726 : Forces 17 181 17 [1,3,0,15,12,10,0,0,9,8,0,14,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112806 : Forces 17 181 16 [1,3,0,15,12,10,0,0,9,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142723⟩, step142724⟩, True.intro⟩, True.intro⟩, step142725⟩, True.intro⟩, step142726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142727 : Forces 17 181 17 [1,3,0,0,12,10,15,0,9,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step142728 : Forces 17 181 17 [1,3,16,0,12,10,15,0,9,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step175132 : Forces 17 181 19 [1,3,0,16,12,10,15,0,9,8,0,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step175133 : Forces 17 181 19 [1,3,18,16,12,10,15,0,9,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 37 ?_
  decide +kernel

theorem step175134 : Forces 17 181 19 [1,3,0,16,12,10,15,18,9,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step177426 : Forces 17 181 20 [1,3,0,16,12,10,15,0,9,8,18,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177427 : Forces 17 181 20 [1,3,19,16,12,10,15,0,9,8,18,14,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step177428 : Forces 17 181 20 [1,3,0,16,12,10,15,19,9,8,18,14,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step177429 : Forces 17 181 20 [1,3,0,16,12,10,15,0,9,8,18,14,19,6,5,2] [] Required := by
  refine collision 10 12 12 16 32 ?_
  decide +kernel

theorem step175135 : Forces 17 181 19 [1,3,0,16,12,10,15,0,9,8,18,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175136 : Forces 17 181 19 [1,3,0,16,12,10,15,0,9,8,0,14,18,6,5,2] [] Required := by
  refine collision 3 6 11 14 38 ?_
  decide +kernel

theorem step165791 : Forces 17 181 18 [1,3,0,16,12,10,15,0,9,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175134⟩, True.intro⟩, True.intro⟩, step175135⟩, True.intro⟩, step175136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142729 : Forces 17 181 17 [1,3,0,16,12,10,15,0,9,8,0,14,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step165791
  decide +kernel

theorem step142730 : Forces 17 181 17 [1,3,0,0,12,10,15,16,9,8,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step142731 : Forces 17 181 17 [1,3,0,0,12,10,15,0,9,8,16,14,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0d6106ac735435a9325a0e290612828f34618830c2),(3,p 0x35ad1084091c318818c2),(2,p 0x84202108),(2,p 0x2108)] ?_
  decide +kernel

theorem step142732 : Forces 17 181 17 [1,3,0,0,12,10,15,0,9,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step112807 : Forces 17 181 16 [1,3,0,0,12,10,15,0,9,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142728⟩, step142729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142730⟩, True.intro⟩, True.intro⟩, step142731⟩, True.intro⟩, step142732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142733 : Forces 17 181 17 [1,3,0,0,12,10,0,15,9,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step142734 : Forces 17 181 17 [1,3,16,0,12,10,0,15,9,8,0,14,0,6,5,2] [] Required := by
  refine priced 10004 [(179,p 0x10a0d621396a18b48c5a0a94730839478c41862083102),(892,p 0x8506b0c98b50b5a4990730739468841842082102),(358,p 0x35ad325ad43c73982108),(1964,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step175137 : Forces 17 181 19 [1,3,0,16,12,10,0,15,9,8,0,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step175138 : Forces 17 181 19 [1,3,18,16,12,10,0,15,9,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step175139 : Forces 17 181 19 [1,3,0,16,12,10,18,15,9,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 28 ?_
  decide +kernel

theorem step175140 : Forces 17 181 19 [1,3,0,16,12,10,0,15,9,8,18,14,0,6,5,2] [] Required := by
  refine collision 7 10 10 12 32 ?_
  decide +kernel

theorem step175141 : Forces 17 181 19 [1,3,0,16,12,10,0,15,9,8,0,14,18,6,5,2] [] Required := by
  refine collision 7 9 12 14 24 ?_
  decide +kernel

theorem step165792 : Forces 17 181 18 [1,3,0,16,12,10,0,15,9,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175140⟩, True.intro⟩, step175141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142735 : Forces 17 181 17 [1,3,0,16,12,10,0,15,9,8,0,14,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step165792
  decide +kernel

theorem step142736 : Forces 17 181 17 [1,3,0,0,12,10,16,15,9,8,0,14,0,6,5,2] [] Required := by
  refine priced 10004 [(230,p 0x42835884e5a86ad2316816b39134618830c2),(575,p 0x2141ac3662d4316916b40f2c518828c2),(689,p 0xe6b4b96b5091c318818c2),(345,p 0xb5ac2108)] ?_
  decide +kernel

theorem step142737 : Forces 17 181 17 [1,3,0,0,12,10,0,15,9,8,16,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step142738 : Forces 17 181 17 [1,3,0,0,12,10,0,15,9,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step112808 : Forces 17 181 16 [1,3,0,0,12,10,0,15,9,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142734⟩, step142735⟩, True.intro⟩, True.intro⟩, step142736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142737⟩, True.intro⟩, step142738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112809 : Forces 17 181 16 [1,3,0,0,12,10,0,0,9,8,15,14,0,6,5,2] [] Required := by
  refine priced 10004 [(222,p 0x2141ac20d58f6a86b5265728e612728f34618830c2),(445,p 0x10a0d6106ac6b5465728e612728f34618830c2),(666,p 0xd6b488e73891c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step112810 : Forces 17 181 16 [1,3,0,0,12,10,0,0,9,8,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89960 : Forces 17 181 15 [1,3,0,0,12,10,0,0,9,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112805⟩, step112806⟩, True.intro⟩, True.intro⟩, step112807⟩, step112808⟩, True.intro⟩, True.intro⟩, step112809⟩, True.intro⟩, step112810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89961 : Forces 17 181 15 [1,3,0,0,12,10,0,0,9,8,0,0,14,6,5,2] [] Required := by
  refine priced 9998 [(263,p 0x2184e5a862d25d728e612728f34618830c2),(526,p 0x2174d5a862d25d524e610728f34518828c2),(264,p 0xcae5ad42d692a88e730b1c318818c2),(263,p 0x64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step71623 : Forces 17 181 14 [1,3,0,0,12,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89955⟩, step89956⟩, True.intro⟩, True.intro⟩, step89957⟩, step89958⟩, True.intro⟩, True.intro⟩, step89959⟩, step89960⟩, step89961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53408 : Forces 17 181 13 [1,3,0,0,12,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71623
  decide +kernel

theorem step53409 : Forces 17 181 13 [1,3,0,0,0,10,12,0,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(190,p 0x8618505a872d264c41c5a0c5513c718838c2),(1048,p 0x85d64c5a85ad254941c420c3cd24418820c2),(286,p 0x6d95cb5a842102c91c318818c2),(190,p 0x192d6b162108),(476,p 0xc630294a),(191,p 0x294a)] ?_
  decide +kernel

theorem step53410 : Forces 17 181 13 [1,3,0,0,0,10,0,12,9,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(182,p 0x86184e5a862d231682e51cc4cf34618830c2),(182,p 0x86184d5a862d231682e51cc4cf34618830c2),(181,p 0x8616cc5a862d22d682a49cc44d2c518828c2),(546,p 0x42eb262d42d692641cc3cd24418820c2),(182,p 0x6d95cb5a839ce3491c318818c2),(182,p 0xc96b58739c59218c6)] ?_
  decide +kernel

theorem step53411 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,8,12,0,0,6,5,2] [] Required := by
  refine priced 9998 [(143,p 0x861418b20c50e624cae59cc5513c618830c2),(190,p 0x861418b20c50d624cae59cc4cf34618830c2),(429,p 0x42d98c58c628aa641cc3cd24418820c2),(333,p 0x42d98c58c628aa239cc3cd24418820c2),(95,p 0x1d64c62c99e39cc34b1c318818c2),(191,p 0x6cc63089e39cc3491c318818c2),(429,p 0x631844739c59218c6)] ?_
  decide +kernel

theorem step53412 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,8,0,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x8506b0c98b50c5a4aa641cc3cd24418820c2),(2,p 0x5ad644739c59218c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step53413 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,8,0,0,12,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x430a0b50c5a4cae51cc4cf34618830c2),(51,p 0x4309ab50c5a4bae51cc44f34618830c2),(100,p 0x42f98b50c5a4bae49cc44f34518828c2),(244,p 0x42e98b50c5a4baa49cc44f34518828c2),(99,p 0x42e98b50c5a4baa49cc44f2c518828c2),(300,p 0x3ac98b50b5a4aa641cc3cd24418820c2),(191,p 0x1964b5a89a239cc34b24318818c2),(4,p 0x1964b5a89a239cc34b1c318818c2),(4,p 0x1964b5a88a239cc34b1c318818c2),(144,p 0x1964b5a88a239cc3491c318818c2),(78,p 0x192d6b2239ce2c91c318818c2),(27,p 0x325ad644739c59218c6)] ?_
  decide +kernel

theorem step28813 : Forces 17 181 12 [1,3,0,0,0,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53406⟩, step53407⟩, step53408⟩, True.intro⟩, step53409⟩, step53410⟩, True.intro⟩, True.intro⟩, step53411⟩, step53412⟩, step53413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11967 : Forces 17 181 11 [1,3,0,0,0,10,0,0,9,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28813
  decide +kernel

end Pure17L181
