import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3579 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d92d282e51cc4cf34618830c2),(4,p 0xfbe7b166d92d282a49cc44f34518828c2),(4,p 0xfbe63165d729282641cc3cb24418820c2),(2,p 0x3e63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step7921 : Forces 16 158 12 [1,3,10,0,0,8,0,6,0,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ec96941728e62678c41862083102),(4,p 0x7df3d8b36c96941524e62278c41852082902),(4,p 0x7df318b2eb94941320e61e58841842082102),(2,p 0x1f318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step7922 : Forces 16 158 12 [1,3,10,11,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(313,p 0x3ef9ec59f64c4a0b94731320a40c51862883142),(220,p 0x3ef9ec59b5cb4a0a92731118a40c51852882942),(219,p 0x3ef9ec5995cb4a0a92731118a40a51852882942),(94,p 0x7df318b2ea94941320e61a2948),(157,p 0x7df318b2ea94941120e61a2948),(188,p 0x7cc630baa4a50447398314a)] ?_
  decide +kernel

theorem step7923 : Forces 16 158 12 [1,3,10,0,11,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(569,p 0x3ef9ec59f64b4a0b94730939478c41862083102),(244,p 0x3ef9ec5995cb4a0992730839468c41852082902),(163,p 0x7cc630aa64a504473982108),(162,p 0xf98c6154c94a039ce)] ?_
  decide +kernel

theorem step7924 : Forces 16 158 12 [1,3,10,0,0,8,11,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x3ef9ec59f64c4a05a4e2d262688e41872083902),(3,p 0x3ef9ec59f64b4a05a4e29262678c41862083102),(2,p 0x1f6cc62cbaa4a5025271a48841842082102),(8,p 0x3ec98c5974c94a06922106)] ?_
  decide +kernel

theorem step7925 : Forces 16 158 12 [1,3,10,0,0,8,0,6,11,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3ef9ec599314916a41524e62268c41852082902),(476,p 0x3ef9ec5992d4916a41524e62268a41852082902),(477,p 0x7d9318b2e52924473986922106),(476,p 0x5294)] ?_
  decide +kernel

theorem step7926 : Forces 16 158 12 [1,3,10,0,0,8,0,6,0,11,9,0,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0x3ef9ec58f628c98941728e62278c41862083102),(217,p 0x3ef9ec58f628c96941728e62278c41862083102),(218,p 0x1f6cc62ca94941120e61a58841842082102),(434,p 0x7cc63099294111ce61a2108)] ?_
  decide +kernel

theorem step7927 : Forces 16 158 12 [1,3,10,0,0,8,0,6,0,0,9,11,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x3e7b583dab3ec98941728e62278c41862083102),(537,p 0x3e7b583dab32b96941524e62268a41852082902),(108,p 0x3e7b583dab32b94941324e62268a41842082102),(107,p 0xf6b4ba64a504483986922106)] ?_
  decide +kernel

theorem step7928 : Forces 16 158 12 [1,3,10,0,0,8,0,6,0,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step3580 : Forces 16 158 11 [1,3,10,0,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step7921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7922⟩, step7923⟩, True.intro⟩, step7924⟩, True.intro⟩, step7925⟩, step7926⟩, True.intro⟩, step7927⟩, step7928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3581 : Forces 16 158 11 [1,3,0,10,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(317,p 0x7df3d8b3ec96941728e622414834618830c2),(477,p 0x7df3d8b32b96941524e62231482c518828c2),(158,p 0x7df358b32b94941320e61a314824418820c2),(159,p 0x7db318b2eb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step3582 : Forces 16 158 11 [1,3,0,0,10,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x7df3d8b3ec96941728e612728f34618830c2),(277,p 0x7df3d8b32b96941324e610728d2c518828c2),(278,p 0x3e631855325281073891c318818c2)] ?_
  decide +kernel

theorem step3583 : Forces 16 158 11 [1,3,0,0,0,8,10,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x7df3d8b3ec98940b49c5a4c4d13c618830c2),(2,p 0x7df398b32b94940949c4a4c44d24418820c2),(3,p 0x1f64c62cba64a5034924318818c2)] ?_
  decide +kernel

theorem step3584 : Forces 16 158 11 [1,3,0,0,0,8,0,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(296,p 0x7df3d8b3e629231482e51cc4cf34618830c2),(593,p 0x7df3d8b325a922d482a49cc44d2c518828c2),(148,p 0x7db318b2e5a9229482641cc34b24418820c2),(74,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step3585 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine priced 10003 [(108,p 0x7df3d8b1ec51931282e51cc4d134618830c2),(216,p 0x7df3d8b1ec51931282e51cc44f34618830c2),(379,p 0x7df3d8b1ec5192d282e51cc44f34618830c2),(54,p 0x3ed98c59729282241cc34b24418820c2),(108,p 0xf98c61525282239cc34924318818c2),(270,p 0xf98c61325282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step3586 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,0,9,10,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x7cf6b07b567d931282e51cc44f34518828c2),(7,p 0x7cf6b07b566d92d282a49cc44f34518828c2),(1,p 0x7cf6b07b566592d282a49cc44d2c418820c2),(1,p 0x7cf6b07b5665729282649cc44b24418820c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step7929 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step7930 : Forces 16 158 12 [1,3,11,0,0,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7931 : Forces 16 158 12 [1,3,0,11,0,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(370,p 0x1f3d8b3ec96941728e622414834618830c2),(371,p 0x1f3d8b32b96941524e62231482c518828c2),(370,p 0x1f318b2eb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step7932 : Forces 16 158 12 [1,3,0,0,11,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(513,p 0x1f3d8b3ec98941728e612729134618830c2),(256,p 0x1f3d8b32b96941324e610728d2c518828c2),(128,p 0x18c6154c94a088e73091c318818c2),(129,p 0x631855325280e73891c318818c2),(256,p 0x18c61525290e73891c318818c2)] ?_
  decide +kernel

theorem step7933 : Forces 16 158 12 [1,3,0,0,0,8,11,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step7934 : Forces 16 158 12 [1,3,0,0,0,8,0,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step13575 : Forces 16 158 13 [1,3,0,0,0,8,0,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5192d282e51cc4cf34618830c2),(4,p 0x1f3d8b1ac5192d282a49cc44f34518828c2),(4,p 0xf98c59729282641cc3cb24418820c2),(2,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step13576 : Forces 16 158 13 [1,3,12,0,0,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step13577 : Forces 16 158 13 [1,3,0,12,0,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine priced 9999 [(426,p 0xf9ec58f628c96941728e622414834618830c2),(212,p 0xf9ec58f628c96941728e622394834618830c2),(107,p 0xf9cc58c628b96941320e61a314824418820c2),(248,p 0x6cc62cb94941320e61a294824418820c2),(35,p 0x6cc62ca92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step13578 : Forces 16 158 13 [1,3,0,0,12,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step13579 : Forces 16 158 13 [1,3,0,0,0,8,12,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step13580 : Forces 16 158 13 [1,3,0,0,0,8,0,6,12,11,9,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(3,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step13581 : Forces 16 158 13 [1,3,0,0,0,8,0,6,0,11,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x192d282e51cc4cf34618830c2),(4,p 0x192d282a49cc44f34518828c2),(4,p 0x1729282641cc3cb24418820c2),(2,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step7935 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step13575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13576⟩, step13577⟩, step13578⟩, True.intro⟩, step13579⟩, True.intro⟩, step13580⟩, True.intro⟩, True.intro⟩, step13581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7936 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,0,9,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d92d282e51cc4cf34618830c2),(4,p 0x6d92d282a49cc44f34518828c2),(4,p 0x5d729282641cc3cb24418820c2),(2,p 0x5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step3587 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step7929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7930⟩, step7931⟩, step7932⟩, True.intro⟩, step7933⟩, True.intro⟩, step7934⟩, step7935⟩, True.intro⟩, step7936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1456 : Forces 16 158 10 [1,3,0,0,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step3579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3580⟩, step3581⟩, step3582⟩, True.intro⟩, step3583⟩, True.intro⟩, step3584⟩, step3585⟩, True.intro⟩, step3586⟩, step3587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1457 : Forces 16 158 10 [1,3,0,0,0,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0xf9ed61f7d931282a51cc4cf34618830c2),(371,p 0xf9ed61f6572d282a49cc44d2c518828c2),(370,p 0xf9ed61965529282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step3588 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7d92d282e51cc4cf34618830c2),(4,p 0x7df6d92d282a49cc44f34518828c2),(4,p 0x7d95d729282641cc3cb24418820c2),(2,p 0x6575494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step3589 : Forces 16 158 11 [1,3,10,0,0,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step3590 : Forces 16 158 11 [1,3,0,10,0,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(104,p 0x3efbec96941728e626414834618830c2),(259,p 0x3efbec96941728e622414834618830c2),(103,p 0x3efb6c96941728e622414834618830c2),(18,p 0x3efb2b96941524e622394834618830c2),(86,p 0x3efb2b96941524e62239482c518828c2),(466,p 0x3edaeb94941320e61a314824418820c2),(52,p 0x3ecaeb94941320e61a314824418820c2),(52,p 0x36caeb94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step3591 : Forces 16 158 11 [1,3,0,0,10,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(157,p 0x3efbed98941728e612729134618830c2),(473,p 0x3efbec96941528e612729134618830c2),(79,p 0x3efb2b96941324e610728d2c418820c2),(157,p 0x1b5d55494a088e73091c318818c2),(40,p 0x195d54c94a088e73091c318818c2),(354,p 0x65755325280e73891c318818c2),(79,p 0x195d525290e73891c318818c2)] ?_
  decide +kernel

theorem step3592 : Forces 16 158 11 [1,3,0,0,0,8,10,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step3593 : Forces 16 158 11 [1,3,0,0,0,8,0,6,10,0,0,0,9,5,2] [] Required := by
  refine collision 7 9 12 15 16 ?_
  decide +kernel

theorem step7937 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,10,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step7938 : Forces 16 158 12 [1,3,11,0,0,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7939 : Forces 16 158 12 [1,3,0,11,0,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622414834618830c2),(555,p 0x1f64b5a8b94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step7940 : Forces 16 158 12 [1,3,0,0,11,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine priced 42 [(1,p 0x1f7cf5a8c96941528e612729134618830c2),(2,p 0x1f7cf5a8c96941528e612728f34618830c2),(1,p 0xdae5ad45494a088e73091c318818c2),(1,p 0xc96b59525281073891c318818c2)] ?_
  decide +kernel

theorem step7941 : Forces 16 158 12 [1,3,0,0,0,8,11,6,0,10,0,0,9,5,2] [] Required := by
  refine priced 9998 [(82,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(193,p 0x1f7cf5a8c96940a49c524c45134518828c2),(82,p 0x1f7cf5a8b96940a49c524c45134518828c2),(522,p 0x1f6cc5a8b94940949c4a4c44d24418820c2),(247,p 0xfb25ad454a4a04a4e3cd24418820c2),(550,p 0x6572d6a264a503491c318818c2),(384,p 0xb5ac2108)] ?_
  decide +kernel

theorem step7942 : Forces 16 158 12 [1,3,0,0,0,8,0,6,11,10,0,0,9,5,2] [] Required := by
  refine priced 9999 [(424,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(364,p 0xfb25ad42d692641cc3cd24418820c2),(242,p 0xfb25ad42d692641cc34d24418820c2),(122,p 0x6d72d6a2239cc3491c318818c2),(60,p 0x1b5cb5a839ce3491c318818c2),(182,p 0x195cb5a839ce3491c318818c2),(61,p 0x64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step13582 : Forces 16 158 13 [1,3,0,0,0,8,0,6,0,10,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5192d282e51cc4cf34618830c2),(4,p 0x1f3d8b1ac5192d282a49cc44f34518828c2),(4,p 0xf98c59729282641cc3cb24418820c2),(2,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step13583 : Forces 16 158 13 [1,3,12,0,0,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13584 : Forces 16 158 13 [1,3,0,12,0,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ec58f628c96941728e622414834618830c2),(555,p 0x7cc62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step13585 : Forces 16 158 13 [1,3,0,0,12,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f628c96941728e612728f34618830c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step13586 : Forces 16 158 13 [1,3,0,0,0,8,12,6,0,10,11,0,9,5,2] [] Required := by
  refine priced 10000 [(339,p 0xf9ec58f628c98940b49c5a4c4d134618830c2),(339,p 0xf9ec58f628c96940b49c524c45134518828c2),(847,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step13587 : Forces 16 158 13 [1,3,0,0,0,8,0,6,12,10,11,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(3,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step13588 : Forces 16 158 13 [1,3,0,0,0,8,0,6,0,10,11,12,9,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step7943 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step13582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13583⟩, step13584⟩, step13585⟩, True.intro⟩, step13586⟩, True.intro⟩, step13587⟩, True.intro⟩, True.intro⟩, step13588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7944 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,10,0,11,9,5,2] [] Required := by
  refine priced 10004 [(443,p 0xf9eb51931282a51cc4d134618830c2),(124,p 0xf9ab51729282a49cc44d24418820c2),(83,p 0xd98b51529282241cc3cd24418820c2),(42,p 0xd98b51529282241cc3cb24418820c2),(138,p 0xd98b51529282241cc34b24418820c2),(83,p 0xc96b51529282241cc34b24418820c2),(124,p 0xc96b51529282241cc34b24318818c2),(249,p 0xb96b51529282239cc34b24318818c2),(125,p 0xb96b51525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3594 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7938⟩, step7939⟩, step7940⟩, True.intro⟩, step7941⟩, True.intro⟩, step7942⟩, True.intro⟩, step7943⟩, step7944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7945 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step7946 : Forces 16 158 12 [1,3,11,0,0,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7947 : Forces 16 158 12 [1,3,0,11,0,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(370,p 0x1f3d8b3ec96941728e622414834618830c2),(371,p 0x1f3d8b32b96941524e62231482c518828c2),(370,p 0x1f318b2eb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step7948 : Forces 16 158 12 [1,3,0,0,11,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(513,p 0x1f3d8b3ec98941728e612729134618830c2),(256,p 0x1f3d8b32b96941324e610728d2c518828c2),(128,p 0x18c6154c94a088e73091c318818c2),(129,p 0x631855325280e73891c318818c2),(256,p 0x18c61525290e73891c318818c2)] ?_
  decide +kernel

theorem step7949 : Forces 16 158 12 [1,3,0,0,0,8,11,6,0,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(345,p 0x1f3d8b3ec96940b49c524c4d134618830c2),(460,p 0x1f3d8b32b94940949c4a4c44d24418820c2),(115,p 0xf98c5975ca4a04a4e3cb24418820c2),(804,p 0xc630ba64a503491c318818c2)] ?_
  decide +kernel

theorem step7950 : Forces 16 158 12 [1,3,0,0,0,8,0,6,11,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(208,p 0x1f3d8b3e629231482e51cc4d134618830c2),(625,p 0x1f3d8b325a922d482a49cc44d2c518828c2),(209,p 0x1f358b2e5a922d482641cc34d24418820c2),(208,p 0x63185ca52441ce3491c318818c2)] ?_
  decide +kernel

theorem step13589 : Forces 16 158 13 [1,3,0,0,0,8,0,6,0,11,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5192d282e51cc4cf34618830c2),(4,p 0x1f3d8b1ac5192d282a49cc44f34518828c2),(4,p 0xf98c59729282641cc3cb24418820c2),(2,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step13590 : Forces 16 158 13 [1,3,12,0,0,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13591 : Forces 16 158 13 [1,3,0,12,0,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ec58f628c96941728e622414834618830c2),(555,p 0x7cc62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step13592 : Forces 16 158 13 [1,3,0,0,12,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f628c96941728e612728f34618830c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step13593 : Forces 16 158 13 [1,3,0,0,0,8,12,6,0,11,10,0,9,5,2] [] Required := by
  refine priced 10000 [(339,p 0xf9ec58f628c98940b49c5a4c4d134618830c2),(339,p 0xf9ec58f628c96940b49c524c45134518828c2),(847,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step13594 : Forces 16 158 13 [1,3,0,0,0,8,0,6,12,11,10,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(3,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step13595 : Forces 16 158 13 [1,3,0,0,0,8,0,6,0,11,10,12,9,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step7951 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step13589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13590⟩, step13591⟩, step13592⟩, True.intro⟩, step13593⟩, True.intro⟩, step13594⟩, True.intro⟩, True.intro⟩, step13595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7952 : Forces 16 158 12 [1,3,0,0,0,8,0,6,0,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d92d282e51cc4cf34618830c2),(4,p 0x6d92d282a49cc44f34518828c2),(4,p 0x5d729282641cc3cb24418820c2),(2,p 0x5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step3595 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step7945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7946⟩, step7947⟩, step7948⟩, True.intro⟩, step7949⟩, True.intro⟩, step7950⟩, step7951⟩, True.intro⟩, step7952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3596 : Forces 16 158 11 [1,3,0,0,0,8,0,6,0,0,0,10,9,5,2] [] Required := by
  refine priced 9997 [(313,p 0x1f7d931282e51cc4d134618830c2),(220,p 0x1f6d72d282a49cc44d34518828c2),(219,p 0x1f6572d282a49cc44d2c518828c2),(94,p 0x195d529282641cc34b24418820c2),(157,p 0x195d529282241cc34b24418820c2),(188,p 0x175d525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step1458 : Forces 16 158 10 [1,3,0,0,0,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step3588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3589⟩, step3590⟩, step3591⟩, True.intro⟩, step3592⟩, True.intro⟩, step3593⟩, step3594⟩, step3595⟩, step3596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step783 : Forces 16 158 9 [1,3,0,0,0,0,8,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(163,p 0x1f7df7d931281693954d13c618830c2),(93,p 0x1f7df6d92d2816939544f2c518828c2),(139,p 0x1f7df6d72d2814939344f2c518828c2),(163,p 0x1f7df6572d2814939344f2c518828c2),(140,p 0x1f7df6572d2814939344d2c518828c2),(69,p 0x1f7dd6572d2814939344d2c518828c2),(140,p 0x1f7d9657292814939144b24418820c2),(163,p 0x1f7d965529281293913cb24418820c2),(209,p 0x3ecaeb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step784 : Forces 16 158 9 [1,3,0,0,0,0,0,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x1f7df7cd52462905d54d134618830c2),(151,p 0x1f7df74c52462905554cf34618830c2),(455,p 0x1f7df64b5245a9055344d2c518828c2),(151,p 0x1f7d95cb5245a904d33cd24418820c2),(152,p 0x1f7d95cb52452904d134b24418820c2),(151,p 0xfb2baa52923cd3491c318818c2)] ?_
  decide +kernel

theorem step1459 : Forces 16 158 10 [1,3,0,0,0,0,0,6,0,8,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a505d54cf34618830c2),(4,p 0x1f7df356a325a5055344f34518828c2),(4,p 0x1f7d92d6a2e52504d13cb24418820c2),(2,p 0x1f64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step3597 : Forces 16 158 11 [1,3,9,0,0,0,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282eaa678c41862083102),(4,p 0xfbef9ab5192d282a9a278c41852082902),(4,p 0xfbec96b51729282689e58841842082102),(2,p 0xfb25ad625291e6962108)] ?_
  decide +kernel

theorem step3598 : Forces 16 158 11 [1,3,9,10,0,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df7cf5a8d98941755320a40e51872883942),(28,p 0x7df7cf5a8c9894175531ca40e51872883942),(15,p 0x7df7cf5a8c9694175531ca40e51872883942),(36,p 0x7df7cf5a8c9694175531ca40c51862883142),(12,p 0x7df7cf5a8c9694175511ca40c51862883142),(43,p 0x7df7cd5a8c9694175511ca40c51862883142),(130,p 0x7df7cd5a8c9694154d11ca40c51862883142),(24,p 0x7df7cd5a8c9694154d118a40c51862883142),(131,p 0x7df7cd5a8c9694154d118a40c51852882942),(185,p 0x7df6cc5a8b94941344f14a40a51852882942),(130,p 0xfbec98b51729282689e2948),(24,p 0xfb6c98b51729282689e2948),(131,p 0xfb6c96b51729282689e2948),(370,p 0x3edb25ad45494a089e314a),(1103,p 0x36c96b5894a479a294a)] ?_
  decide +kernel

theorem step7953 : Forces 16 158 12 [1,3,9,0,10,0,0,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step7954 : Forces 16 158 12 [1,3,9,11,10,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step20510 : Forces 16 158 15 [1,3,9,0,10,11,0,6,0,8,0,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0b94730939478c41862083102),(4,p 0x3efbe6ad464b4a0a92730839478c41852082902),(4,p 0x3efb25ad45ca4a0990730739458841842082102),(2,p 0x7d92d6b12948739c2108)] ?_
  decide +kernel

theorem step20511 : Forces 16 158 15 [1,3,9,14,10,11,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0b94730939439c8),(4,p 0x3efbe6ad464b4a0a92730839439c8),(4,p 0x1f7d92d6a2e52504c839839ca),(2,p 0x3ec96b5894a439ce)] ?_
  decide +kernel

theorem step20512 : Forces 16 158 15 [1,3,9,0,10,11,14,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xfbed98b5172d2814938949868a41852082902),(2,p 0xdb25ad6)] ?_
  decide +kernel

theorem step20513 : Forces 16 158 15 [1,3,9,0,10,11,0,6,14,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x1f7df3d6a18b48c5a0b94730939478c41862083102),(697,p 0x1f7db316a16b48b5a0a90730839468a41852082902),(698,p 0xfb2b96b50839c2108),(232,p 0xdb25ad6)] ?_
  decide +kernel

theorem step20514 : Forces 16 158 15 [1,3,9,0,10,11,0,6,0,8,14,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62c7b1464b4a0b94730939478c41862083102)] ?_
  decide +kernel

theorem step22509 : Forces 16 158 16 [1,3,9,0,10,11,0,6,0,8,0,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a0b94730939478c41862083102),(4,p 0x1f3dac3e6ad464b4a0a92730839478c41852082902),(4,p 0x1f3dac325ad45ca4a0990730739458841842082102),(2,p 0x7b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step22510 : Forces 16 158 16 [1,3,9,15,10,11,0,6,0,8,0,14,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a0b94730939439c8),(4,p 0x1f3dac3e6ad464b4a0a92730839439c8),(4,p 0xf9ed6192d6a2e52504c839839ca),(2,p 0x3dad16b5894a439ce)] ?_
  decide +kernel

theorem step22511 : Forces 16 158 16 [1,3,9,0,10,11,15,6,0,8,0,14,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step22512 : Forces 16 158 16 [1,3,9,0,10,11,0,6,15,8,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step22513 : Forces 16 158 16 [1,3,9,0,10,11,0,6,0,8,15,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0xf9ed60f6ac6b5464b4a0a92730839468c41862083102),(1667,p 0x1ad6894a439ce)] ?_
  decide +kernel

theorem step24345 : Forces 16 158 17 [1,3,9,0,10,11,0,6,0,8,0,14,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad464b4a0b94730939478c41862083102),(4,p 0x3e6ad464b4a0a92730839478c41852082902),(4,p 0x325ad45ca4a0990730739458841842082102),(2,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step24346 : Forces 16 158 17 [1,3,9,16,10,11,0,6,0,8,0,14,15,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step24347 : Forces 16 158 17 [1,3,9,0,10,11,16,6,0,8,0,14,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step24348 : Forces 16 158 17 [1,3,9,0,10,11,0,6,16,8,0,14,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24349 : Forces 16 158 17 [1,3,9,0,10,11,0,6,0,8,16,14,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c4a0a94730939478c41862083102)] ?_
  decide +kernel

theorem step22514 : Forces 16 158 16 [1,3,9,0,10,11,0,6,0,8,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step24345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24346⟩, True.intro⟩, True.intro⟩, step24347⟩, True.intro⟩, step24348⟩, True.intro⟩, step24349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20515 : Forces 16 158 15 [1,3,9,0,10,11,0,6,0,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step22509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22510⟩, True.intro⟩, True.intro⟩, step22511⟩, True.intro⟩, step22512⟩, True.intro⟩, step22513⟩, True.intro⟩, step22514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20516 : Forces 16 158 15 [1,3,9,0,10,11,0,6,0,8,0,0,14,5,2] [] Required := by
  refine collision 4 6 12 15 21 ?_
  decide +kernel

theorem step18161 : Forces 16 158 14 [1,3,9,0,10,11,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20511⟩, True.intro⟩, True.intro⟩, step20512⟩, True.intro⟩, step20513⟩, True.intro⟩, step20514⟩, step20515⟩, step20516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13596 : Forces 16 158 13 [1,3,9,0,10,11,0,6,0,8,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18161
  decide +kernel

theorem step7955 : Forces 16 158 12 [1,3,9,0,10,11,0,6,0,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13596
  decide +kernel

theorem step7956 : Forces 16 158 12 [1,3,9,0,10,0,11,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(196,p 0x3efbe6ad464b4a05a4e4c831478a41852082902),(588,p 0x3efb662d45ca4a0524e44831468a41852082902),(196,p 0x1f6572d6a1294873182108),(981,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step7957 : Forces 16 158 12 [1,3,9,0,10,0,0,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(211,p 0x3efbe6ad4316918b4154c831468c41852082902),(842,p 0x3efb662d42d6916b4154c831468a41852082902),(210,p 0xfb6c96b5113463142108),(105,p 0xfb25ad63c63182108),(843,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step7958 : Forces 16 158 12 [1,3,9,0,10,0,0,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(403,p 0x3ef9ec58f628c98941754931488c41862083102),(242,p 0x3ef9ec58f628c9694174c831478c41862083102),(40,p 0x3ef9ec58d628b96941544831468a41852082902),(41,p 0x3ef9ac58c628b96941544831458a41852082902),(262,p 0x1f318c2a4a504463182108),(262,p 0x7cc6304a524463182108)] ?_
  decide +kernel

theorem step7959 : Forces 16 158 12 [1,3,9,0,10,0,0,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 10005 [(132,p 0x3e7b587cf5a8c98941754931478c41862083102),(131,p 0x3e7b587cd5a8c9694154c831468a41852082902),(790,p 0x3e7b5874c5a8b96941544831468a41852082902),(263,p 0xd6b45ad625291e318c),(263,p 0x6b5a25291e318c),(263,p 0x35ad1e318c),(790,p 0x318c)] ?_
  decide +kernel

theorem step7960 : Forces 16 158 12 [1,3,9,0,10,0,0,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step3599 : Forces 16 158 11 [1,3,9,0,10,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7954⟩, True.intro⟩, step7955⟩, step7956⟩, True.intro⟩, step7957⟩, True.intro⟩, step7958⟩, step7959⟩, step7960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7961 : Forces 16 158 12 [1,3,9,0,0,10,0,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941728e62678c41862083102),(4,p 0x7df7cd5a8c96941524e62278c41852082902),(4,p 0x7df64b5a8b94941320e61e58841842082102),(2,p 0x1f64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step7962 : Forces 16 158 12 [1,3,9,11,0,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(313,p 0x3efbe7ad464c4a0b94731320a40c51862883142),(220,p 0x3efbe6ad45cb4a0a92731118a40c51852882942),(219,p 0x3efbe62d45cb4a0a92731118a40a51852882942),(94,p 0x7df64b5a8a94941320e61a2948),(157,p 0x7df64b5a8a94941120e61a2948),(188,p 0x1f6572d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step20517 : Forces 16 158 15 [1,3,9,0,11,10,0,6,0,8,0,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0b94730939478c41862083102),(4,p 0x3efbe6ad464b4a0a92730839478c41852082902),(4,p 0x3efb25ad45ca4a0990730739458841842082102),(2,p 0x7d92d6b12948739c2108)] ?_
  decide +kernel

theorem step20518 : Forces 16 158 15 [1,3,9,14,11,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0b94730939439c8),(4,p 0x3efbe6ad464b4a0a92730839439c8),(4,p 0x1f7d92d6a2e52504c839839ca),(2,p 0x3ec96b5894a439ce)] ?_
  decide +kernel

theorem step20519 : Forces 16 158 15 [1,3,9,0,11,10,14,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xfbed98b5172d2814938949868a41852082902),(2,p 0xdb25ad6)] ?_
  decide +kernel

theorem step20520 : Forces 16 158 15 [1,3,9,0,11,10,0,6,14,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x1f7df3d6a18b48c5a0b94730939478c41862083102),(697,p 0x1f7db316a16b48b5a0a90730839468a41852082902),(698,p 0xfb2b96b50839c2108),(232,p 0xdb25ad6)] ?_
  decide +kernel

theorem step20521 : Forces 16 158 15 [1,3,9,0,11,10,0,6,0,8,14,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62c7b1464b4a0b94730939478c41862083102)] ?_
  decide +kernel

theorem step22515 : Forces 16 158 16 [1,3,9,0,11,10,0,6,0,8,0,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a0b94730939478c41862083102),(4,p 0x1f3dac3e6ad464b4a0a92730839478c41852082902),(4,p 0x1f3dac325ad45ca4a0990730739458841842082102),(2,p 0x7b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step22516 : Forces 16 158 16 [1,3,9,15,11,10,0,6,0,8,0,14,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a0b94730939439c8),(4,p 0x1f3dac3e6ad464b4a0a92730839439c8),(4,p 0xf9ed6192d6a2e52504c839839ca),(2,p 0x3dad16b5894a439ce)] ?_
  decide +kernel

theorem step22517 : Forces 16 158 16 [1,3,9,0,11,10,15,6,0,8,0,14,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step22518 : Forces 16 158 16 [1,3,9,0,11,10,0,6,15,8,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step22519 : Forces 16 158 16 [1,3,9,0,11,10,0,6,0,8,15,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xf9ed60f6ac7b5464b4a0b94730939478c41862083102)] ?_
  decide +kernel

theorem step24350 : Forces 16 158 17 [1,3,9,0,11,10,0,6,0,8,0,14,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad464b4a0b94730939478c41862083102),(4,p 0x3e6ad464b4a0a92730839478c41852082902),(4,p 0x325ad45ca4a0990730739458841842082102),(2,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step24351 : Forces 16 158 17 [1,3,9,16,11,10,0,6,0,8,0,14,15,5,2] [] Required := by
  refine collision 2 5 11 15 36 ?_
  decide +kernel

theorem step24352 : Forces 16 158 17 [1,3,9,0,11,10,16,6,0,8,0,14,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step24353 : Forces 16 158 17 [1,3,9,0,11,10,0,6,16,8,0,14,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24354 : Forces 16 158 17 [1,3,9,0,11,10,0,6,0,8,16,14,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c4a0a94730939478c41862083102)] ?_
  decide +kernel

theorem step22520 : Forces 16 158 16 [1,3,9,0,11,10,0,6,0,8,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step24350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24351⟩, True.intro⟩, True.intro⟩, step24352⟩, True.intro⟩, step24353⟩, True.intro⟩, step24354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20522 : Forces 16 158 15 [1,3,9,0,11,10,0,6,0,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step22515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22516⟩, True.intro⟩, True.intro⟩, step22517⟩, True.intro⟩, step22518⟩, True.intro⟩, step22519⟩, True.intro⟩, step22520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20523 : Forces 16 158 15 [1,3,9,0,11,10,0,6,0,8,0,0,14,5,2] [] Required := by
  refine collision 4 6 12 15 21 ?_
  decide +kernel

theorem step18162 : Forces 16 158 14 [1,3,9,0,11,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20518⟩, True.intro⟩, True.intro⟩, step20519⟩, True.intro⟩, step20520⟩, True.intro⟩, step20521⟩, step20522⟩, step20523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13597 : Forces 16 158 13 [1,3,9,0,11,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18162
  decide +kernel

theorem step7963 : Forces 16 158 12 [1,3,9,0,11,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13597
  decide +kernel

theorem step7964 : Forces 16 158 12 [1,3,9,0,0,10,11,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(435,p 0x3efbe7ad464c4a05a4e29262688e41862083102),(87,p 0x3efb662d45ca4a0524e25262268a41842082102),(261,p 0x1f7d9316a2a525025271e58841842082102),(174,p 0xfb6c96b51525281a48841842082102),(347,p 0x3edb25ad45494a06922106),(174,p 0xfb2b96b51325281a2108)] ?_
  decide +kernel

theorem step7965 : Forces 16 158 12 [1,3,9,0,0,10,0,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(488,p 0x3efbe72d4316918b41528e62268c41862083102),(244,p 0x3efb662d42d6916b41524e62268a41852082902),(325,p 0x1f7d92d6a16b49320e61e58841842082102),(325,p 0xfb2b96b5111ce61a2108)] ?_
  decide +kernel

theorem step7966 : Forces 16 158 12 [1,3,9,0,0,10,0,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0x3ef9ec58f628c98941728e62278c41862083102),(217,p 0x3ef9ec58f628c96941728e62278c41862083102),(218,p 0x1f6cc62ca94941120e61a58841842082102),(434,p 0x7cc63099294111ce61a2108)] ?_
  decide +kernel

theorem step7967 : Forces 16 158 12 [1,3,9,0,0,10,0,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3e7b587cf5a8c98941528e62678c41862083102),(555,p 0x3e7b5864c5a8a94941320e61e58841842082102)] ?_
  decide +kernel

theorem step7968 : Forces 16 158 12 [1,3,9,0,0,10,0,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step3600 : Forces 16 158 11 [1,3,9,0,0,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7962⟩, step7963⟩, True.intro⟩, step7964⟩, True.intro⟩, step7965⟩, True.intro⟩, step7966⟩, step7967⟩, step7968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3601 : Forces 16 158 11 [1,3,9,0,0,0,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a46962108)] ?_
  decide +kernel

theorem step3602 : Forces 16 158 11 [1,3,9,0,0,0,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(192,p 0x7df7cd5a862d231682eaa678c41862083102),(770,p 0x7df64c5a85ad22d682a89a58a41842082102),(576,p 0x1f6572d6a2269a58841842082102),(1731,p 0x1b64b5ac79a294a),(769,p 0x318c1a294a)] ?_
  decide +kernel

theorem step3603 : Forces 16 158 11 [1,3,9,0,0,0,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x7df3d8b1ec51931282eaa278c41862083102),(666,p 0x3e63184c94a089a5922106),(667,p 0x79a294a)] ?_
  decide +kernel

theorem step3604 : Forces 16 158 11 [1,3,9,0,0,0,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x7cf6b0f9eb51931282eaa678c41862083102),(206,p 0x7cf6b0f9eb51931282aaa278c41862083102),(206,p 0x7cf6b0f9ab5192d282a9a268c41852082902),(207,p 0x7cf6b0e98b5172d282a9a268a41852082902),(412,p 0x7cf6b0c98b51529282689a58841842082102),(103,p 0x1ad6894a479a294a),(516,p 0x79a294a),(103,p 0x1a294a)] ?_
  decide +kernel

theorem step3605 : Forces 16 158 11 [1,3,9,0,0,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad625291e6962108)] ?_
  decide +kernel

theorem step1460 : Forces 16 158 10 [1,3,9,0,0,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3598⟩, step3599⟩, step3600⟩, step3601⟩, True.intro⟩, step3602⟩, True.intro⟩, step3603⟩, step3604⟩, step3605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1461 : Forces 16 158 10 [1,3,0,9,0,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(131,p 0xfbef9eb51b31282eaa6414834618830c2),(341,p 0xfbef9eb5192d282eaa2414834618830c2),(79,p 0xfbef9ab5172d282a9a231482c518828c2),(210,p 0xfbed98b5172d282a99e31482c518828c2),(184,p 0xfbec96b51529282689a294824418820c2),(105,p 0xfbac96b51529282289a294824418820c2)] ?_
  decide +kernel

end Pure16L158
