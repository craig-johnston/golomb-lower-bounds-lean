import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1959 : Forces 16 158 10 [1,6,0,0,0,8,0,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524bae51cc4cf34618830c2),(4,p 0x1f7df6cc524baa49cc44f34518828c2),(4,p 0x1f7d95cb524aa641cc3cb24418820c2),(2,p 0x1f657294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5100 : Forces 16 158 11 [1,6,9,0,0,8,0,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925d728e62678c41862083102),(4,p 0xfbefb662925d524e62278c41852082902),(4,p 0xfbecae5a9255320e61e58841842082102),(2,p 0xfb2b94a5111ce7162108)] ?_
  decide +kernel

theorem step5101 : Forces 16 158 11 [1,6,9,10,0,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x7df7d931492ea94730f1ca40c51852882942),(477,p 0x3ecae529444739c294a)] ?_
  decide +kernel

theorem step5102 : Forces 16 158 11 [1,6,9,0,10,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10006 [(159,p 0x7df7df3d4932b94730a39478e41872083902),(53,p 0x7df7df3d4932b94730939478e41862083102),(529,p 0x7df7d931492ea92730939468c41862083102),(158,p 0x3edb2a94a4933c73982108),(106,p 0x3ecb2a94a4933c73982108),(106,p 0x3ecaea94a4933c73982108),(53,p 0x1f65754a52499e39cc),(212,p 0x1f65754a52489e39cc)] ?_
  decide +kernel

theorem step10564 : Forces 16 158 12 [1,6,9,0,0,8,10,0,4,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e29062678c41862083102),(4,p 0x7df7db31492e520e25062278c41852082902),(4,p 0x7df6572d492a4a0e21061e58841842082102),(2,p 0x3ecae52942108162108)] ?_
  decide +kernel

theorem step10565 : Forces 16 158 12 [1,6,9,11,0,8,10,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(119,p 0x3efbec98a49729071483111ca40e51862883142),(595,p 0x3efbec98a497290712830f1ca40c51852882942),(119,p 0xfbecae5a9254941c420c3c62902946),(357,p 0x7df6572d492a4a0e21061e2948),(239,p 0x3ecb2b96a489420294a)] ?_
  decide +kernel

theorem step10566 : Forces 16 158 12 [1,6,9,0,11,8,10,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0x3efbef9ea4992d0714830941478e41872083902),(222,p 0x3efbec98a497290714830941478e41862083102),(223,p 0x3efbec98a497290712830941478c41852082902),(666,p 0x3ecb2a94a4894202108),(223,p 0x3ecaea94a4894202108)] ?_
  decide +kernel

theorem step10567 : Forces 16 158 12 [1,6,9,0,0,8,10,11,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step10568 : Forces 16 158 12 [1,6,9,0,0,8,10,0,4,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step16648 : Forces 16 158 13 [1,6,9,0,0,8,10,0,4,0,11,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step16649 : Forces 16 158 13 [1,6,9,12,0,8,10,0,4,0,11,0,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x1f7cf62cc98a497290712830f1ca40c51862883142),(667,p 0x3ef98c5972d492a4a0e21061e2948),(667,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step16650 : Forces 16 158 13 [1,6,9,0,12,8,10,0,4,0,11,0,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x1f7cf62cf9ea4992d0714830941478e41872083902),(323,p 0x1f7cf62cc98a497290712830941478c41852082902),(215,p 0x1f7cf62cc98a497290712830841478c41852082902),(322,p 0x1f64c62ca94a4894202108),(323,p 0x7cc630a94a4894202108)] ?_
  decide +kernel

theorem step16651 : Forces 16 158 13 [1,6,9,0,0,8,10,12,4,0,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step16652 : Forces 16 158 13 [1,6,9,0,0,8,10,0,4,12,11,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step16653 : Forces 16 158 13 [1,6,9,0,0,8,10,0,4,0,11,12,0,3,2] [] Required := by
  refine priced 10005 [(101,p 0x1f3dac1ed59f3d4932620e2d062a88e41872083902),(125,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(327,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(125,p 0x1f3dac1ed59931492e520e25062268a41852082902),(277,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(50,p 0x1f3dac1ad5992d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step16654 : Forces 16 158 13 [1,6,9,0,0,8,10,0,4,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10569 : Forces 16 158 12 [1,6,9,0,0,8,10,0,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step16648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16649⟩, step16650⟩, True.intro⟩, True.intro⟩, step16651⟩, True.intro⟩, step16652⟩, True.intro⟩, step16653⟩, step16654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10570 : Forces 16 158 12 [1,6,9,0,0,8,10,0,4,0,0,11,0,3,2] [] Required := by
  refine priced 10000 [(227,p 0x3e7b587df3d49325a0e29062678e41872083902),(261,p 0x3e7b587d931492e520e25062678c41852082902),(9,p 0x3e7b587d931492a520e25062278c41852082902),(202,p 0x3e7b5875931492a4a0e25061e68a41842082102),(378,p 0x3e7b586572d492a4a0e21061e58841842082102),(93,p 0xf6b4baa529225081a2108)] ?_
  decide +kernel

theorem step10571 : Forces 16 158 12 [1,6,9,0,0,8,10,0,4,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step5103 : Forces 16 158 11 [1,6,9,0,0,8,10,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10565⟩, step10566⟩, True.intro⟩, True.intro⟩, step10567⟩, True.intro⟩, step10568⟩, step10569⟩, step10570⟩, step10571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5104 : Forces 16 158 11 [1,6,9,0,0,8,0,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(171,p 0x7df7df314918a41728e62678c41862083102),(17,p 0x7df7df314918a41528e62678c41862083102),(273,p 0x7df7db314916a41528e62678c41862083102),(409,p 0x7df7592d4916a41324e61e68a41842082102),(52,p 0x7df6572d4914a41324e61e68841842082102),(119,p 0x7df6572d4914a41320e61a58841842082102),(239,p 0x3ecaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step5105 : Forces 16 158 11 [1,6,9,0,0,8,0,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 9999 [(265,p 0x7df7cf5a87ad265728e62678e41862083102),(114,p 0x7df7cf5a862d25d728e62678c41862083102),(189,p 0x7df7cc5a862d25d528e62278c41862083102),(379,p 0x7df64b5a85ad255320e61e58841842082102),(227,p 0x3ec96b5933c73986922106)] ?_
  decide +kernel

theorem step10572 : Forces 16 158 12 [1,6,9,0,0,8,0,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step10573 : Forces 16 158 12 [1,6,9,11,0,8,0,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x3ef9ec59b31492ea9473111ca40c51862883142),(454,p 0xfbe7b1664b524ba649cc3c62903146),(455,p 0x1f64c62cb96a493447398314a)] ?_
  decide +kernel

theorem step10574 : Forces 16 158 12 [1,6,9,0,11,8,0,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 10004 [(213,p 0x3ef9ec59f3d4932b94730939478e41862083102),(106,p 0x3ef9ec59b31492ea92730939478c41862083102),(319,p 0x3ef9ec59931492ea92730939478c41862083102),(107,p 0x3ef9ec59931492ea92730839478c41852082902),(319,p 0x1f64c62ca94a4933c73982108),(319,p 0x3e631854a52499e39cc)] ?_
  decide +kernel

theorem step16655 : Forces 16 158 13 [1,6,9,0,0,8,11,0,4,0,10,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step16656 : Forces 16 158 13 [1,6,9,12,0,8,11,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x1f7cf62cc98a497290712830f1ca40c51862883142),(667,p 0x3ef98c5972d492a4a0e21061e2948),(667,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step16657 : Forces 16 158 13 [1,6,9,0,12,8,11,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x1f7cf62cf9ea4992d0714830941478e41872083902),(323,p 0x1f7cf62cc98a497290712830941478c41852082902),(215,p 0x1f7cf62cc98a497290712830841478c41852082902),(322,p 0x1f64c62ca94a4894202108),(323,p 0x7cc630a94a4894202108)] ?_
  decide +kernel

theorem step16658 : Forces 16 158 13 [1,6,9,0,0,8,11,12,4,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step16659 : Forces 16 158 13 [1,6,9,0,0,8,11,0,4,12,10,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step16660 : Forces 16 158 13 [1,6,9,0,0,8,11,0,4,0,10,12,0,3,2] [] Required := by
  refine priced 10005 [(101,p 0x1f3dac1ed59f3d4932620e2d062a88e41872083902),(125,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(327,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(125,p 0x1f3dac1ed59931492e520e25062268a41852082902),(277,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(50,p 0x1f3dac1ad5992d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step16661 : Forces 16 158 13 [1,6,9,0,0,8,11,0,4,0,10,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10575 : Forces 16 158 12 [1,6,9,0,0,8,11,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16656⟩, step16657⟩, True.intro⟩, True.intro⟩, step16658⟩, True.intro⟩, step16659⟩, True.intro⟩, step16660⟩, step16661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10576 : Forces 16 158 12 [1,6,9,0,0,8,0,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step10577 : Forces 16 158 12 [1,6,9,0,0,8,0,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step10578 : Forces 16 158 12 [1,6,9,0,0,8,0,0,4,0,10,11,0,3,2] [] Required := by
  refine priced 10000 [(75,p 0x3e7b583dab3e7a9265728e62678c41862083102),(104,p 0x3e7b583dab3662925d524e62678c41852082902),(568,p 0x3e7b583dab3662925d524e62278c41852082902),(105,p 0x3e7b583dab3262925d524e62268a41842082102),(45,p 0x3e7b583dab32629255320e61e58841842082102),(134,p 0x1f3dac2e5a9255320e61e58841842082102)] ?_
  decide +kernel

theorem step10579 : Forces 16 158 12 [1,6,9,0,0,8,0,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step5106 : Forces 16 158 11 [1,6,9,0,0,8,0,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step10572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10573⟩, step10574⟩, True.intro⟩, step10575⟩, step10576⟩, True.intro⟩, step10577⟩, True.intro⟩, step10578⟩, step10579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5107 : Forces 16 158 11 [1,6,9,0,0,8,0,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(105,p 0x7cf6b0fbe7a9265728e62678e41862083102),(316,p 0x7cf6b0fb662925d528e62678c41862083102),(316,p 0x7cf6b0eb2629255324e61e68a41842082102),(210,p 0x7cf6b0db2629255324e61e68a41842082102),(106,p 0x7cf6b0cae5a9255320e61e58841842082102),(210,p 0xf6b4baa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step5108 : Forces 16 158 11 [1,6,9,0,0,8,0,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1960 : Forces 16 158 10 [1,6,9,0,0,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step5100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5101⟩, step5102⟩, True.intro⟩, step5103⟩, step5104⟩, True.intro⟩, step5105⟩, step5106⟩, step5107⟩, step5108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1961 : Forces 16 158 10 [1,6,0,9,0,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(213,p 0xfbefbe7a926572ce62649483c718838c2),(425,p 0xfbefb262925d524e61e394834518828c2),(426,p 0xfbecae5a9255320e61a314824418820c2)] ?_
  decide +kernel

theorem step1962 : Forces 16 158 10 [1,6,0,0,9,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 196 [(5,p 0xfbefbe6a925d528e612728f34618830c2),(3,p 0xfbefb662925d528e612728f34618830c2),(4,p 0xfbefb662925d524e612728f34518828c2),(1,p 0xfbefb662925d524e610728f2c518828c2),(3,p 0xfbefb262925d524e610728f2c518828c2),(8,p 0x7d95d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step5109 : Forces 16 158 11 [1,6,0,0,0,8,9,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41c520c4cf34618830c2),(4,p 0xfbefb662925ca41c4a0c44f34518828c2),(4,p 0xfbecae5a9254941c420c3cb24418820c2),(2,p 0x7d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step5110 : Forces 16 158 11 [1,6,10,0,0,8,9,0,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step5111 : Forces 16 158 11 [1,6,0,10,0,8,9,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(19,p 0x7df7df3d49325a0e2d062a49483c718838c2),(189,p 0x7df7df3d492e5a0e2d062639483c718838c2),(339,p 0x7df7db31492e520e25061e394834518828c2),(95,p 0x7df6d72d492a4a0e25061e39482c418820c2),(471,p 0x7df6572d492a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step5112 : Forces 16 158 11 [1,6,0,0,10,8,9,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(94,p 0x7df7df3d49325a0e29061482913c718838c2),(57,p 0x7df7df3d49325a0e290614828f34618830c2),(94,p 0x7df7df3d492e5a0e290614828f34618830c2),(132,p 0x7df7df31492e5a0e290612828f34618830c2),(376,p 0x7df7d931492a520e250612828f34518828c2),(132,p 0x1f65754a524992838b1c318818c2),(320,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step5113 : Forces 16 158 11 [1,6,0,0,0,8,9,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x7df7df314916a40b51c528c4cf34618830c2),(4,p 0x3efbed98a48b520528e44f34518828c2),(4,p 0x1f7d95cb52452903cb24418820c2),(2,p 0x3ecae52942c91c318818c2)] ?_
  decide +kernel

theorem step5114 : Forces 16 158 11 [1,6,0,0,0,8,9,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(113,p 0x7df7cf5a87ad264b41c5a0c5533c718838c2),(113,p 0x7df7cf5a87ad264b41c5a0c4cf3c718838c2),(113,p 0x7df7cf5a87ad25cb41c520c4cf3c718838c2),(113,p 0x7df7cf5a862d25ca41c520c4cf34618830c2),(565,p 0x7df64b5a85ad254941c420c3cb24418820c2),(56,p 0x1f64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step5115 : Forces 16 158 11 [1,6,0,0,0,8,9,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 9998 [(308,p 0x7df3d8b3e7a9264b41c5a0c4d13c718838c2),(155,p 0x7df3d8b3262925ca41c4a0c44f34518828c2),(77,p 0x7df3d8b325a9254941c4a0c3cd2c418820c2),(283,p 0x7df358b2e5a9254941c4a0c3cd24418820c2),(128,p 0x7df318b2e5a924c941c420c3cb24418820c2),(180,p 0x3e631854a5244a103491c318818c2)] ?_
  decide +kernel

theorem step5116 : Forces 16 158 11 [1,6,0,0,0,8,9,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(321,p 0x7cf6b0fbe7a9264b41c520c4cf3c718838c2),(20,p 0x7cf6b0fb662925ca41c520c4cf34518828c2),(121,p 0x7cf6b0fb262925ca41c520c4cf34518828c2),(20,p 0x7cf6b0fb262925ca41c4a0c44f34518828c2),(502,p 0x7cf6b0dae5a9254941c4a0c3cd24418820c2),(20,p 0x7cf6b0cae52924c941c420c3cb24318818c2),(20,p 0x7cd6b0baa52923491c318818c2)] ?_
  decide +kernel

theorem step5117 : Forces 16 158 11 [1,6,0,0,0,8,9,0,4,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(273,p 0x3efbe7a925cb41c5a0c4d33c718838c2),(68,p 0x3efbe7a925cb41c520c4cf3c618830c2),(137,p 0x3efb25a9254941c4a0c3cd24418820c2),(478,p 0x3edae5a9254941c4a0c3cd24418820c2),(273,p 0x65754a52442103491c318818c2),(170,p 0x195ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step1963 : Forces 16 158 10 [1,6,0,0,0,8,9,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step5109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5110⟩, step5111⟩, step5112⟩, True.intro⟩, True.intro⟩, step5113⟩, True.intro⟩, step5114⟩, step5115⟩, step5116⟩, step5117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1964 : Forces 16 158 10 [1,6,0,0,0,8,0,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(165,p 0xfbefbe629231482e51cc4cf34618830c2),(165,p 0xfbefba62922d482a51cc4cf34618830c2),(110,p 0xfbefb662922d482a51cc4cf34618830c2),(384,p 0xfbeeb25a922d482649cc3cd2c418820c2),(55,p 0xfbedb25a922d482649cc3cd2c418820c2),(110,p 0xfbecae5a9229482649cc3cd24418820c2),(55,p 0xfbecae5a9229482641cc34d24418820c2),(220,p 0x7d95d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step1965 : Forces 16 158 10 [1,6,0,0,0,8,0,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(10,p 0xfbef9eb50f5a4cae59cc54f3c718838c2),(125,p 0xfbef9eb50f5a4cae59cc4cf3c618830c2),(10,p 0xfbef9eb50f5a4cae51cc4cf3c618830c2),(19,p 0xfbef9eb50f5a4cae51cc4cf34618830c2),(289,p 0xfbef9eb50c5a4bae51cc4cf34618830c2),(19,p 0xfbef9eb50c5a4baa51cc4cf34618830c2),(164,p 0xfbec98b50b5a4aa641cc3cd2c418820c2),(164,p 0xfbec96b50b5a4aa641cc3cd2c418820c2),(96,p 0xfbec96b50b5a4aa641cc3cb24418820c2),(164,p 0xfbec96b50b5a4aa639cc3cb24418820c2),(106,p 0x1f64b5ac99e39cc3491c318818c2)] ?_
  decide +kernel

theorem step5118 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10580 : Forces 16 158 12 [1,6,10,0,0,8,0,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step10581 : Forces 16 158 12 [1,6,10,11,0,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x3ef9ec59b31492ea9473111ca40c51862883142),(454,p 0xfbe7b1664b524ba649cc3c62903146),(455,p 0x1f64c62cb96a493447398314a)] ?_
  decide +kernel

theorem step10582 : Forces 16 158 12 [1,6,10,0,11,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(213,p 0x3ef9ec59f3d4932b94730939478e41862083102),(106,p 0x3ef9ec59b31492ea92730939478c41862083102),(319,p 0x3ef9ec59931492ea92730939478c41862083102),(107,p 0x3ef9ec59931492ea92730839478c41852082902),(319,p 0x1f64c62ca94a4933c73982108),(319,p 0x3e631854a52499e39cc)] ?_
  decide +kernel

theorem step16662 : Forces 16 158 13 [1,6,10,0,0,8,11,0,4,0,9,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step16663 : Forces 16 158 13 [1,6,10,12,0,8,11,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cc98a497290712830f1ca40c51852882942),(1,p 0x1f6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step16664 : Forces 16 158 13 [1,6,10,0,12,8,11,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x1f7cf62cf9ea4992d0714830941478e41872083902),(323,p 0x1f7cf62cc98a497290712830941478c41852082902),(215,p 0x1f7cf62cc98a497290712830841478c41852082902),(322,p 0x1f64c62ca94a4894202108),(323,p 0x7cc630a94a4894202108)] ?_
  decide +kernel

theorem step16665 : Forces 16 158 13 [1,6,10,0,0,8,11,12,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step16666 : Forces 16 158 13 [1,6,10,0,0,8,11,0,4,12,9,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step16667 : Forces 16 158 13 [1,6,10,0,0,8,11,0,4,0,9,12,0,3,2] [] Required := by
  refine priced 10005 [(101,p 0x1f3dac1ed59f3d4932620e2d062a88e41872083902),(125,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(327,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(125,p 0x1f3dac1ed59931492e520e25062268a41852082902),(277,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(50,p 0x1f3dac1ad5992d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step16668 : Forces 16 158 13 [1,6,10,0,0,8,11,0,4,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10583 : Forces 16 158 12 [1,6,10,0,0,8,11,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16663⟩, step16664⟩, True.intro⟩, True.intro⟩, step16665⟩, True.intro⟩, step16666⟩, True.intro⟩, step16667⟩, step16668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10584 : Forces 16 158 12 [1,6,10,0,0,8,0,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(702,p 0x3ef9ec599314916a41524e62268c41852082902),(175,p 0x3ef9ec599314916a41524e61e68c41852082902),(176,p 0x3ef98c5972d4916a41324e61e58841842082102),(351,p 0x7cc630b94a4911ce61a2108)] ?_
  decide +kernel

theorem step10585 : Forces 16 158 12 [1,6,10,0,0,8,0,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 10003 [(115,p 0x3ef9ec58f6287b126572ce62678e41862083102),(460,p 0x3ef9ec58f62863125d728e62678c41862083102),(230,p 0xfbe631655320e61e58841842082102),(459,p 0x3ec98c5933c73986922106)] ?_
  decide +kernel

theorem step10586 : Forces 16 158 12 [1,6,10,0,0,8,0,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(75,p 0x3e7b583dab3e7a9265728e62678c41862083102),(104,p 0x3e7b583dab3662925d524e62678c41852082902),(568,p 0x3e7b583dab3662925d524e62278c41852082902),(105,p 0x3e7b583dab3262925d524e62268a41842082102),(45,p 0x3e7b583dab32629255320e61e58841842082102),(134,p 0x1f3dac2e5a9255320e61e58841842082102)] ?_
  decide +kernel

theorem step10587 : Forces 16 158 12 [1,6,10,0,0,8,0,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step5119 : Forces 16 158 11 [1,6,10,0,0,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step10580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10581⟩, step10582⟩, True.intro⟩, step10583⟩, step10584⟩, True.intro⟩, step10585⟩, True.intro⟩, step10586⟩, step10587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5120 : Forces 16 158 11 [1,6,0,10,0,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(213,p 0x7df3d8b3e7a926572ce62649483c718838c2),(425,p 0x7df3d8b3262925d524e61e394834518828c2),(426,p 0x7df318b2e5a9255320e61a314824418820c2)] ?_
  decide +kernel

theorem step5121 : Forces 16 158 11 [1,6,0,0,10,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 164 [(8,p 0x7df3d8b3e62925d728e612728f34618830c2),(1,p 0x7df3d8b3662925d524e612728f34618830c2),(1,p 0x7df3d8b3662925d524e610728f34518828c2),(1,p 0x7df3d8b3262925d524e610728f34518828c2),(3,p 0x7df3d8b2e5a9255324e60e728d2c418820c2),(4,p 0xf98c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step10588 : Forces 16 158 12 [1,6,0,0,0,8,10,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step10589 : Forces 16 158 12 [1,6,11,0,0,8,10,0,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step10590 : Forces 16 158 12 [1,6,0,11,0,8,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(95,p 0x3ef9ec59f3d49325a0e2d062649483c718838c2),(191,p 0x3ef9ec59b31492e5a0e290622394834618830c2),(571,p 0x3ef9ec59931492e520e25061e39482c518828c2),(191,p 0x3ed98c5972d49264a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step10591 : Forces 16 158 12 [1,6,0,0,11,8,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 51 [(1,p 0x3ef9ec59f35492e5a0e290612828f3c618830c2),(1,p 0x3ef9ec59d31492e5a0e250612828f34618830c2),(2,p 0x3ef9ec59b31492e520e250612828f34518828c2),(1,p 0xfb263165ca52499083891c318818c2),(1,p 0x3e6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step10592 : Forces 16 158 12 [1,6,0,0,0,8,10,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(4,p 0x1f7cf62cd98a48b520528e44f34518828c2),(4,p 0xfbe63165cb52452903cb24418820c2),(2,p 0x7cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step10593 : Forces 16 158 12 [1,6,0,0,0,8,10,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 10000 [(58,p 0x3ef9ec58f6287b1264b41c5a0c4cf34618830c2),(527,p 0x3ef9ec58f62863125cb41c520c4cf34618830c2),(58,p 0x3ef9ec58f62863125cb41c520c44f34618830c2),(176,p 0xfbe631654941c420c3cb24418820c2),(175,p 0x1f64c62c4a102c924318818c2),(176,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step10594 : Forces 16 158 12 [1,6,0,0,0,8,10,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(88,p 0x3e7b583dab3e7a9264b41c520c4cf34518828c2),(749,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(44,p 0x3e7b583dab325a9254941c4a0c3cb24418820c2),(88,p 0x1f3dac2e5a9254941c420c3cb24418820c2),(44,p 0x1f3dac2e5a9254941c420c3cb24318818c2)] ?_
  decide +kernel

theorem step10595 : Forces 16 158 12 [1,6,0,0,0,8,10,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10001 [(351,p 0x1f3d8b3e7a9264b41c5a0c4d13c718838c2),(263,p 0x1f3d8b2e5a9254941c4a0c3cd2c418820c2),(263,p 0x1f358b2e5a9254941c4a0c3cd2c418820c2),(176,p 0x631854a5244a103491c318818c2),(175,p 0x631854a5244a102c91c318818c2)] ?_
  decide +kernel

theorem step5122 : Forces 16 158 11 [1,6,0,0,0,8,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step10588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10589⟩, step10590⟩, step10591⟩, True.intro⟩, True.intro⟩, step10592⟩, True.intro⟩, step10593⟩, True.intro⟩, step10594⟩, step10595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5123 : Forces 16 158 11 [1,6,0,0,0,8,0,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(151,p 0x7df3d8b3e729231482e59cc4cf34618830c2),(18,p 0x7df3d8b3e6a9231482e51cc4cf34618830c2),(301,p 0x7df3d8b3262922d482e51cc4cf34618830c2),(207,p 0x7df3d8b3262922d482a49cc3cd34518828c2),(264,p 0x7df3d8b2e5a922d482649cc3cd24418820c2),(122,p 0xf98c60a52839ce2c91c318818c2),(113,p 0x1ed68a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step5124 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,10,9,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x7df3d8b1ec50e624bae51cc4cf34618830c2),(488,p 0x7df3d8b18c50c624baa49cc44f34518828c2),(244,p 0x1f7cc62caa641cc3cb24418820c2),(244,p 0x7cc63099e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5125 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 10002 [(17,p 0x7cf6b07b567cf524cae51cc4cf34518828c2),(18,p 0x7cf6b07b567cf524baa49cc44f34518828c2),(768,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(17,p 0x7cf6b07b566cc524baa49cc44d2c418820c2),(157,p 0x7cf6b07b5664c524baa49cc44d24418820c2),(18,p 0x7cf6b07b5664c524baa49cc3cd24418820c2)] ?_
  decide +kernel

theorem step10596 : Forces 16 158 12 [1,6,0,0,0,8,0,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10597 : Forces 16 158 12 [1,6,11,0,0,8,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9999 [(378,p 0x1f3d8b3662925d524e62278c41852082902),(108,p 0x1f3d8b32629255324e61e68a41842082102),(271,p 0x1f398b2e5a9255324e61e68a41842082102),(108,p 0x1f398b2e5a9255320e61e68a41842082102),(324,p 0x1b318b2e5a924cf1ce61a48841842082102),(1135,p 0x318c2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step10598 : Forces 16 158 12 [1,6,0,11,0,8,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10004 [(161,p 0x1f3d8b3e7a926572ce62649483c618830c2),(598,p 0x1f3d8b3262925d524e61e394834518828c2),(230,p 0x1f318b2e5a9255324e61e314824418820c2),(137,p 0xc630b94a4933c7398294a24318818c2)] ?_
  decide +kernel

theorem step10599 : Forces 16 158 12 [1,6,0,0,11,8,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10002 [(103,p 0x1f3d8b3e7a925d728e612728f3c618830c2),(103,p 0x1f3d8b3e62925d728e612728f34618830c2),(206,p 0x1f3d8b3662925d524e612728f34518828c2),(207,p 0x1f3d8b3662925d524e610728f34518828c2),(206,p 0x1f3d8b3262925d524e610728f34518828c2),(412,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step10600 : Forces 16 158 12 [1,6,0,0,0,8,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(351,p 0x1f3d8b3e7a9264b41c5a0c4d13c718838c2),(263,p 0x1f3d8b2e5a9254941c4a0c3cd2c418820c2),(263,p 0x1f358b2e5a9254941c4a0c3cd2c418820c2),(176,p 0x631854a5244a103491c318818c2),(175,p 0x631854a5244a102c91c318818c2)] ?_
  decide +kernel

theorem step10601 : Forces 16 158 12 [1,6,0,0,0,8,0,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 7 9 12 15 15 ?_
  decide +kernel

theorem step10602 : Forces 16 158 12 [1,6,0,0,0,8,0,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 8 10 12 15 15 ?_
  decide +kernel

theorem step10603 : Forces 16 158 12 [1,6,0,0,0,8,0,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5126 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step10596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10597⟩, step10598⟩, step10599⟩, True.intro⟩, step10600⟩, step10601⟩, True.intro⟩, step10602⟩, True.intro⟩, step10603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1966 : Forces 16 158 10 [1,6,0,0,0,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step5118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5119⟩, step5120⟩, step5121⟩, True.intro⟩, step5122⟩, step5123⟩, True.intro⟩, step5124⟩, True.intro⟩, step5125⟩, step5126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1967 : Forces 16 158 10 [1,6,0,0,0,8,0,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 833 [(15,p 0xf9ed61f7cf524cae51cc4cf3c618830c2),(21,p 0xf9ed61f6cc524baa51cc4cf34618830c2),(1,p 0xf9ed61f64c524baa51cc4cf34518828c2),(10,p 0xf9ed61f64c524aaa49cc3cd2c418820c2),(37,p 0xf9ed61b64b524aa649cc3cd2c418820c2),(10,p 0xf9ad61754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step5127 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524bae51cc4cf34618830c2),(4,p 0x7df6cc524baa49cc44f34518828c2),(4,p 0x7d95cb524aa641cc3cb24418820c2),(2,p 0x657294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5128 : Forces 16 158 11 [1,6,10,0,0,8,0,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5111ce7162108)] ?_
  decide +kernel

theorem step5129 : Forces 16 158 11 [1,6,0,10,0,8,0,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10005 [(233,p 0x3efbe7a926572ce62641483c618830c2),(232,p 0x3efb262925d524e61e394834518828c2),(233,p 0x3edae5a9255320e61e31482c418820c2),(232,p 0x3ecae5a9255320e61e31482c418820c2),(233,p 0x3ecae5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5130 : Forces 16 158 11 [1,6,0,0,10,8,0,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x3efbe6a925d528e612728f34618830c2),(1,p 0x3efb262925d524e612728f34518828c2),(1,p 0x195d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step5131 : Forces 16 158 11 [1,6,0,0,0,8,10,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(273,p 0x3efbe7a925cb41c5a0c4d33c718838c2),(68,p 0x3efbe7a925cb41c520c4cf3c618830c2),(137,p 0x3efb25a9254941c4a0c3cd24418820c2),(478,p 0x3edae5a9254941c4a0c3cd24418820c2),(273,p 0x65754a52442103491c318818c2),(170,p 0x195ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step5132 : Forces 16 158 11 [1,6,0,0,0,8,0,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 7 9 12 15 14 ?_
  decide +kernel

theorem step5133 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 8 10 12 15 14 ?_
  decide +kernel

theorem step10604 : Forces 16 158 12 [1,6,0,0,0,8,0,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10605 : Forces 16 158 12 [1,6,11,0,0,8,0,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 9999 [(378,p 0x1f3d8b3662925d524e62278c41852082902),(108,p 0x1f3d8b32629255324e61e68a41842082102),(271,p 0x1f398b2e5a9255324e61e68a41842082102),(108,p 0x1f398b2e5a9255320e61e68a41842082102),(324,p 0x1b318b2e5a924cf1ce61a48841842082102),(1135,p 0x318c2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step10606 : Forces 16 158 12 [1,6,0,11,0,8,0,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 9998 [(101,p 0x1f3d8b3e7a926572ce62649483c618830c2),(67,p 0x1f3d8b3e7a926572ce62641483c618830c2),(472,p 0x1f3d8b3262925d524e61e394834518828c2),(471,p 0x1f318b2e5a9255320e61e314824418820c2),(67,p 0xc630b94a4933c7398314a24318818c2)] ?_
  decide +kernel

theorem step10607 : Forces 16 158 12 [1,6,0,0,11,8,0,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10002 [(103,p 0x1f3d8b3e7a925d728e612728f3c618830c2),(103,p 0x1f3d8b3e62925d728e612728f34618830c2),(206,p 0x1f3d8b3662925d524e612728f34518828c2),(207,p 0x1f3d8b3662925d524e610728f34518828c2),(206,p 0x1f3d8b3262925d524e610728f34518828c2),(412,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step10608 : Forces 16 158 12 [1,6,0,0,0,8,11,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(351,p 0x1f3d8b3e7a9264b41c5a0c4d13c718838c2),(263,p 0x1f3d8b2e5a9254941c4a0c3cd2c418820c2),(263,p 0x1f358b2e5a9254941c4a0c3cd2c418820c2),(176,p 0x631854a5244a103491c318818c2),(175,p 0x631854a5244a102c91c318818c2)] ?_
  decide +kernel

theorem step10609 : Forces 16 158 12 [1,6,0,0,0,8,0,11,4,0,10,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a922d482649cc3cd2c418820c2),(1,p 0xa94a48739c59218c6),(1,p 0x739c59218c6)] ?_
  decide +kernel

theorem step10610 : Forces 16 158 12 [1,6,0,0,0,8,0,0,4,11,10,0,9,3,2] [] Required := by
  refine priced 9997 [(526,p 0x1f3d8b1ec50f624cae59cc4cf3c618830c2),(1053,p 0xc63099e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step10611 : Forces 16 158 12 [1,6,0,0,0,8,0,0,4,0,10,11,9,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5134 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step10604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10605⟩, step10606⟩, step10607⟩, True.intro⟩, step10608⟩, step10609⟩, True.intro⟩, step10610⟩, True.intro⟩, step10611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5135 : Forces 16 158 11 [1,6,0,0,0,8,0,0,4,0,0,10,9,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7ce524bae51cc4cf34618830c2),(488,p 0x1f64c524baa49cc44f34518828c2),(244,p 0x195cb524aa641cc3cb24418820c2),(244,p 0x1754a52499e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step1968 : Forces 16 158 10 [1,6,0,0,0,8,0,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step5127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5128⟩, step5129⟩, step5130⟩, True.intro⟩, step5131⟩, step5132⟩, True.intro⟩, step5133⟩, step5134⟩, step5135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step871 : Forces 16 158 9 [1,6,0,0,0,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1960⟩, step1961⟩, step1962⟩, True.intro⟩, step1963⟩, step1964⟩, True.intro⟩, step1965⟩, step1966⟩, step1967⟩, step1968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1969 : Forces 16 158 10 [1,6,0,0,0,0,8,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524b9683954cf34618830c2),(4,p 0x1f7df6cc524b94839344f34518828c2),(4,p 0x1f7d95cb524a9283913cb24418820c2),(2,p 0x1f657294a10840d2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
