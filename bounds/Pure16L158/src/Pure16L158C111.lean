import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3813 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xf9ed61f7cc524bae51cc4cf34618830c2),(4,p 0xf9ed61f6cc524baa49cc44f34518828c2),(4,p 0xf9ed6195cb524aa641cc3cb24418820c2),(2,p 0x1ed697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8285 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0fbe62925d728e62678c41862083102),(4,p 0x7cf6b0fb662925d524e62278c41852082902),(4,p 0x7cf6b0cae5a9255320e61e58841842082102),(2,p 0xf6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step8286 : Forces 16 158 12 [1,3,10,11,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 99 [(5,p 0x3e7b587d931492ea92730f1ca40c51862883142),(3,p 0xf9ed61964b524aa641cc3c62902946),(3,p 0x7cf6b0cae5a9255320e61e2948),(3,p 0x7cf6b0cae5a925531ce61a2948),(6,p 0xa52839ce)] ?_
  decide +kernel

theorem step8287 : Forces 16 158 12 [1,3,10,0,11,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10004 [(155,p 0x3e7b587df354932b94730939478c41862083102),(67,p 0x3e7b587df35492ea94730939478c41862083102),(443,p 0x3e7b587db31492ea94730939478c41862083102),(67,p 0x3e7b587db31492ea92730939478c41862083102),(488,p 0x1f35ac32a94a4933c73982108),(66,p 0x1ad68a52839ce)] ?_
  decide +kernel

theorem step13879 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,0,0,9,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587df31492e5a0e29062678c41862083102),(4,p 0x3e7b587db31492e520e25062278c41852082902),(4,p 0x3e7b586572d492a4a0e21061e58841842082102),(2,p 0x3dad2e52942108162108)] ?_
  decide +kernel

theorem step13880 : Forces 16 158 13 [1,3,10,12,0,8,11,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x1f3dac3ec98a497290712830f1ca40c51862882942),(527,p 0x3e7b586592d492a4a0e25061e3148),(526,p 0x1f35ac32b94a49321071a2948),(526,p 0x2e5294)] ?_
  decide +kernel

theorem step13881 : Forces 16 158 13 [1,3,10,0,12,8,11,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x1f3dac3ef9ea4992d0714830a41478e41872083902),(250,p 0x1f3dac3ef9aa497290714830941478e41862083102),(361,p 0x1f3dac3ed98a497290714830941478c41862083102),(473,p 0x7cd6b0caa52924c841c2108)] ?_
  decide +kernel

theorem step13882 : Forces 16 158 13 [1,3,10,0,0,8,11,12,6,0,0,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f3dac3ec98a48c520528e29462678c41862083102),(2,p 0x7cf6b0cb25a9229481e58841842082102),(2,p 0x7cf6b0cae5a9229481e58841842082102),(3,p 0xb5ac294a)] ?_
  decide +kernel

theorem step13883 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,12,0,9,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x1f3dac3e7ad43d69325a0e29062678e41872083902),(162,p 0x1f3dac3e7ad435692e520e29062678e41862083102),(107,p 0x1f3dac3e62d431692e520e29062678c41862083102),(753,p 0x1f3dac3262d42d692a4a0e21061e58841842082102),(322,p 0x294a)] ?_
  decide +kernel

theorem step13884 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,0,12,9,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step13885 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8288 : Forces 16 158 12 [1,3,10,0,0,8,11,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13880⟩, step13881⟩, True.intro⟩, True.intro⟩, step13882⟩, True.intro⟩, step13883⟩, step13884⟩, True.intro⟩, step13885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8289 : Forces 16 158 12 [1,3,10,0,0,8,0,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(260,p 0x3e7b587db314918a41528e62668c41862083102),(130,p 0x3e7b587d9314916a41524e62668c41852082902),(259,p 0x3e7b587d9314916a41524e62268a41852082902),(130,p 0x3e7b587d9314916a41524e61e68a41852082902),(390,p 0x3e7b586572d4914a41320e61e58841842082102),(130,p 0xf6b4baa52921ce71a2108)] ?_
  decide +kernel

theorem step8290 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 9997 [(263,p 0x3e7b587cf5a86ad265528e62678c41862083102),(263,p 0x3e7b587cd5a862d25d528e62278c41862083102),(439,p 0x3e7b5864c5a85ad255320e61e58841842082102),(175,p 0x3e7b5864c5a85ad25531ce61e58841842082102),(88,p 0xf6b45ad64cf1ce61a2108),(263,p 0x739c294a)] ?_
  decide +kernel

theorem step8291 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 10000 [(142,p 0x3e7b583dab3e6a9265728e62678c41862083102),(427,p 0x3e7b583dab3662925d524e62278c41852082902),(237,p 0x3e7b583dab3262925d524e62268a41852082902),(189,p 0x3e7b583dab32629255324e61e68a41842082102),(48,p 0x6b5a44739c294a),(379,p 0x39ce)] ?_
  decide +kernel

theorem step8292 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,0,0,9,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0xfbe6a9265728e62688e41872083902),(28,p 0xfbe629265728e62678e41872083902),(15,p 0xfbe62925d728e62678e41872083902),(36,p 0xfbe62925d728e62678c41862083102),(12,p 0xfbe62925d728e62278c41862083102),(43,p 0xfb662925d728e62278c41862083102),(130,p 0xfb662925d524e62278c41862083102),(24,p 0xfb662925d524e62268c41862083102),(131,p 0xfb662925d524e62268c41852082902),(185,p 0xdb25a9255320e61e58a41852082902),(154,p 0xcb25a9255320e61e58841842082102),(131,p 0xcae5a9255320e61e58841842082102),(370,p 0xcae52924d11ce61a48841842082102),(1103,p 0x2e529444739c294a)] ?_
  decide +kernel

theorem step3814 : Forces 16 158 11 [1,3,10,0,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step8285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8286⟩, step8287⟩, True.intro⟩, step8288⟩, step8289⟩, True.intro⟩, step8290⟩, step8291⟩, True.intro⟩, step8292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3815 : Forces 16 158 11 [1,3,0,10,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b0fb662925d524e622394834518828c2),(1,p 0x7cf6b0cb25a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step3816 : Forces 16 158 11 [1,3,0,0,10,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(271,p 0x7cf6b0fbe6a9265528e612728f34618830c2),(418,p 0x7cf6b0fb662925d528e612728f34618830c2),(42,p 0x7cf6b0fb262925d524e612728d34518828c2),(292,p 0x7cf6b0cae52924d11ce60e728b1c318818c2),(42,p 0x3e6b585d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step8293 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0fbe62925cb41c520c4cf34618830c2),(4,p 0x7cf6b0fb662925ca41c4a0c44f34518828c2),(4,p 0x7cf6b0cae5a9254941c420c3cb24418820c2),(2,p 0x7b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step13886 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,0,0,9,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587df31492e5a0e29062678c41862083102),(4,p 0x3e7b587db31492e520e25062278c41852082902),(4,p 0x3e7b586572d492a4a0e21061e58841842082102),(2,p 0x3dad2e52942108162108)] ?_
  decide +kernel

theorem step13887 : Forces 16 158 13 [1,3,11,12,0,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x1f3dac3ec98a497290712830f1ca40c51862882942),(527,p 0x3e7b586592d492a4a0e25061e3148),(526,p 0x1f35ac32b94a49321071a2948),(526,p 0x2e5294)] ?_
  decide +kernel

theorem step13888 : Forces 16 158 13 [1,3,11,0,12,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x1f3dac3ef9ea4992d0714830a41478e41872083902),(250,p 0x1f3dac3ef9aa497290714830941478e41862083102),(361,p 0x1f3dac3ed98a497290714830941478c41862083102),(473,p 0x7cd6b0caa52924c841c2108)] ?_
  decide +kernel

theorem step13889 : Forces 16 158 13 [1,3,11,0,0,8,10,12,6,0,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step13890 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,12,0,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step13891 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,0,12,9,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step13892 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,0,0,9,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step8294 : Forces 16 158 12 [1,3,11,0,0,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13887⟩, step13888⟩, True.intro⟩, True.intro⟩, step13889⟩, True.intro⟩, step13890⟩, step13891⟩, True.intro⟩, step13892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8295 : Forces 16 158 12 [1,3,0,11,0,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0x3e7b587df3d4932620e2d062641483c718838c2),(303,p 0x3e7b587d931492a520e25062239482c518828c2),(151,p 0x3e7b586d931492a4a0e25061e31482c418820c2),(303,p 0x3e7b586d92d492a4a0e21061e31482c418820c2),(152,p 0x3e7b586592d492a4a0e21061e314824418820c2),(151,p 0x3e7b586572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8296 : Forces 16 158 12 [1,3,0,0,11,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10005 [(299,p 0x3e7b587df3d49325a0e29061482913c718838c2),(447,p 0x3e7b587d931492a520e250612828f2c518828c2),(150,p 0xf9ed6195ca524990838b1c318818c2),(149,p 0x3e6b585d529491284091c318818c2)] ?_
  decide +kernel

theorem step8297 : Forces 16 158 12 [1,3,0,0,0,8,10,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 9995 [(93,p 0x3e7b587df3d4918a40c51c628c55344718838c2),(281,p 0x3e7b587d9314916a40a51c528c4cf34518828c2),(467,p 0xf9ed61b64b524529044d24418820c2),(467,p 0xf9ed6195cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step8298 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 10006 [(208,p 0x3e7b587cf5a87ad264b41c520c5513c718838c2),(209,p 0x3e7b587cf5a87ad264b41c520c4cf3c718838c2),(625,p 0x3e7b5864b5a85ad254941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step8299 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 9995 [(76,p 0x3e7b583dab3e7a9264c41c5a0c5533c718838c2),(77,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(534,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(76,p 0x3e7b583dab3262925ca41c4a0c44d2c418820c2),(229,p 0x3e7b583dab32629254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step8300 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step3817 : Forces 16 158 11 [1,3,0,0,0,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step8293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8294⟩, step8295⟩, step8296⟩, True.intro⟩, True.intro⟩, step8297⟩, True.intro⟩, step8298⟩, step8299⟩, True.intro⟩, step8300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3818 : Forces 16 158 11 [1,3,0,0,0,8,0,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(105,p 0x7cf6b0fbe6a9231482e51cc4d134618830c2),(251,p 0x7cf6b0fb6629231482a51cc4cd34618830c2),(42,p 0x7cf6b0fb262922d482a49cc4cd34518828c2),(357,p 0x7cf6b0fb262922d482a49cc44d2c518828c2),(21,p 0x7cf6b0db25a9229482649cc3cd24418820c2),(188,p 0x7cf6b0cae529229482641cc34d24418820c2),(210,p 0x7cf6b0cae529229482641cc34b24318818c2)] ?_
  decide +kernel

theorem step3819 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 10001 [(131,p 0x7cf6b0f9eb50f5a4cae51cc5513c718838c2),(261,p 0x7cf6b0f9eb50d5a4caa51cc4cf34618830c2),(33,p 0x7cf6b0f9ab50c5a4baa51cc4cf34618830c2),(588,p 0x7cf6b0c98b50b5a4aa641cc3cd24418820c2),(65,p 0x7cf6b0c98b50b5a4aa641cc3cb24418820c2),(98,p 0xf9ad60b5ac99e39cc3491c318818c2)] ?_
  decide +kernel

theorem step3820 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,0,10,9,0,5,2] [] Required := by
  refine priced 9999 [(34,p 0x7cf6b07b567cf524cb259cc4cf3c618830c2),(11,p 0x7cf6b07b566cc524baa49cc4cf34518828c2),(762,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(11,p 0x7cf6b07b5664c524baa49cc44d24418820c2),(159,p 0x7cf6b07b5664c524baa49cc3cd24418820c2),(57,p 0x1f35ac14a513447398314a1c318818c2),(171,p 0x739c18c6)] ?_
  decide +kernel

theorem step3821 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,0,0,9,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7cd524caa51cc4cf34618830c2),(2,p 0x1d64b524aa641cc3cd24418820c2),(1,p 0x195ca524aa641cc3cd24418820c2),(1,p 0x1754a52499e39cc34b1c318818c2)] ?_
  decide +kernel

theorem step1527 : Forces 16 158 10 [1,3,0,0,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step3813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3814⟩, step3815⟩, step3816⟩, True.intro⟩, step3817⟩, step3818⟩, True.intro⟩, step3819⟩, step3820⟩, True.intro⟩, step3821⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
