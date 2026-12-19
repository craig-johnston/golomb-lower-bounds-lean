import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3039 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xf9ed61f7cc524bae51cc4cf34618830c2),(4,p 0xf9ed61f6cc524baa49cc44f34518828c2),(4,p 0xf9ed6195cb524aa641cc3cb24418820c2),(2,p 0x1ed697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6796 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,0,0,9,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0fbe62925d728e62678c41862083102),(4,p 0x7cf6b0fb662925d524e62278c41852082902),(4,p 0x7cf6b0cae5a9255320e61e58841842082102),(2,p 0xf6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step6797 : Forces 16 158 12 [1,3,10,11,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(127,p 0x3e7b587d9314932a9473131ca40e51862883142),(126,p 0x3e7b587d931492ea9473111ca40c51862883142),(253,p 0x3e7b587d931492e992730f18a40c51862883142),(127,p 0x3e7b586d931492e992730f18a40c51862883142),(1139,p 0x1f35ac32b94a493447398314a),(380,p 0x17294a2239ce),(126,p 0x294a2239ce),(380,p 0xa52839ce)] ?_
  decide +kernel

theorem step6798 : Forces 16 158 12 [1,3,10,0,11,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(316,p 0x3e7b587df354932a94730939478c41862083102),(105,p 0x3e7b587db31492ea94730939478c41862083102),(211,p 0x3e7b587d931492ea94730939478c41862083102),(105,p 0x3e7b587d931492ea92730939468c41862083102),(263,p 0x1f35ac32a94a4933c73982108),(263,p 0x3dad2ea94a4913c73982108),(158,p 0x1ad68b5ac89e39cc)] ?_
  decide +kernel

theorem step12235 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,0,0,9,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587df31492e5a0e29062678c41862083102),(4,p 0x3e7b587db31492e520e25062278c41852082902),(4,p 0x3e7b586572d492a4a0e21061e58841842082102),(2,p 0x3dad2e52942108162108)] ?_
  decide +kernel

theorem step12236 : Forces 16 158 13 [1,3,10,12,0,6,11,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x7cf6b0cb25a9254941c420c3c62902946)] ?_
  decide +kernel

theorem step12237 : Forces 16 158 13 [1,3,10,0,12,6,11,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(272,p 0x1f3dac3ef9aa4992d0714830a41488e41872083902),(136,p 0x1f3dac3ed98a497290714830941478c41862083102),(136,p 0x1f3dac3ed98a497290712830841478c41852082902),(136,p 0x1f3dac3ec98a497290712830841478c41852082902),(613,p 0xf6b4b94a5084202108),(680,p 0x6b5a5ca5284210)] ?_
  decide +kernel

theorem step12238 : Forces 16 158 13 [1,3,10,0,0,6,11,12,8,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(208,p 0x1f3dac3ef9aa48c5205a8e2d462a88e41872083902),(70,p 0x1f3dac3ec98a48b520528e29462678c41862083102),(1111,p 0x7cf6b0cae5a9229481e58841842082102),(625,p 0xb5ac294a)] ?_
  decide +kernel

theorem step12239 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,12,0,9,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x1f3dac3e7ad43569325a0e29062678e41872083902),(741,p 0x1f3dac3262d42d692a4a0e21061e58841842082102),(370,p 0xe6b45ad621081a2108)] ?_
  decide +kernel

theorem step12240 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,0,12,9,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x1f3dac1ed59f3d4932620e2d062688e41872083902),(371,p 0x1f3dac1ed59b31492e520e29062678c41862083102),(123,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(371,p 0x1f3dac1ed59931492a4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step12241 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 12 14 17 ?_
  decide +kernel

theorem step6799 : Forces 16 158 12 [1,3,10,0,0,6,11,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12236⟩, step12237⟩, True.intro⟩, True.intro⟩, step12238⟩, True.intro⟩, step12239⟩, step12240⟩, True.intro⟩, step12241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6800 : Forces 16 158 12 [1,3,10,0,0,6,0,11,8,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(353,p 0x3e7b587dd314918a41528e62678c41862083102),(294,p 0x3e7b587d9314916a41524e62268c41852082902),(177,p 0x3e7b586d92d4914a41320e61e58841842082102),(294,p 0x3e7b586572d4914a41320e61e58841842082102),(58,p 0x1f35ac32a94a4911ce61a2108),(59,p 0x1f35ac32a94a48f1ce61a2108)] ?_
  decide +kernel

theorem step6801 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,11,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0x3e7b587cf5a86ad265528e62678c41862083102),(109,p 0x3e7b587ce5a862d25d528e62678c41862083102),(109,p 0x3e7b587ce5a862d25d528e62278c41862083102),(108,p 0x3e7b587cd5a862d25d528e62278c41862083102),(544,p 0x3e7b5864c5a85ad255320e61e58841842082102),(217,p 0xe6b45ad644f1ce61a2108)] ?_
  decide +kernel

theorem step6802 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 10005 [(251,p 0x3e7b583dab3e6a9265728e62678c41862083102),(364,p 0x3e7b583dab3662925d524e62278c41862083102),(335,p 0x3e7b583dab32629255324e61e68841842082102),(84,p 0x6b5a44739c294a),(419,p 0x2239ce),(251,p 0x39ce)] ?_
  decide +kernel

theorem step6803 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,0,0,9,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0xfbe6a9265728e62688e41872083902),(28,p 0xfbe629265728e62678e41872083902),(15,p 0xfbe62925d728e62678e41872083902),(36,p 0xfbe62925d728e62678c41862083102),(12,p 0xfbe62925d728e62278c41862083102),(43,p 0xfb662925d728e62278c41862083102),(130,p 0xfb662925d524e62278c41862083102),(24,p 0xfb662925d524e62268c41862083102),(131,p 0xfb662925d524e62268c41852082902),(185,p 0xdb25a9255320e61e58a41852082902),(154,p 0xcb25a9255320e61e58841842082102),(131,p 0xcae5a9255320e61e58841842082102),(370,p 0xcae52924d11ce61a48841842082102),(1103,p 0x2e529444739c294a)] ?_
  decide +kernel

theorem step3040 : Forces 16 158 11 [1,3,10,0,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step6796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6797⟩, step6798⟩, True.intro⟩, step6799⟩, step6800⟩, True.intro⟩, step6801⟩, step6802⟩, True.intro⟩, step6803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3041 : Forces 16 158 11 [1,3,0,10,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x7cf6b0fb662925d528e622394834518828c2),(1,p 0x7cf6b0db25a9255320e61e31482c418820c2)] ?_
  decide +kernel

theorem step3042 : Forces 16 158 11 [1,3,0,0,10,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(540,p 0x7cf6b0fba629265528e612728f34618830c2),(49,p 0x7cf6b0fb662925d524e612728f34618830c2),(147,p 0x7cf6b0fb662925d524e610728f34518828c2),(17,p 0x7cf6b0fb2629255524e610728f34518828c2),(16,p 0x7cf6b0fb2629255524e610728d34518828c2),(148,p 0x3e7b5865529492688e73091c318818c2),(229,p 0x3e6b585d529492278e73091c318818c2)] ?_
  decide +kernel

theorem step3043 : Forces 16 158 11 [1,3,0,0,0,6,10,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x7cf6b0fbe6a925ca41c520c4cf34618830c2),(175,p 0x7cf6b0fb662925ca41c520c4cf34618830c2),(527,p 0x7cf6b0db25a9254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step3044 : Forces 16 158 11 [1,3,0,0,0,6,0,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(193,p 0x7cf6b0fbe6a9231482a51cc4cf34618830c2),(134,p 0x7cf6b0fb662922d482a51cc4cf34618830c2),(193,p 0x7cf6b0fb662922d482a51cc4cd34618830c2),(9,p 0x7cf6b0fb262922d482649cc3cd2c418820c2),(539,p 0x7cf6b0db25a9229482649cc3cd24418820c2),(18,p 0x7cf6b0cae529229482239cc34924418820c2),(64,p 0xf9ad61954a52439ce3491c318818c2)] ?_
  decide +kernel

theorem step3045 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(42,p 0x7cf6b0f9eb50f5a4cae51cc5513c718838c2),(338,p 0x7cf6b0f9eb50d5a4caa51cc4cf34618830c2),(84,p 0x7cf6b0f9cb50c5a4baa51cc4cf34618830c2),(506,p 0x7cf6b0c98b50b5a4aa641cc3cd24418820c2),(127,p 0x7cf6b0c96b50b5a4aa641cc3cb24418820c2),(127,p 0x1cd68b5ac89e39cc3491c318818c2),(126,p 0x739c18c6)] ?_
  decide +kernel

theorem step3046 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 10001 [(144,p 0x7cf6b07b567cd524cae51cc4cf34618830c2),(638,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(185,p 0x7cf6b07b5664c524aa649cc3cd24418820c2),(21,p 0x1f35ac14a513447398314a1c318818c2),(247,p 0x111ce70e18c4),(144,p 0x739c18c6)] ?_
  decide +kernel

theorem step3047 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,0,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b64b524aa641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1317 : Forces 16 158 10 [1,3,0,0,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step3039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3040⟩, step3041⟩, step3042⟩, True.intro⟩, step3043⟩, step3044⟩, True.intro⟩, step3045⟩, step3046⟩, True.intro⟩, step3047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3048 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524bae51cc4cf34618830c2),(4,p 0x7df6cc524baa49cc44f34518828c2),(4,p 0x7d95cb524aa641cc3cb24418820c2),(2,p 0x657294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3049 : Forces 16 158 11 [1,3,10,0,0,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step3050 : Forces 16 158 11 [1,3,0,10,0,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 42 [(1,p 0x3efbe6a925d728e626394834618830c2),(1,p 0x3efba62925d528e622394834618830c2),(1,p 0x3edae5a9255320e61e314824418820c2),(2,p 0x3ecae5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step3051 : Forces 16 158 11 [1,3,0,0,10,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step3052 : Forces 16 158 11 [1,3,0,0,0,6,10,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step6804 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62922d482e51cc4cf34618830c2),(4,p 0x3efb662922d482a49cc44f34518828c2),(4,p 0x3ecae5a9229482641cc3cb24418820c2),(2,p 0x195ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6805 : Forces 16 158 12 [1,3,11,0,0,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6806 : Forces 16 158 12 [1,3,0,11,0,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 10001 [(167,p 0x1f7df314916a41728e626414834618830c2),(111,p 0x1f7df314916a41728e626394834618830c2),(166,p 0x1f7dd314916a41528e626394834618830c2),(56,p 0x1f7db314916a41524e622394834518828c2),(111,p 0x1f7d92d4916a41324e62231482c418820c2),(556,p 0x1f6572d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6807 : Forces 16 158 12 [1,3,0,0,11,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(70,p 0x1f7df354918a41728e612729134618830c2),(211,p 0x1f7df314916a41728e612729134618830c2),(23,p 0x1f7df314916a41528e612729134618830c2),(47,p 0x1f7df314916a41528e612728f34618830c2),(304,p 0x1f7dd314916a41528e612728f34618830c2),(94,p 0x1f7592d4914a41324e610728d24418820c2),(93,p 0xfb2b94a48a520890730b1c318818c2),(433,p 0x657294a0e73891c318818c2)] ?_
  decide +kernel

theorem step6808 : Forces 16 158 12 [1,3,0,0,0,6,11,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 9998 [(408,p 0x1f7df314916a40b51c528c4cf34618830c2),(204,p 0x7db5cb524529044f24418820c2),(612,p 0x7d95cb52452903cb24418820c2),(205,p 0x195ca52869218c6)] ?_
  decide +kernel

theorem step6809 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,11,0,0,9,5,2] [] Required := by
  refine priced 9996 [(444,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(223,p 0xfb25ad42d692641cc3cd24418820c2),(333,p 0xfb25ad42d692641cc34d24418820c2),(111,p 0x6d72d6a2239cc3491c318818c2),(111,p 0x6572d6a1e39cc3491c318818c2),(222,p 0x64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step12242 : Forces 16 158 13 [1,3,0,0,0,6,0,10,8,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12243 : Forces 16 158 13 [1,3,12,0,0,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12244 : Forces 16 158 13 [1,3,0,12,0,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine priced 10002 [(233,p 0xf9ec59f354918a41728e626414834618830c2),(267,p 0xf9ec59b314916a41528e626394834618830c2),(100,p 0xf9ac5972d4914a41324e61e314824418820c2),(133,p 0xf9ac5972d4914a41320e61a314824418820c2),(434,p 0xf98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12245 : Forces 16 158 13 [1,3,0,0,12,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step12246 : Forces 16 158 13 [1,3,0,0,0,6,12,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step12247 : Forces 16 158 13 [1,3,0,0,0,6,0,10,8,12,11,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12248 : Forces 16 158 13 [1,3,0,0,0,6,0,10,8,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6810 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step12242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12243⟩, step12244⟩, step12245⟩, True.intro⟩, step12246⟩, True.intro⟩, True.intro⟩, step12247⟩, True.intro⟩, step12248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6811 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,0,0,11,9,5,2] [] Required := by
  refine priced 10001 [(319,p 0xfba62922d482a51cc4d134618830c2),(53,p 0xfb25a9229482649cc44d24418820c2),(373,p 0xfb25a9229482641cc3cd24418820c2),(53,p 0xdae529229482641cc3cd24418820c2),(106,p 0xcae529229482641cc3cd24318818c2),(639,p 0xcae529229482239cc34b24318818c2),(106,p 0xcae529229482239cc34b1c318818c2)] ?_
  decide +kernel

theorem step3053 : Forces 16 158 11 [1,3,0,0,0,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step6804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6805⟩, step6806⟩, step6807⟩, True.intro⟩, step6808⟩, True.intro⟩, True.intro⟩, step6809⟩, step6810⟩, step6811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3054 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10006 [(31,p 0x3ef9eb50f5a4cae59cc4d13c718838c2),(16,p 0x3ef9eb50f5a4cae59cc4cf3c618830c2),(62,p 0x3ef9eb50e5a4cae59cc4cf34618830c2),(124,p 0x3ef9eb50d5a4bae51cc4cf34618830c2),(109,p 0x3ef9eb50d5a4baa51cc4cf34618830c2),(125,p 0x3ef9eb50d5a4baa51cc44f34618830c2),(591,p 0x3ec96b50b5a4aa641cc3cd24418820c2),(248,p 0x195cb5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step6812 : Forces 16 158 12 [1,3,0,0,0,6,0,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6813 : Forces 16 158 12 [1,3,11,0,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step12249 : Forces 16 158 13 [1,3,0,11,0,6,0,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step12250 : Forces 16 158 13 [1,3,12,11,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12251 : Forces 16 158 13 [1,3,0,11,12,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(435,p 0xf9ec59f31492eb94730939439c834618830c2),(217,p 0xf9ec59b31492ea92730839439c834618830c2),(218,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step12252 : Forces 16 158 13 [1,3,0,11,0,6,12,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(230,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(153,p 0xf9ec59b31492e520e290622394834618830c2),(537,p 0xf9ac5972d492a4a0e21061e314824418820c2),(229,p 0xf98c5972d492a4a0e21061e314824418820c2),(39,p 0xc630b94a488420294a1c318818c2)] ?_
  decide +kernel

theorem step17355 : Forces 16 158 14 [1,3,0,11,0,6,0,12,8,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17356 : Forces 16 158 14 [1,3,13,11,0,6,0,12,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17357 : Forces 16 158 14 [1,3,0,11,13,6,0,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(370,p 0x7cf62cf9aa48b520a94730939441c834618830c2),(371,p 0x7cf62cd98a48b520a92730939439c834618830c2),(370,p 0x1ac61529491e39cc1c318818c2),(370,p 0xa52839ce)] ?_
  decide +kernel

theorem step17358 : Forces 16 158 14 [1,3,0,11,0,6,13,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17359 : Forces 16 158 14 [1,3,0,11,0,6,0,12,8,13,10,0,9,5,2] [] Required := by
  refine priced 10003 [(385,p 0x3e7b163d8a1ac49728e626414834618830c2),(128,p 0x3e7b16358a18c49528e622394834618830c2),(641,p 0xf98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step17360 : Forces 16 158 14 [1,3,0,11,0,6,0,12,8,0,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12253 : Forces 16 158 13 [1,3,0,11,0,6,0,12,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17356⟩, True.intro⟩, step17357⟩, True.intro⟩, step17358⟩, True.intro⟩, True.intro⟩, step17359⟩, True.intro⟩, step17360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17361 : Forces 16 158 14 [1,3,0,11,0,6,0,0,8,12,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125d728e626394834618830c2),(4,p 0xf9ec58d62863125d524e622394834518828c2),(4,p 0x3e631655320e61e294824418820c2),(2,p 0x631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step17362 : Forces 16 158 14 [1,3,13,11,0,6,0,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17363 : Forces 16 158 14 [1,3,0,11,13,6,0,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step17364 : Forces 16 158 14 [1,3,0,11,0,6,13,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(417,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(416,p 0x1f358b2a4a0e21061e314824418820c2),(417,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step17365 : Forces 16 158 14 [1,3,0,11,0,6,0,13,8,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(385,p 0x7cf62c7b143d8918c4172ce626414834618830c2),(128,p 0x3e7b163d8a1ac49728e622394834618830c2),(128,p 0xf98c59320e61a314824418820c2),(1026,p 0x63183c7398314a1c318818c2)] ?_
  decide +kernel

theorem step17366 : Forces 16 158 14 [1,3,0,11,0,6,0,0,8,12,10,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step12254 : Forces 16 158 13 [1,3,0,11,0,6,0,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17362⟩, True.intro⟩, step17363⟩, True.intro⟩, step17364⟩, step17365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12255 : Forces 16 158 13 [1,3,0,11,0,6,0,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step6814 : Forces 16 158 12 [1,3,0,11,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12250⟩, True.intro⟩, step12251⟩, True.intro⟩, step12252⟩, step12253⟩, True.intro⟩, step12254⟩, True.intro⟩, step12255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6815 : Forces 16 158 12 [1,3,0,0,11,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(174,p 0x1f3d8b3e6a925d728e612728f34618830c2),(217,p 0x1f3d8b3e62925d728e612728f34618830c2),(174,p 0x1f3d8b3e62925d528e612728f34618830c2),(131,p 0x1f3d8b3662925d524e612728f34618830c2),(87,p 0x1f3d8b2e5a9255324e610728d2c418820c2),(347,p 0x6318294a2678e73091c318818c2)] ?_
  decide +kernel

theorem step12256 : Forces 16 158 13 [1,3,0,0,0,6,11,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step12257 : Forces 16 158 13 [1,3,12,0,0,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12258 : Forces 16 158 13 [1,3,0,12,0,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(230,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(153,p 0xf9ec59b31492e520e290622394834618830c2),(537,p 0xf9ac5972d492a4a0e21061e314824418820c2),(229,p 0xf98c5972d492a4a0e21061e314824418820c2),(39,p 0xc630b94a488420294a1c318818c2)] ?_
  decide +kernel

theorem step12259 : Forces 16 158 13 [1,3,0,0,12,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 5001 [(294,p 0xf9ec59f31492e5a0e290612828f34618830c2),(59,p 0xf9ec5992d492e4a0e250610828f2c518828c2),(59,p 0xf9ec5972d492a4a0e250610828d2c418820c2),(176,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step12260 : Forces 16 158 13 [1,3,0,0,0,6,11,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(388,p 0xf9ec59f354916a40b51c528c4d134618830c2),(51,p 0xf9ec5992d4916a40a51c528c4d134618830c2),(129,p 0x3e7b165cb524529044d24418820c2),(586,p 0x3e63165cb52452903cb24418820c2),(147,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step12261 : Forces 16 158 13 [1,3,0,0,0,6,11,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 9998 [(308,p 0xf9ec58f6287b1264b41c5a0c4d13c618830c2),(307,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(308,p 0xc6304a102c91c318818c2),(462,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step12262 : Forces 16 158 13 [1,3,0,0,0,6,11,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step6816 : Forces 16 158 12 [1,3,0,0,0,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12257⟩, step12258⟩, step12259⟩, True.intro⟩, True.intro⟩, step12260⟩, True.intro⟩, step12261⟩, True.intro⟩, step12262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12263 : Forces 16 158 13 [1,3,0,0,0,6,0,11,8,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12264 : Forces 16 158 13 [1,3,12,0,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step17367 : Forces 16 158 14 [1,3,0,12,0,6,0,11,8,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17368 : Forces 16 158 14 [1,3,13,12,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17369 : Forces 16 158 14 [1,3,0,12,13,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step17370 : Forces 16 158 14 [1,3,0,12,0,6,13,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step17371 : Forces 16 158 14 [1,3,0,12,0,6,0,11,8,13,10,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x7cf62c7b14358918c41728e626414834618830c2),(476,p 0xf98c59320e61a314824418820c2),(477,p 0x63183c7398314a1c318818c2)] ?_
  decide +kernel

theorem step17372 : Forces 16 158 14 [1,3,0,12,0,6,0,11,8,0,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12265 : Forces 16 158 13 [1,3,0,12,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17368⟩, True.intro⟩, step17369⟩, True.intro⟩, step17370⟩, True.intro⟩, True.intro⟩, step17371⟩, True.intro⟩, step17372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12266 : Forces 16 158 13 [1,3,0,0,12,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(421,p 0xf9ec59f314916a41728e612728f34618830c2),(211,p 0xf9ec59b314916a41528e612728f34618830c2),(210,p 0xf9ec5992d4916a41324e610728d2c418820c2),(316,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step12267 : Forces 16 158 13 [1,3,0,0,0,6,12,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(388,p 0xf9ec59f354916a40b51c528c4d134618830c2),(51,p 0xf9ec5992d4916a40a51c528c4d134618830c2),(129,p 0x3e7b165cb524529044d24418820c2),(586,p 0x3e63165cb52452903cb24418820c2),(147,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step12268 : Forces 16 158 13 [1,3,0,0,0,6,0,11,8,12,10,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12269 : Forces 16 158 13 [1,3,0,0,0,6,0,11,8,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6817 : Forces 16 158 12 [1,3,0,0,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12264⟩, step12265⟩, step12266⟩, True.intro⟩, step12267⟩, True.intro⟩, True.intro⟩, step12268⟩, True.intro⟩, step12269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6818 : Forces 16 158 12 [1,3,0,0,0,6,0,0,8,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(136,p 0x1f3d8b1ec50f624cae51cc4cf34618830c2),(408,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(136,p 0x1f3d8b1ec50c624bae51cc44f34618830c2),(544,p 0xc63099e39cc2c91c318818c2),(69,p 0x318c2239ce2c91c318818c2),(136,p 0x739c2108)] ?_
  decide +kernel

theorem step6819 : Forces 16 158 12 [1,3,0,0,0,6,0,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3055 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step6812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6813⟩, step6814⟩, step6815⟩, True.intro⟩, step6816⟩, step6817⟩, True.intro⟩, step6818⟩, True.intro⟩, step6819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3056 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b64b524aa641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1318 : Forces 16 158 10 [1,3,0,0,0,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step3048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3049⟩, step3050⟩, step3051⟩, True.intro⟩, step3052⟩, step3053⟩, True.intro⟩, step3054⟩, step3055⟩, step3056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
