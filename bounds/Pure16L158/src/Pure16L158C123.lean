import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3939 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8565 : Forces 16 158 12 [1,3,10,0,0,9,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step8566 : Forces 16 158 12 [1,3,10,11,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x3ef9ec59931492ea92730f1ca40c51862883142),(667,p 0x7df318b2e5a9255320e61e2948),(667,p 0x7d9318b2e5a924d11ce61a2948)] ?_
  decide +kernel

theorem step8567 : Forces 16 158 12 [1,3,10,0,11,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x3ef9ec59b31492ea92730939478c41862083102),(263,p 0x3ef9ec59931492ea92730839468a41852082902),(790,p 0x1f64c62cb94a4933c73982108)] ?_
  decide +kernel

theorem step14222 : Forces 16 158 13 [1,3,10,0,0,9,11,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step14223 : Forces 16 158 13 [1,3,10,12,0,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step14224 : Forces 16 158 13 [1,3,10,0,12,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a497290712830941478c41862082902),(1,p 0x1f64c62cb94a4894202108)] ?_
  decide +kernel

theorem step14225 : Forces 16 158 13 [1,3,10,0,0,9,11,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(381,p 0x1f7cf62cc98a48b5205a8e29462678c41862083102),(286,p 0xfbe7b1664c5245a9029472268a41842082102),(571,p 0x7df318b2e5a9229481e58841842082102),(191,p 0x3ec98c59529491a2108),(95,p 0x6318)] ?_
  decide +kernel

theorem step14226 : Forces 16 158 13 [1,3,10,0,0,9,11,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step14227 : Forces 16 158 13 [1,3,10,0,0,9,11,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14228 : Forces 16 158 13 [1,3,10,0,0,9,11,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step8568 : Forces 16 158 12 [1,3,10,0,0,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14223⟩, step14224⟩, True.intro⟩, True.intro⟩, step14225⟩, True.intro⟩, step14226⟩, True.intro⟩, step14227⟩, step14228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8569 : Forces 16 158 12 [1,3,10,0,0,9,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(284,p 0x3ef9ec59b314918a41728e62678c41862083102),(567,p 0x3ef9ec599314916a41524e62268a41852082902),(142,p 0x3ed98c5972d4914a41320e61a58841842082102),(496,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step8570 : Forces 16 158 12 [1,3,10,0,0,9,0,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 9998 [(118,p 0x3ef9ec58f6287b126572ce62678e41872083902),(166,p 0x3ef9ec58f62873126572ce62678c41862083102),(332,p 0x3ef9ec58f62863125d728e62678c41862083102),(71,p 0xfb263165511ce61a48841842082102),(237,p 0xfb263164cf1ce61a48841842082102),(71,p 0x3ec98c5933c73986922106),(261,p 0x3e63184cf1ce6162108)] ?_
  decide +kernel

theorem step8571 : Forces 16 158 12 [1,3,10,0,0,9,0,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 10000 [(142,p 0x3e7b583dab3e6a9265728e62678c41862083102),(427,p 0x3e7b583dab3662925d524e62278c41852082902),(237,p 0x3e7b583dab3262925d524e62268a41852082902),(189,p 0x3e7b583dab32629255324e61e68a41842082102),(48,p 0x6b5a44739c294a),(379,p 0x39ce)] ?_
  decide +kernel

theorem step8572 : Forces 16 158 12 [1,3,10,0,0,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5111ce7162108)] ?_
  decide +kernel

theorem step3940 : Forces 16 158 11 [1,3,10,0,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8566⟩, step8567⟩, True.intro⟩, step8568⟩, step8569⟩, True.intro⟩, step8570⟩, True.intro⟩, step8571⟩, step8572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8573 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e626394834618830c2),(4,p 0x7df3d8b3662925d524e622394834518828c2),(4,p 0x7df318b2e5a9255320e61e294824418820c2),(2,p 0x7cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8574 : Forces 16 158 12 [1,3,11,10,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x3ef9ec59931492ea92730f1ca40c51862883142),(667,p 0x7df318b2e5a9255320e61e2948),(667,p 0x7d9318b2e5a924d11ce61a2948)] ?_
  decide +kernel

theorem step8575 : Forces 16 158 12 [1,3,0,10,11,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x3ef9ec59f31492eb94730939439c834618830c2),(128,p 0x3ef9ec59b31492ea92730839439c834618830c2),(256,p 0x3ef9ec59b31492ea92730839439c834518828c2),(128,p 0x3ef9ac5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step8576 : Forces 16 158 12 [1,3,0,10,0,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(170,p 0x3ef9ec59f3d49325a0e2d062649483c718838c2),(49,p 0x3ef9ec59931492e520e250622394834618830c2),(535,p 0x3ef9ec59931492e520e25061e39482c518828c2),(146,p 0x3ef9ac5972d492a4a0e25061e314824418820c2),(195,p 0x1f64c62cb96a49325071a294824418820c2)] ?_
  decide +kernel

theorem step8577 : Forces 16 158 12 [1,3,0,10,0,9,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(210,p 0x3ef9ec59f354918a41728e626414834618830c2),(89,p 0x3ef9ec59b314916a41728e626394834618830c2),(300,p 0x3ef9ec599314916a41524e622394834518828c2),(30,p 0x3ef9ac5972d4916a41324e61e314824418820c2),(539,p 0x3ef98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step8578 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(145,p 0x3ef9ec58f6287b126572ce62641483c718838c2),(145,p 0x3ef9ec58f6287b126572ce626394834618830c2),(290,p 0x3ef9ec58f62863125d728e626394834618830c2),(145,p 0xfb6631655320e61a294824418820c2),(289,p 0xfb663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step8579 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x3e7b583dab3662925d524e622394834518828c2),(257,p 0x3e7b583dab3262925d524e61e31482c418820c2)] ?_
  decide +kernel

theorem step14229 : Forces 16 158 13 [1,3,0,10,0,9,0,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14230 : Forces 16 158 13 [1,3,12,10,0,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14231 : Forces 16 158 13 [1,3,0,10,12,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18576 : Forces 16 158 14 [1,3,0,10,0,9,12,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18577 : Forces 16 158 14 [1,3,13,10,0,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18578 : Forces 16 158 14 [1,3,0,10,13,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18579 : Forces 16 158 14 [1,3,0,10,0,9,12,13,6,0,8,0,11,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18580 : Forces 16 158 14 [1,3,0,10,0,9,12,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18581 : Forces 16 158 14 [1,3,0,10,0,9,12,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14232 : Forces 16 158 13 [1,3,0,10,0,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step18576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18577⟩, True.intro⟩, step18578⟩, True.intro⟩, True.intro⟩, step18579⟩, True.intro⟩, step18580⟩, True.intro⟩, step18581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14233 : Forces 16 158 13 [1,3,0,10,0,9,0,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step14234 : Forces 16 158 13 [1,3,0,10,0,9,0,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14235 : Forces 16 158 13 [1,3,0,10,0,9,0,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8580 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step14229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14230⟩, True.intro⟩, step14231⟩, True.intro⟩, step14232⟩, step14233⟩, True.intro⟩, step14234⟩, True.intro⟩, step14235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3941 : Forces 16 158 11 [1,3,0,10,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8574⟩, True.intro⟩, step8575⟩, True.intro⟩, step8576⟩, step8577⟩, True.intro⟩, step8578⟩, True.intro⟩, step8579⟩, step8580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3942 : Forces 16 158 11 [1,3,0,0,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(263,p 0x7df3d8b3e6a925d728e612728f34618830c2),(132,p 0x7df3d8b3e62925d728e612728f34618830c2),(307,p 0x7df3d8b3662925d524e612728f34618830c2),(87,p 0x7df3d8b3662925d524e612728f2c518828c2),(264,p 0xf98c60a52899e39cc1c318818c2)] ?_
  decide +kernel

theorem step8581 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14236 : Forces 16 158 13 [1,3,11,0,0,9,10,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step14237 : Forces 16 158 13 [1,3,11,12,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step14238 : Forces 16 158 13 [1,3,11,0,12,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a497290712830941478c41862082902),(1,p 0x1f64c62cb94a4894202108)] ?_
  decide +kernel

theorem step14239 : Forces 16 158 13 [1,3,11,0,0,9,10,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(381,p 0x1f7cf62cc98a48b5205a8e29462678c41862083102),(286,p 0xfbe7b1664c5245a9029472268a41842082102),(571,p 0x7df318b2e5a9229481e58841842082102),(191,p 0x3ec98c59529491a2108),(95,p 0x6318)] ?_
  decide +kernel

theorem step14240 : Forces 16 158 13 [1,3,11,0,0,9,10,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 5002 [(230,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(115,p 0xfbe6316318a2a4a0e21061e58841842082102),(115,p 0x7d9318b2a4a0e21061e58841842082102),(172,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step14241 : Forces 16 158 13 [1,3,11,0,0,9,10,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step14242 : Forces 16 158 13 [1,3,11,0,0,9,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8582 : Forces 16 158 12 [1,3,11,0,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14237⟩, step14238⟩, True.intro⟩, True.intro⟩, step14239⟩, True.intro⟩, step14240⟩, True.intro⟩, step14241⟩, step14242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14243 : Forces 16 158 13 [1,3,0,11,0,9,10,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290626394834618830c2),(4,p 0x3ef9ec59b31492e520e250622394834518828c2),(4,p 0x3ef98c5972d492a4a0e21061e294824418820c2),(2,p 0x1f318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14244 : Forces 16 158 13 [1,3,12,11,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step14245 : Forces 16 158 13 [1,3,0,11,12,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0x1f7cf62cf98a4972d0714830941442083c718838c2),(172,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(107,p 0xfbe7b166cc524b96838a4184a0a34618830c2),(366,p 0xfbe7b166cc524b948389418420a34518828c2),(107,p 0xfbe7b1664c524b948389418420a34518828c2),(43,p 0x3ec98c5972d4926420e2c418820c2)] ?_
  decide +kernel

theorem step14246 : Forces 16 158 13 [1,3,0,11,0,9,10,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x1f7cf62cf98a48b5205a8e294626394834618830c2),(1,p 0xfbe7b166cc5245a90294722394834518828c2),(1,p 0x7df318b2e5a9229481e314824418820c2),(1,p 0x7df318b2e5a9229481e294824418820c2)] ?_
  decide +kernel

theorem step14247 : Forces 16 158 13 [1,3,0,11,0,9,10,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 9996 [(526,p 0x1f7cf62c7b143d89325a0e2d062639483c718838c2),(88,p 0xfbe6316318a2a4a0e21061a294824418820c2),(263,p 0x7d9318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step14248 : Forces 16 158 13 [1,3,0,11,0,9,10,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 10001 [(812,p 0x1f3dac1ed59b31492e520e250622394834518828c2),(74,p 0x1f3dac1ed59931492e520e25061e314824418820c2),(37,p 0x1f3dac1ad59931492e520e25061e314824418820c2),(73,p 0x1f3dac1ad59931492a4a0e21061e294824418820c2),(74,p 0xf9ed6172d492a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step14249 : Forces 16 158 13 [1,3,0,11,0,9,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8583 : Forces 16 158 12 [1,3,0,11,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14244⟩, True.intro⟩, step14245⟩, True.intro⟩, True.intro⟩, step14246⟩, True.intro⟩, step14247⟩, True.intro⟩, step14248⟩, step14249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8584 : Forces 16 158 12 [1,3,0,0,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec59f3d49325a0e2d061482913c718838c2),(3,p 0x3ef9ec59b31492e520e250612828f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step8585 : Forces 16 158 12 [1,3,0,0,0,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x3ef9ec599314916a40b51c528c4d134618830c2),(334,p 0x1f7cf62cc98a48b520528e4cd24418820c2),(666,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step8586 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step8587 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step14250 : Forces 16 158 13 [1,3,0,0,0,9,10,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14251 : Forces 16 158 13 [1,3,12,0,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step18582 : Forces 16 158 14 [1,3,0,12,0,9,10,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18583 : Forces 16 158 14 [1,3,13,12,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18584 : Forces 16 158 14 [1,3,0,12,13,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18585 : Forces 16 158 14 [1,3,0,12,0,9,10,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18586 : Forces 16 158 14 [1,3,0,12,0,9,10,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18587 : Forces 16 158 14 [1,3,0,12,0,9,10,0,6,0,8,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14252 : Forces 16 158 13 [1,3,0,12,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step18582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18583⟩, True.intro⟩, step18584⟩, True.intro⟩, True.intro⟩, step18585⟩, True.intro⟩, step18586⟩, True.intro⟩, step18587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18588 : Forces 16 158 14 [1,3,0,0,12,9,10,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18589 : Forces 16 158 14 [1,3,13,0,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18590 : Forces 16 158 14 [1,3,0,13,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18591 : Forces 16 158 14 [1,3,0,0,12,9,10,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18592 : Forces 16 158 14 [1,3,0,0,12,9,10,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step18593 : Forces 16 158 14 [1,3,0,0,12,9,10,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 4 7 11 15 31 ?_
  decide +kernel

theorem step14253 : Forces 16 158 13 [1,3,0,0,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step18588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18589⟩, step18590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18591⟩, True.intro⟩, step18592⟩, True.intro⟩, step18593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14254 : Forces 16 158 13 [1,3,0,0,0,9,10,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step14255 : Forces 16 158 13 [1,3,0,0,0,9,10,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14256 : Forces 16 158 13 [1,3,0,0,0,9,10,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8588 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step14250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14251⟩, step14252⟩, step14253⟩, True.intro⟩, True.intro⟩, step14254⟩, True.intro⟩, step14255⟩, True.intro⟩, step14256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3943 : Forces 16 158 11 [1,3,0,0,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8582⟩, step8583⟩, step8584⟩, True.intro⟩, True.intro⟩, step8585⟩, True.intro⟩, step8586⟩, True.intro⟩, step8587⟩, step8588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3944 : Forces 16 158 11 [1,3,0,0,0,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 1000003 [(5208,p 0x7df3d8b3e6a9231482e51cc4cf34618830c2),(22570,p 0x7df3d8b3662922d482e51cc4cf34618830c2),(34722,p 0x7df3d8b3262922d482a49cc44d2c518828c2),(20833,p 0x7df3d8b325a922d482a49cc3cd2c518828c2),(20834,p 0x7df358b2e5a922d482649cc3cd24418820c2),(13889,p 0x3e63185ca52439ce3491c318818c2)] ?_
  decide +kernel

theorem step3945 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(114,p 0x7df3d8b1ec50f624cae59cc4d13c718838c2),(190,p 0x7df3d8b1ec50f624cae59cc4cf3c618830c2),(114,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(190,p 0x7df3d8b1ec50c624bae51cc44f34618830c2),(38,p 0x3ef98c58c628baa49cc3cd24418820c2),(191,p 0x1f64c62caa639cc34b24418820c2),(266,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3946 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9999 [(34,p 0x7cf6b07b567cf524cb259cc4cf3c618830c2),(11,p 0x7cf6b07b566cc524baa49cc4cf34518828c2),(762,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(11,p 0x7cf6b07b5664c524baa49cc44d24418820c2),(159,p 0x7cf6b07b5664c524baa49cc3cd24418820c2),(57,p 0x1f35ac14a513447398314a1c318818c2),(171,p 0x739c18c6)] ?_
  decide +kernel

theorem step8589 : Forces 16 158 12 [1,3,0,0,0,9,0,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8590 : Forces 16 158 12 [1,3,11,0,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step14257 : Forces 16 158 13 [1,3,0,11,0,9,0,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14258 : Forces 16 158 13 [1,3,12,11,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14259 : Forces 16 158 13 [1,3,0,11,12,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18594 : Forces 16 158 14 [1,3,0,11,0,9,12,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18595 : Forces 16 158 14 [1,3,13,11,0,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18596 : Forces 16 158 14 [1,3,0,11,13,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18597 : Forces 16 158 14 [1,3,0,11,0,9,12,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18598 : Forces 16 158 14 [1,3,0,11,0,9,12,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18599 : Forces 16 158 14 [1,3,0,11,0,9,12,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14260 : Forces 16 158 13 [1,3,0,11,0,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18595⟩, True.intro⟩, step18596⟩, True.intro⟩, True.intro⟩, step18597⟩, True.intro⟩, step18598⟩, True.intro⟩, step18599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18600 : Forces 16 158 14 [1,3,0,11,0,9,0,12,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step18601 : Forces 16 158 14 [1,3,13,11,0,9,0,12,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18602 : Forces 16 158 14 [1,3,0,11,13,9,0,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step18603 : Forces 16 158 14 [1,3,0,11,0,9,13,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18604 : Forces 16 158 14 [1,3,0,11,0,9,0,12,6,13,8,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x7cf62c7b14358918c41728e626414834618830c2),(476,p 0xf98c59320e61a314824418820c2),(477,p 0x63183c7398314a1c318818c2)] ?_
  decide +kernel

theorem step18605 : Forces 16 158 14 [1,3,0,11,0,9,0,12,6,0,8,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step14261 : Forces 16 158 13 [1,3,0,11,0,9,0,12,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18601⟩, True.intro⟩, step18602⟩, True.intro⟩, step18603⟩, True.intro⟩, True.intro⟩, step18604⟩, True.intro⟩, step18605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14262 : Forces 16 158 13 [1,3,0,11,0,9,0,0,6,12,8,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0xf9ec58f6286b125d728e626394834618830c2),(666,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step14263 : Forces 16 158 13 [1,3,0,11,0,9,0,0,6,0,8,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8591 : Forces 16 158 12 [1,3,0,11,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step14257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14258⟩, True.intro⟩, step14259⟩, True.intro⟩, step14260⟩, step14261⟩, True.intro⟩, step14262⟩, True.intro⟩, step14263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14264 : Forces 16 158 13 [1,3,0,0,11,9,0,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step14265 : Forces 16 158 13 [1,3,12,0,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14266 : Forces 16 158 13 [1,3,0,12,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18606 : Forces 16 158 14 [1,3,0,0,11,9,12,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18607 : Forces 16 158 14 [1,3,13,0,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18608 : Forces 16 158 14 [1,3,0,13,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18609 : Forces 16 158 14 [1,3,0,0,11,9,12,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x3e7b167cc5245a902d4714a30f34618830c2),(1,p 0x1f3d8b3662922d4814a38f34518828c2),(1,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step18610 : Forces 16 158 14 [1,3,0,0,11,9,12,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18611 : Forces 16 158 14 [1,3,0,0,11,9,12,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14267 : Forces 16 158 13 [1,3,0,0,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18607⟩, step18608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18609⟩, True.intro⟩, step18610⟩, True.intro⟩, step18611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14268 : Forces 16 158 13 [1,3,0,0,11,9,0,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(250,p 0xf9ec59f354918a41728e612728f34618830c2),(250,p 0xf9ec59b314916a41728e612728f34618830c2),(167,p 0xf9ec599314916a41524e612728f2c518828c2),(166,p 0xf9ec5992d4916a41324e610728d2c518828c2),(334,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step14269 : Forces 16 158 13 [1,3,0,0,11,9,0,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step14270 : Forces 16 158 13 [1,3,0,0,11,9,0,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step8592 : Forces 16 158 12 [1,3,0,0,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step14264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14265⟩, step14266⟩, True.intro⟩, True.intro⟩, step14267⟩, step14268⟩, True.intro⟩, step14269⟩, True.intro⟩, step14270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14271 : Forces 16 158 13 [1,3,0,0,0,9,11,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14272 : Forces 16 158 13 [1,3,12,0,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step18612 : Forces 16 158 14 [1,3,0,12,0,9,11,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18613 : Forces 16 158 14 [1,3,13,12,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18614 : Forces 16 158 14 [1,3,0,12,13,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18615 : Forces 16 158 14 [1,3,0,12,0,9,11,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18616 : Forces 16 158 14 [1,3,0,12,0,9,11,0,6,13,8,0,10,5,2] [] Required := by
  refine priced 10001 [(250,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(250,p 0x7cf62c7b143d89325a0e2d062641483c618830c2),(167,p 0x1b318b2a4a0e21061a294824418820c2),(333,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step18617 : Forces 16 158 14 [1,3,0,12,0,9,11,0,6,0,8,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14273 : Forces 16 158 13 [1,3,0,12,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18613⟩, True.intro⟩, step18614⟩, True.intro⟩, True.intro⟩, step18615⟩, True.intro⟩, step18616⟩, True.intro⟩, step18617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18618 : Forces 16 158 14 [1,3,0,0,12,9,11,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18619 : Forces 16 158 14 [1,3,13,0,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18620 : Forces 16 158 14 [1,3,0,13,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18621 : Forces 16 158 14 [1,3,0,0,12,9,11,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x3e7b167cc5245a902d4714a30f34618830c2),(1,p 0x1f3d8b3662922d4814a38f34518828c2),(1,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step18622 : Forces 16 158 14 [1,3,0,0,12,9,11,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step18623 : Forces 16 158 14 [1,3,0,0,12,9,11,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step14274 : Forces 16 158 13 [1,3,0,0,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18619⟩, step18620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18621⟩, True.intro⟩, step18622⟩, True.intro⟩, step18623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14275 : Forces 16 158 13 [1,3,0,0,0,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(256,p 0xf9ec59f3d4918a40b51c5a8c5533c718838c2),(257,p 0x3e73165cb524529044d24418820c2),(256,p 0x3e6b165cb52452903cd24418820c2),(428,p 0x3e63165cb52452903cb24418820c2),(171,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step14276 : Forces 16 158 13 [1,3,0,0,0,9,11,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step14277 : Forces 16 158 13 [1,3,0,0,0,9,11,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step8593 : Forces 16 158 12 [1,3,0,0,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step14271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14272⟩, step14273⟩, step14274⟩, True.intro⟩, True.intro⟩, step14275⟩, True.intro⟩, step14276⟩, True.intro⟩, step14277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8594 : Forces 16 158 12 [1,3,0,0,0,9,0,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step8595 : Forces 16 158 12 [1,3,0,0,0,9,0,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step8596 : Forces 16 158 12 [1,3,0,0,0,9,0,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3947 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step8589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8590⟩, step8591⟩, step8592⟩, True.intro⟩, step8593⟩, step8594⟩, True.intro⟩, step8595⟩, True.intro⟩, step8596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1553 : Forces 16 158 10 [1,3,0,0,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step3939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3940⟩, step3941⟩, step3942⟩, True.intro⟩, step3943⟩, step3944⟩, True.intro⟩, step3945⟩, True.intro⟩, step3946⟩, step3947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3948 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
