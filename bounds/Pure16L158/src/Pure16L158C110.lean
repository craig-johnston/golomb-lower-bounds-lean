import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3804 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8245 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step8246 : Forces 16 158 12 [1,3,10,11,0,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(385,p 0x3ef9ec59931492ea9273111ca40e51862883142),(384,p 0x3ef9cc59931492ea92730f18a40a51852882942),(269,p 0x7df318b2e5a9255320e61e2948),(193,p 0x1f74c62cb96a493447398294a),(38,p 0x1f74c62cb96a4933c7398294a),(193,p 0x1f64c62cb96a4933c7398294a),(38,p 0x7cc630529444739c294a)] ?_
  decide +kernel

theorem step8247 : Forces 16 158 12 [1,3,10,0,11,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x3ef9ec59b31492ea92730939478c41862083102),(263,p 0x3ef9ec59931492ea92730839468a41852082902),(790,p 0x1f64c62cb94a4933c73982108)] ?_
  decide +kernel

theorem step13830 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step13831 : Forces 16 158 13 [1,3,10,12,0,8,11,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step13832 : Forces 16 158 13 [1,3,10,0,12,8,11,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1f7cf62cd98a497290712830941478c41862083102),(715,p 0x7d9318b2e52924c841c2108),(714,p 0x6cc6305294)] ?_
  decide +kernel

theorem step13833 : Forces 16 158 13 [1,3,10,0,0,8,11,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x7dd318b2e5a9229481e58841842082102),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step13834 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,12,9,0,0,5,2] [] Required := by
  refine priced 5002 [(230,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(115,p 0xfbe6316318a2a4a0e21061e58841842082102),(115,p 0x7d9318b2a4a0e21061e58841842082102),(172,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step13835 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step13836 : Forces 16 158 13 [1,3,10,0,0,8,11,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8248 : Forces 16 158 12 [1,3,10,0,0,8,11,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13831⟩, step13832⟩, True.intro⟩, True.intro⟩, step13833⟩, True.intro⟩, step13834⟩, True.intro⟩, step13835⟩, step13836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8249 : Forces 16 158 12 [1,3,10,0,0,8,0,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(284,p 0x3ef9ec59b314918a41728e62678c41862083102),(567,p 0x3ef9ec599314916a41524e62268a41852082902),(142,p 0x3ed98c5972d4914a41320e61a58841842082102),(496,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step8250 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 9998 [(118,p 0x3ef9ec58f6287b126572ce62678e41872083902),(166,p 0x3ef9ec58f62873126572ce62678c41862083102),(332,p 0x3ef9ec58f62863125d728e62678c41862083102),(71,p 0xfb263165511ce61a48841842082102),(237,p 0xfb263164cf1ce61a48841842082102),(71,p 0x3ec98c5933c73986922106),(261,p 0x3e63184cf1ce6162108)] ?_
  decide +kernel

theorem step8251 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 10000 [(142,p 0x3e7b583dab3e6a9265728e62678c41862083102),(427,p 0x3e7b583dab3662925d524e62278c41852082902),(237,p 0x3e7b583dab3262925d524e62268a41852082902),(189,p 0x3e7b583dab32629255324e61e68a41842082102),(48,p 0x6b5a44739c294a),(379,p 0x39ce)] ?_
  decide +kernel

theorem step8252 : Forces 16 158 12 [1,3,10,0,0,8,0,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5111ce7162108)] ?_
  decide +kernel

theorem step3805 : Forces 16 158 11 [1,3,10,0,0,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step8245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8246⟩, step8247⟩, True.intro⟩, step8248⟩, step8249⟩, True.intro⟩, step8250⟩, True.intro⟩, step8251⟩, step8252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8253 : Forces 16 158 12 [1,3,0,10,0,8,0,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e626394834618830c2),(4,p 0x7df3d8b3662925d524e622394834518828c2),(4,p 0x7df318b2e5a9255320e61e294824418820c2),(2,p 0x7cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8254 : Forces 16 158 12 [1,3,11,10,0,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x3ef9ec59931492ea92730f1ca40c51862883142),(667,p 0x7df318b2e5a9255320e61e2948),(667,p 0x7d9318b2e5a924d11ce61a2948)] ?_
  decide +kernel

theorem step8255 : Forces 16 158 12 [1,3,0,10,11,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0x3ef9ec59f39492eb94730939439c834618830c2),(488,p 0x3ef9ec59931492ea92730839439c834518828c2),(244,p 0x1f7cc62cb96a4954c839839ca24418820c2),(244,p 0x3e631854a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step13837 : Forces 16 158 13 [1,3,0,10,0,8,11,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290626394834618830c2),(4,p 0x3ef9ec59b31492e520e250622394834518828c2),(4,p 0x3ef98c5972d492a4a0e21061e294824418820c2),(2,p 0x1f318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13838 : Forces 16 158 13 [1,3,12,10,0,8,11,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step13839 : Forces 16 158 13 [1,3,0,10,12,8,11,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0x1f7cf62cf98a4972d0714830941442083c718838c2),(172,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(107,p 0xfbe7b166cc524b96838a4184a0a34618830c2),(366,p 0xfbe7b166cc524b948389418420a34518828c2),(107,p 0xfbe7b1664c524b948389418420a34518828c2),(43,p 0x3ec98c5972d4926420e2c418820c2)] ?_
  decide +kernel

theorem step13840 : Forces 16 158 13 [1,3,0,10,0,8,11,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x1f7cf62cf98a48b5205a8e294626394834618830c2),(1,p 0xfbe7b166cc5245a90294722394834518828c2),(1,p 0x7df318b2e5a9229481e314824418820c2),(1,p 0x7df318b2e5a9229481e294824418820c2)] ?_
  decide +kernel

theorem step13841 : Forces 16 158 13 [1,3,0,10,0,8,11,0,6,12,9,0,0,5,2] [] Required := by
  refine priced 9996 [(526,p 0x1f7cf62c7b143d89325a0e2d062639483c718838c2),(88,p 0xfbe6316318a2a4a0e21061a294824418820c2),(263,p 0x7d9318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step13842 : Forces 16 158 13 [1,3,0,10,0,8,11,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(812,p 0x1f3dac1ed59b31492e520e250622394834518828c2),(74,p 0x1f3dac1ed59931492e520e25061e314824418820c2),(37,p 0x1f3dac1ad59931492e520e25061e314824418820c2),(73,p 0x1f3dac1ad59931492a4a0e21061e294824418820c2),(74,p 0xf9ed6172d492a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step13843 : Forces 16 158 13 [1,3,0,10,0,8,11,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8256 : Forces 16 158 12 [1,3,0,10,0,8,11,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13838⟩, True.intro⟩, step13839⟩, True.intro⟩, True.intro⟩, step13840⟩, True.intro⟩, step13841⟩, True.intro⟩, step13842⟩, step13843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8257 : Forces 16 158 12 [1,3,0,10,0,8,0,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(210,p 0x3ef9ec59f354918a41728e626414834618830c2),(89,p 0x3ef9ec59b314916a41728e626394834618830c2),(300,p 0x3ef9ec599314916a41524e622394834518828c2),(30,p 0x3ef9ac5972d4916a41324e61e314824418820c2),(539,p 0x3ef98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step8258 : Forces 16 158 12 [1,3,0,10,0,8,0,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 10002 [(145,p 0x3ef9ec58f6287b126572ce62641483c718838c2),(145,p 0x3ef9ec58f6287b126572ce626394834618830c2),(290,p 0x3ef9ec58f62863125d728e626394834618830c2),(145,p 0xfb6631655320e61a294824418820c2),(289,p 0xfb663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step8259 : Forces 16 158 12 [1,3,0,10,0,8,0,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x3e7b583dab3662925d524e622394834518828c2),(257,p 0x3e7b583dab3262925d524e61e31482c418820c2)] ?_
  decide +kernel

theorem step13844 : Forces 16 158 13 [1,3,0,10,0,8,0,0,6,0,9,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step13845 : Forces 16 158 13 [1,3,12,10,0,8,0,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step13846 : Forces 16 158 13 [1,3,0,10,12,8,0,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18254 : Forces 16 158 14 [1,3,0,10,0,8,12,0,6,0,9,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18255 : Forces 16 158 14 [1,3,13,10,0,8,12,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18256 : Forces 16 158 14 [1,3,0,10,13,8,12,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18257 : Forces 16 158 14 [1,3,0,10,0,8,12,13,6,0,9,0,11,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18258 : Forces 16 158 14 [1,3,0,10,0,8,12,0,6,13,9,0,11,5,2] [] Required := by
  refine priced 10001 [(250,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(250,p 0x7cf62c7b143d89325a0e2d062641483c618830c2),(167,p 0x1b318b2a4a0e21061a294824418820c2),(333,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step18259 : Forces 16 158 14 [1,3,0,10,0,8,12,0,6,0,9,13,11,5,2] [] Required := by
  refine priced 10001 [(130,p 0x1f3d49325a0e2d062649483c718838c2),(65,p 0x1f3d49325a0e2d062641483c718838c2),(454,p 0x1931492e520e25061e394834518828c2),(325,p 0x172d492a4a0e25061e314824418820c2),(195,p 0xb94a489420294a1c318818c2)] ?_
  decide +kernel

theorem step13847 : Forces 16 158 13 [1,3,0,10,0,8,12,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step18254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18255⟩, True.intro⟩, step18256⟩, True.intro⟩, True.intro⟩, step18257⟩, True.intro⟩, step18258⟩, True.intro⟩, step18259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13848 : Forces 16 158 13 [1,3,0,10,0,8,0,12,6,0,9,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step13849 : Forces 16 158 13 [1,3,0,10,0,8,0,0,6,12,9,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step13850 : Forces 16 158 13 [1,3,0,10,0,8,0,0,6,0,9,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8260 : Forces 16 158 12 [1,3,0,10,0,8,0,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step13844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13845⟩, True.intro⟩, step13846⟩, True.intro⟩, step13847⟩, step13848⟩, True.intro⟩, step13849⟩, True.intro⟩, step13850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3806 : Forces 16 158 11 [1,3,0,10,0,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step8253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8254⟩, True.intro⟩, step8255⟩, True.intro⟩, step8256⟩, step8257⟩, True.intro⟩, step8258⟩, True.intro⟩, step8259⟩, step8260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3807 : Forces 16 158 11 [1,3,0,0,10,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(263,p 0x7df3d8b3e6a925d728e612728f34618830c2),(132,p 0x7df3d8b3e62925d728e612728f34618830c2),(307,p 0x7df3d8b3662925d524e612728f34618830c2),(87,p 0x7df3d8b3662925d524e612728f2c518828c2),(264,p 0xf98c60a52899e39cc1c318818c2)] ?_
  decide +kernel

theorem step8261 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step13851 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step13852 : Forces 16 158 13 [1,3,11,12,0,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step13853 : Forces 16 158 13 [1,3,11,0,12,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(306,p 0x1f7cf62cf9aa4972d0714830941478e41862083102),(51,p 0x1f7cf62cd98a4972d0714830941478c41862083102),(153,p 0x1f7cf62cd98a497290712830941478c41862083102),(51,p 0x1f7cf62cc98a497290712830941478c41862083102),(153,p 0x1f7cf62cc98a497290712830941478c41852082902),(715,p 0x1f64c62ca94a4894202108)] ?_
  decide +kernel

theorem step13854 : Forces 16 158 13 [1,3,11,0,0,8,10,12,6,0,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step13855 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,12,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step13856 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step13857 : Forces 16 158 13 [1,3,11,0,0,8,10,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step8262 : Forces 16 158 12 [1,3,11,0,0,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13852⟩, step13853⟩, True.intro⟩, True.intro⟩, step13854⟩, True.intro⟩, step13855⟩, True.intro⟩, step13856⟩, step13857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13858 : Forces 16 158 13 [1,3,0,11,0,8,10,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290626394834618830c2),(4,p 0x3ef9ec59b31492e520e250622394834518828c2),(4,p 0x3ef98c5972d492a4a0e21061e294824418820c2),(2,p 0x1f318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13859 : Forces 16 158 13 [1,3,12,11,0,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step13860 : Forces 16 158 13 [1,3,0,11,12,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0x1f7cf62cf98a4972d0714830941442083c718838c2),(172,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(107,p 0xfbe7b166cc524b96838a4184a0a34618830c2),(366,p 0xfbe7b166cc524b948389418420a34518828c2),(107,p 0xfbe7b1664c524b948389418420a34518828c2),(43,p 0x3ec98c5972d4926420e2c418820c2)] ?_
  decide +kernel

theorem step13861 : Forces 16 158 13 [1,3,0,11,0,8,10,12,6,0,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step13862 : Forces 16 158 13 [1,3,0,11,0,8,10,0,6,12,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step13863 : Forces 16 158 13 [1,3,0,11,0,8,10,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(812,p 0x1f3dac1ed59b31492e520e250622394834518828c2),(74,p 0x1f3dac1ed59931492e520e25061e314824418820c2),(37,p 0x1f3dac1ad59931492e520e25061e314824418820c2),(73,p 0x1f3dac1ad59931492a4a0e21061e294824418820c2),(74,p 0xf9ed6172d492a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step18260 : Forces 16 158 14 [1,3,0,11,0,8,10,0,6,0,9,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18261 : Forces 16 158 14 [1,3,13,11,0,8,10,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 0 3 12 14 17 ?_
  decide +kernel

theorem step18262 : Forces 16 158 14 [1,3,0,11,13,8,10,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18263 : Forces 16 158 14 [1,3,0,11,0,8,10,13,6,0,9,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step18264 : Forces 16 158 14 [1,3,0,11,0,8,10,0,6,13,9,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step18265 : Forces 16 158 14 [1,3,0,11,0,8,10,0,6,0,9,13,12,5,2] [] Required := by
  refine priced 10001 [(130,p 0x1f3d49325a0e2d062649483c718838c2),(65,p 0x1f3d49325a0e2d062641483c718838c2),(454,p 0x1931492e520e25061e394834518828c2),(325,p 0x172d492a4a0e25061e314824418820c2),(195,p 0xb94a489420294a1c318818c2)] ?_
  decide +kernel

theorem step13864 : Forces 16 158 13 [1,3,0,11,0,8,10,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step18260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18261⟩, True.intro⟩, step18262⟩, True.intro⟩, True.intro⟩, step18263⟩, True.intro⟩, step18264⟩, True.intro⟩, step18265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8263 : Forces 16 158 12 [1,3,0,11,0,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13859⟩, True.intro⟩, step13860⟩, True.intro⟩, True.intro⟩, step13861⟩, True.intro⟩, step13862⟩, True.intro⟩, step13863⟩, step13864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8264 : Forces 16 158 12 [1,3,0,0,11,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 101 [(4,p 0x3ef9ec59f35492e5a0e290612828f3c618830c2),(4,p 0x3ef9ec59931492e520e250612828f34518828c2),(1,p 0xfb663165ca52499083891c318818c2),(2,p 0xf98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step8265 : Forces 16 158 12 [1,3,0,0,0,8,10,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(397,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(79,p 0x3ef9ec599314916a40b51c528c4cf34618830c2),(238,p 0xfbe6b165cb524529044d24418820c2),(476,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step8266 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 10003 [(67,p 0x3ef9ec58f6287b1264c41c5a0c5533c718838c2),(151,p 0x3ef9ec58f6287b1264b41c5a0c5533c718838c2),(67,p 0x3ef9ec58f6287b1264b41c5a0c4cf3c718838c2),(251,p 0x3ef9ec58f6287b1264b41c5a0c44f3c618830c2),(168,p 0xfb2631654941c420c34b24418820c2),(485,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step8267 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9995 [(76,p 0x3e7b583dab3e7a9264c41c5a0c5533c718838c2),(77,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(534,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(76,p 0x3e7b583dab3262925ca41c4a0c44d2c418820c2),(229,p 0x3e7b583dab32629254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step8268 : Forces 16 158 12 [1,3,0,0,0,8,10,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step3808 : Forces 16 158 11 [1,3,0,0,0,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step8261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8262⟩, step8263⟩, step8264⟩, True.intro⟩, True.intro⟩, step8265⟩, True.intro⟩, step8266⟩, True.intro⟩, step8267⟩, step8268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8269 : Forces 16 158 12 [1,3,0,0,0,8,0,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step8270 : Forces 16 158 12 [1,3,11,0,0,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(284,p 0x3ef9ec59b314918a41728e62678c41862083102),(567,p 0x3ef9ec599314916a41524e62268a41852082902),(142,p 0x3ed98c5972d4914a41320e61a58841842082102),(496,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step8271 : Forces 16 158 12 [1,3,0,11,0,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(210,p 0x3ef9ec59f354918a41728e626414834618830c2),(89,p 0x3ef9ec59b314916a41728e626394834618830c2),(300,p 0x3ef9ec599314916a41524e622394834518828c2),(30,p 0x3ef9ac5972d4916a41324e61e314824418820c2),(539,p 0x3ef98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step8272 : Forces 16 158 12 [1,3,0,0,11,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(105,p 0x3ef9ec59d354918a41728e612728f34618830c2),(316,p 0x3ef9ec59b314918a41728e612728f34618830c2),(211,p 0x3ef9ec59b314916a41524e612728f34518828c2),(210,p 0x3ef9ec599314916a41524e610728d2c518828c2),(316,p 0x3e6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step8273 : Forces 16 158 12 [1,3,0,0,0,8,11,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(397,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(79,p 0x3ef9ec599314916a40b51c528c4cf34618830c2),(238,p 0xfbe6b165cb524529044d24418820c2),(476,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step8274 : Forces 16 158 12 [1,3,0,0,0,8,0,10,6,11,9,0,0,5,2] [] Required := by
  refine priced 10003 [(180,p 0x1f7cf62c7b1431892e51cc4cf34618830c2),(270,p 0x1f7cf62c731431892a51cc44f34618830c2),(91,p 0x1f7cf62c6b1431892a51cc44f34618830c2),(450,p 0xfbe6b16318a2649cc3cd24418820c2),(270,p 0x1f318c1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step8275 : Forces 16 158 12 [1,3,0,0,0,8,0,10,6,0,9,11,0,5,2] [] Required := by
  refine priced 9999 [(74,p 0x3e7b583dab36629231482e51cc44f34518828c2),(661,p 0x3e7b583dab3662922d482a49cc44f34518828c2),(74,p 0x3e7b583dab3262922d482a49cc44f34518828c2),(220,p 0x3e7b583dab3262922d482649cc44b24418820c2)] ?_
  decide +kernel

theorem step8276 : Forces 16 158 12 [1,3,0,0,0,8,0,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 7 9 12 14 16 ?_
  decide +kernel

theorem step3809 : Forces 16 158 11 [1,3,0,0,0,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step8269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8270⟩, step8271⟩, step8272⟩, True.intro⟩, step8273⟩, True.intro⟩, True.intro⟩, step8274⟩, True.intro⟩, step8275⟩, step8276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3810 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 10000 [(114,p 0x7df3d8b1ec50f624cae59cc4d13c718838c2),(190,p 0x7df3d8b1ec50f624cae59cc4cf3c618830c2),(114,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(190,p 0x7df3d8b1ec50c624bae51cc44f34618830c2),(38,p 0x3ef98c58c628baa49cc3cd24418820c2),(191,p 0x1f64c62caa639cc34b24418820c2),(266,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3811 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 9999 [(34,p 0x7cf6b07b567cf524cb259cc4cf3c618830c2),(11,p 0x7cf6b07b566cc524baa49cc4cf34518828c2),(762,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(11,p 0x7cf6b07b5664c524baa49cc44d24418820c2),(159,p 0x7cf6b07b5664c524baa49cc3cd24418820c2),(57,p 0x1f35ac14a513447398314a1c318818c2),(171,p 0x739c18c6)] ?_
  decide +kernel

theorem step8277 : Forces 16 158 12 [1,3,0,0,0,8,0,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8278 : Forces 16 158 12 [1,3,11,0,0,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step13865 : Forces 16 158 13 [1,3,0,11,0,8,0,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step13866 : Forces 16 158 13 [1,3,12,11,0,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step13867 : Forces 16 158 13 [1,3,0,11,12,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18266 : Forces 16 158 14 [1,3,0,11,0,8,12,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18267 : Forces 16 158 14 [1,3,13,11,0,8,12,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18268 : Forces 16 158 14 [1,3,0,11,13,8,12,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18269 : Forces 16 158 14 [1,3,0,11,0,8,12,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18270 : Forces 16 158 14 [1,3,0,11,0,8,12,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 10003 [(417,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(416,p 0x1f358b2a4a0e21061e314824418820c2),(417,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step18271 : Forces 16 158 14 [1,3,0,11,0,8,12,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13868 : Forces 16 158 13 [1,3,0,11,0,8,12,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18267⟩, True.intro⟩, step18268⟩, True.intro⟩, True.intro⟩, step18269⟩, True.intro⟩, step18270⟩, True.intro⟩, step18271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18272 : Forces 16 158 14 [1,3,0,11,0,8,0,12,6,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step18273 : Forces 16 158 14 [1,3,13,11,0,8,0,12,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18274 : Forces 16 158 14 [1,3,0,11,13,8,0,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(532,p 0x7cf62cf98a48b520b94730939439c834618830c2),(106,p 0x7cf62cd98a48b520a92730839439c834618830c2),(107,p 0x7cf62cc96a48b520992730839439c834618830c2),(106,p 0x7cf62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step18275 : Forces 16 158 14 [1,3,0,11,0,8,13,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18276 : Forces 16 158 14 [1,3,0,11,0,8,0,12,6,13,9,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x7cf62c7b14358918c41728e626414834618830c2),(476,p 0xf98c59320e61a314824418820c2),(477,p 0x63183c7398314a1c318818c2)] ?_
  decide +kernel

theorem step18277 : Forces 16 158 14 [1,3,0,11,0,8,0,12,6,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step13869 : Forces 16 158 13 [1,3,0,11,0,8,0,12,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18273⟩, True.intro⟩, step18274⟩, True.intro⟩, step18275⟩, True.intro⟩, True.intro⟩, step18276⟩, True.intro⟩, step18277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13870 : Forces 16 158 13 [1,3,0,11,0,8,0,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 10004 [(57,p 0xf9ec58f6287b126572ce626394834618830c2),(230,p 0xf9ec58f6286b125d728e626394834618830c2),(173,p 0xf9ec58f62863125d728e626394834618830c2),(230,p 0xf9ec58f62863125d728e622394834618830c2),(574,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step13871 : Forces 16 158 13 [1,3,0,11,0,8,0,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8279 : Forces 16 158 12 [1,3,0,11,0,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step13865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13866⟩, True.intro⟩, step13867⟩, True.intro⟩, step13868⟩, step13869⟩, True.intro⟩, step13870⟩, True.intro⟩, step13871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8280 : Forces 16 158 12 [1,3,0,0,11,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 100 [(1,p 0x1f3d8b3e6a925d728e612728f34618830c2),(1,p 0x1f3d8b3e6a925d724e612728f34618830c2),(1,p 0x1f3d8b3e62925d724e612728f34618830c2),(1,p 0x1f3d8b3662925d524e612728f34618830c2),(4,p 0x1f3d8b3662925d524e612728f34518828c2),(4,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step13872 : Forces 16 158 13 [1,3,0,0,0,8,11,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step13873 : Forces 16 158 13 [1,3,12,0,0,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step18278 : Forces 16 158 14 [1,3,0,12,0,8,11,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18279 : Forces 16 158 14 [1,3,13,12,0,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18280 : Forces 16 158 14 [1,3,0,12,13,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18281 : Forces 16 158 14 [1,3,0,12,0,8,11,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18282 : Forces 16 158 14 [1,3,0,12,0,8,11,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18283 : Forces 16 158 14 [1,3,0,12,0,8,11,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13874 : Forces 16 158 13 [1,3,0,12,0,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18279⟩, True.intro⟩, step18280⟩, True.intro⟩, True.intro⟩, step18281⟩, True.intro⟩, step18282⟩, True.intro⟩, step18283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18284 : Forces 16 158 14 [1,3,0,0,12,8,11,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18285 : Forces 16 158 14 [1,3,13,0,12,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18286 : Forces 16 158 14 [1,3,0,13,12,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18287 : Forces 16 158 14 [1,3,0,0,12,8,11,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18288 : Forces 16 158 14 [1,3,0,0,12,8,11,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18289 : Forces 16 158 14 [1,3,0,0,12,8,11,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290612828f34618830c2),(4,p 0x1b31492e520e250610828f34518828c2),(4,p 0xb96a495250710830b24418820c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step13875 : Forces 16 158 13 [1,3,0,0,12,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18285⟩, step18286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18287⟩, True.intro⟩, step18288⟩, True.intro⟩, step18289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13876 : Forces 16 158 13 [1,3,0,0,0,8,11,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(49,p 0xf9ec59f354916a40b51c528c4cf2c518828c2),(50,p 0x7cf62cd98a48b5205a8e4cf2c518828c2),(518,p 0x7cf62cc96a48b5205a8e4cf2c518828c2),(50,p 0x7cf62cc96a48b5205a8e4cf24418820c2),(49,p 0x7cf62cc96a48b520528e44b24418820c2),(642,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step13877 : Forces 16 158 13 [1,3,0,0,0,8,11,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step13878 : Forces 16 158 13 [1,3,0,0,0,8,11,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8281 : Forces 16 158 12 [1,3,0,0,0,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step13872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13873⟩, step13874⟩, step13875⟩, True.intro⟩, True.intro⟩, step13876⟩, True.intro⟩, step13877⟩, True.intro⟩, step13878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8282 : Forces 16 158 12 [1,3,0,0,0,8,0,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step8283 : Forces 16 158 12 [1,3,0,0,0,8,0,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step8284 : Forces 16 158 12 [1,3,0,0,0,8,0,0,6,0,9,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3812 : Forces 16 158 11 [1,3,0,0,0,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step8277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8278⟩, step8279⟩, step8280⟩, True.intro⟩, step8281⟩, step8282⟩, True.intro⟩, step8283⟩, True.intro⟩, step8284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1526 : Forces 16 158 10 [1,3,0,0,0,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step3804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3805⟩, step3806⟩, step3807⟩, True.intro⟩, step3808⟩, step3809⟩, True.intro⟩, step3810⟩, True.intro⟩, step3811⟩, step3812⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
