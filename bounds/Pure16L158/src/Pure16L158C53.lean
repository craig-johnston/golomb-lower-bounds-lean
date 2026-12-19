import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3030 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6756 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step6757 : Forces 16 158 12 [1,3,10,11,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(446,p 0x3ef9ec59931492ea9273111ca40c51862883142),(268,p 0x7df318b2e5a9255320e61e3148),(268,p 0x7df318b2e5a9255320e61e2948),(268,p 0x7db318b2e5a9255120e61a2948),(223,p 0x1f6cc62cb96a4933c7398314a),(268,p 0x1f64c62cb96a4933c7398314a)] ?_
  decide +kernel

theorem step6758 : Forces 16 158 12 [1,3,10,0,11,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3ef9ec59f31492eb94730939478c41862083102),(185,p 0x3ef9ec59931492ea92730939478c41862083102),(185,p 0x1f318c14a5133c73982108),(185,p 0x7cc630529444739c2108),(185,p 0x3e6318294a2239ce)] ?_
  decide +kernel

theorem step12186 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step12187 : Forces 16 158 13 [1,3,10,12,0,6,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x1f64c62cb94a49321071a2948)] ?_
  decide +kernel

theorem step12188 : Forces 16 158 13 [1,3,10,0,12,6,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12189 : Forces 16 158 13 [1,3,10,0,0,6,11,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12190 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10006 [(124,p 0x1f7cf62c7b143d89325a0e2d062a88e41872083902),(207,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(124,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(413,p 0x7df318b2a4a0e21061e58841842082102),(82,p 0x3ed98c59321071a48841842082102),(207,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step12191 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x1f3dac1ed59f3d4932620e2d062688e41872083902),(371,p 0x1f3dac1ed59b31492e520e29062678c41862083102),(123,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(371,p 0x1f3dac1ed59931492a4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step12192 : Forces 16 158 13 [1,3,10,0,0,6,11,0,8,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 12 14 17 ?_
  decide +kernel

theorem step6759 : Forces 16 158 12 [1,3,10,0,0,6,11,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12187⟩, step12188⟩, True.intro⟩, True.intro⟩, step12189⟩, True.intro⟩, step12190⟩, True.intro⟩, step12191⟩, step12192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12193 : Forces 16 158 13 [1,3,10,0,0,6,0,11,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12194 : Forces 16 158 13 [1,3,10,12,0,6,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12195 : Forces 16 158 13 [1,3,10,0,12,6,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(580,p 0x1f7cf62cf98a48b520b94730939478c41862083102),(145,p 0x1f7cf62cc98a48b520a92730939478c41862083102),(145,p 0x1f64c62c52944473982108),(434,p 0x1f318c14a50739c2108)] ?_
  decide +kernel

theorem step12196 : Forces 16 158 13 [1,3,10,0,0,6,12,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12197 : Forces 16 158 13 [1,3,10,0,0,6,0,11,8,12,9,0,0,5,2] [] Required := by
  refine priced 9999 [(516,p 0x1f7cf62c7b14358918c4172ce62678c41862083102),(129,p 0xfbe7b16318a18c49528e62268c41862083102),(258,p 0x3ec98c59120e61a58841842082102),(452,p 0x3e63181ce7162108)] ?_
  decide +kernel

theorem step12198 : Forces 16 158 13 [1,3,10,0,0,6,0,11,8,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(109,p 0x1f3dac1ed59f314918a41728e62678c41862083102),(108,p 0x1f3dac1ed59b314918a41728e62678c41862083102),(435,p 0x1f3dac1ed599314916a41524e62268c41852082902),(218,p 0x1f3dac1ed5992d4916a41324e62268a41842082102),(217,p 0x1f3dac1cd5992d4916a41324e61e68841842082102)] ?_
  decide +kernel

theorem step12199 : Forces 16 158 13 [1,3,10,0,0,6,0,11,8,0,9,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step6760 : Forces 16 158 12 [1,3,10,0,0,6,0,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12194⟩, step12195⟩, True.intro⟩, step12196⟩, True.intro⟩, True.intro⟩, step12197⟩, True.intro⟩, step12198⟩, step12199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6761 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 99 [(1,p 0x3ef9ec58f6287b126572ce62678e41862083102),(5,p 0x3ef9ec58f62863125d728e62678c41862083102),(3,p 0xfb663164d11ce61a48841842082102),(1,p 0x3ec98c5934473986922106),(3,p 0x3ec98c5933c73986922106),(1,p 0x39ce)] ?_
  decide +kernel

theorem step6762 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10005 [(251,p 0x3e7b583dab3e6a9265728e62678c41862083102),(364,p 0x3e7b583dab3662925d524e62278c41862083102),(335,p 0x3e7b583dab32629255324e61e68841842082102),(84,p 0x6b5a44739c294a),(419,p 0x2239ce),(251,p 0x39ce)] ?_
  decide +kernel

theorem step6763 : Forces 16 158 12 [1,3,10,0,0,6,0,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5111ce7162108)] ?_
  decide +kernel

theorem step3031 : Forces 16 158 11 [1,3,10,0,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6757⟩, step6758⟩, True.intro⟩, step6759⟩, step6760⟩, True.intro⟩, step6761⟩, True.intro⟩, step6762⟩, step6763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6764 : Forces 16 158 12 [1,3,0,10,0,6,0,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e626394834618830c2),(4,p 0x7df3d8b3662925d524e622394834518828c2),(4,p 0x7df318b2e5a9255320e61e294824418820c2),(2,p 0x7cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step6765 : Forces 16 158 12 [1,3,11,10,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 5002 [(278,p 0x3ef9ec59931492ea92730f1ca40c51862883142),(833,p 0x1f64c62cb94a493447398314a)] ?_
  decide +kernel

theorem step6766 : Forces 16 158 12 [1,3,0,10,11,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492eb94730939439c834618830c2),(4,p 0x3ef9ec59b31492ea92730839439c834518828c2),(4,p 0x1f7cc62cb96a4954c839839ca24418820c2),(2,p 0x3e6318294a2239ce1c318818c2)] ?_
  decide +kernel

theorem step6767 : Forces 16 158 12 [1,3,0,10,0,6,11,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 588 [(14,p 0x3ef9ec59f3d49325a0e2d062641483c718838c2),(11,p 0x3ef9ec59b31492e520e290622394834618830c2),(2,p 0x3ef9ac5992d492a4a0e25061e314824418820c2),(1,p 0x3ef9ac5972d492a4a0e25061e314824418820c2),(31,p 0x3ef9ac5972d492a4a0e21061e314824418820c2),(1,p 0x3ef98c5972d492a4a0e21061e314824418820c2),(6,p 0x3ed98c5972d49264a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step6768 : Forces 16 158 12 [1,3,0,10,0,6,0,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(125,p 0x3ef9ec59f354918a4172ce626414834618830c2),(458,p 0x3ef9ec59b314916a41528e622394834618830c2),(167,p 0x3ef9cc5992d4916a41324e61e314824418820c2),(250,p 0x3ef9ac5972d4914a41324e61a314824418820c2),(83,p 0x3ed98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6769 : Forces 16 158 12 [1,3,0,10,0,6,0,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3ef9ec58f62873126572ce62641483c618830c2),(527,p 0xfb663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step6770 : Forces 16 158 12 [1,3,0,10,0,6,0,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0x3e7b583dab3662925d524e622394834518828c2),(270,p 0x3e7b5835ab32629255324e61a314824418820c2)] ?_
  decide +kernel

theorem step12200 : Forces 16 158 13 [1,3,0,10,0,6,0,0,8,0,9,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step12201 : Forces 16 158 13 [1,3,12,10,0,6,0,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12202 : Forces 16 158 13 [1,3,0,10,12,6,0,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step12203 : Forces 16 158 13 [1,3,0,10,0,6,12,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12204 : Forces 16 158 13 [1,3,0,10,0,6,0,12,8,0,9,0,11,5,2] [] Required := by
  refine priced 10003 [(185,p 0xf9ec59f354918a4172ce626414834618830c2),(371,p 0xf9ec59b314916a41528e622394834618830c2),(185,p 0xf9ac5972d4914a41324e61e314824418820c2),(185,p 0xf9ac5972d4914a41320e61a314824418820c2),(185,p 0xf98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12205 : Forces 16 158 13 [1,3,0,10,0,6,0,0,8,12,9,0,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0xf9ec58f62873126572ce62641483c618830c2),(527,p 0x3663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step12206 : Forces 16 158 13 [1,3,0,10,0,6,0,0,8,0,9,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step6771 : Forces 16 158 12 [1,3,0,10,0,6,0,0,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step12200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12201⟩, True.intro⟩, step12202⟩, True.intro⟩, step12203⟩, step12204⟩, True.intro⟩, step12205⟩, True.intro⟩, step12206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3032 : Forces 16 158 11 [1,3,0,10,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6765⟩, True.intro⟩, step6766⟩, True.intro⟩, step6767⟩, step6768⟩, True.intro⟩, step6769⟩, True.intro⟩, step6770⟩, step6771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3033 : Forces 16 158 11 [1,3,0,0,10,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10005 [(530,p 0x7df3d8b3e62925d728e612728f34618830c2),(228,p 0x7df3d8b3662925d524e612728f34618830c2),(75,p 0xfb66316294a2688e73091c318818c2),(76,p 0xfb66316294a2678e73091c318818c2),(76,p 0xf98c60a52899e39cc1c318818c2),(76,p 0x3e6318294a2239ce1c318818c2)] ?_
  decide +kernel

theorem step6772 : Forces 16 158 12 [1,3,0,0,0,6,10,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step12207 : Forces 16 158 13 [1,3,11,0,0,6,10,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step12208 : Forces 16 158 13 [1,3,11,12,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a49729071283111ca40c51852882942),(1,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step12209 : Forces 16 158 13 [1,3,11,0,12,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12210 : Forces 16 158 13 [1,3,11,0,0,6,10,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12211 : Forces 16 158 13 [1,3,11,0,0,6,10,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10006 [(124,p 0x1f7cf62c7b143d89325a0e2d062a88e41872083902),(207,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(124,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(413,p 0x7df318b2a4a0e21061e58841842082102),(82,p 0x3ed98c59321071a48841842082102),(207,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step12212 : Forces 16 158 13 [1,3,11,0,0,6,10,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x1f3dac1ed59f3d4932620e2d062688e41872083902),(371,p 0x1f3dac1ed59b31492e520e29062678c41862083102),(123,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(371,p 0x1f3dac1ed59931492a4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step12213 : Forces 16 158 13 [1,3,11,0,0,6,10,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step6773 : Forces 16 158 12 [1,3,11,0,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12208⟩, step12209⟩, True.intro⟩, True.intro⟩, step12210⟩, True.intro⟩, step12211⟩, True.intro⟩, step12212⟩, step12213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6774 : Forces 16 158 12 [1,3,0,11,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 588 [(14,p 0x3ef9ec59f3d49325a0e2d062641483c718838c2),(11,p 0x3ef9ec59b31492e520e290622394834618830c2),(2,p 0x3ef9ac5992d492a4a0e25061e314824418820c2),(1,p 0x3ef9ac5972d492a4a0e25061e314824418820c2),(31,p 0x3ef9ac5972d492a4a0e21061e314824418820c2),(1,p 0x3ef98c5972d492a4a0e21061e314824418820c2),(6,p 0x3ed98c5972d49264a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step6775 : Forces 16 158 12 [1,3,0,0,11,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3ef9ec59f31492e5a0e290612828f34618830c2),(371,p 0x3ef9ec59b31492e520e250612828f34618830c2),(370,p 0xfb663165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step6776 : Forces 16 158 12 [1,3,0,0,0,6,10,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3ef9ec59f354918a40b51c5a8c5533c718838c2),(3,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(3,p 0xfbe6b165cb524529044d24418820c2),(5,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step6777 : Forces 16 158 12 [1,3,0,0,0,6,10,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10000 [(206,p 0x3ef9ec58f6287b1264c41c5a0c4d13c718838c2),(69,p 0x3ef9ec58f6287b1264c41c5a0c4cf3c718838c2),(206,p 0x3ef9ec58f6286b1264b41c5a0c4cf3c718838c2),(344,p 0xfbe631654941c420c3cb24418820c2),(240,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step6778 : Forces 16 158 12 [1,3,0,0,0,6,10,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 101 [(1,p 0x3e7b583dab3e7a9264b41c5a0c4d13c718838c2),(1,p 0x3e7b583dab3e629264b41c5a0c4cf3c718838c2),(2,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(2,p 0x3e7b583dab3262925ca41c4a0c44f34518828c2),(4,p 0x3e7b583dab32629254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step6779 : Forces 16 158 12 [1,3,0,0,0,6,10,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 12 14 16 ?_
  decide +kernel

theorem step3034 : Forces 16 158 11 [1,3,0,0,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6773⟩, step6774⟩, step6775⟩, True.intro⟩, True.intro⟩, step6776⟩, True.intro⟩, step6777⟩, True.intro⟩, step6778⟩, step6779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6780 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12214 : Forces 16 158 13 [1,3,11,0,0,6,0,10,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12215 : Forces 16 158 13 [1,3,11,12,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12216 : Forces 16 158 13 [1,3,11,0,12,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step12217 : Forces 16 158 13 [1,3,11,0,0,6,12,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step12218 : Forces 16 158 13 [1,3,11,0,0,6,0,10,8,12,9,0,0,5,2] [] Required := by
  refine priced 9999 [(516,p 0x1f7cf62c7b14358918c4172ce62678c41862083102),(129,p 0xfbe7b16318a18c49528e62268c41862083102),(258,p 0x3ec98c59120e61a58841842082102),(452,p 0x3e63181ce7162108)] ?_
  decide +kernel

theorem step12219 : Forces 16 158 13 [1,3,11,0,0,6,0,10,8,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(109,p 0x1f3dac1ed59f314918a41728e62678c41862083102),(108,p 0x1f3dac1ed59b314918a41728e62678c41862083102),(435,p 0x1f3dac1ed599314916a41524e62268c41852082902),(218,p 0x1f3dac1ed5992d4916a41324e62268a41842082102),(217,p 0x1f3dac1cd5992d4916a41324e61e68841842082102)] ?_
  decide +kernel

theorem step12220 : Forces 16 158 13 [1,3,11,0,0,6,0,10,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step6781 : Forces 16 158 12 [1,3,11,0,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12215⟩, step12216⟩, True.intro⟩, step12217⟩, True.intro⟩, True.intro⟩, step12218⟩, True.intro⟩, step12219⟩, step12220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6782 : Forces 16 158 12 [1,3,0,11,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(125,p 0x3ef9ec59f354918a4172ce626414834618830c2),(458,p 0x3ef9ec59b314916a41528e622394834618830c2),(167,p 0x3ef9cc5992d4916a41324e61e314824418820c2),(250,p 0x3ef9ac5972d4914a41324e61a314824418820c2),(83,p 0x3ed98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6783 : Forces 16 158 12 [1,3,0,0,11,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(415,p 0x3ef9ec59f354918a41728e612728f34618830c2),(310,p 0x3ef9ec599314916a41524e612728f34618830c2),(35,p 0x3ef9ec5992d4914a41324e610728d24418820c2),(276,p 0xf98c60a52888e73091c318818c2),(87,p 0x3e6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step6784 : Forces 16 158 12 [1,3,0,0,0,6,11,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3ef9ec59f354918a40b51c5a8c5533c718838c2),(3,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(3,p 0xfbe6b165cb524529044d24418820c2),(5,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step6785 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,11,9,0,0,5,2] [] Required := by
  refine priced 10003 [(180,p 0x1f7cf62c7b1431892e51cc4cf34618830c2),(270,p 0x1f7cf62c731431892a51cc44f34618830c2),(91,p 0x1f7cf62c6b1431892a51cc44f34618830c2),(450,p 0xfbe6b16318a2649cc3cd24418820c2),(270,p 0x1f318c1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step6786 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,0,9,11,0,5,2] [] Required := by
  refine priced 9999 [(120,p 0x3e7b583dab3a629231482e51cc4cf34618830c2),(422,p 0x3e7b583dab36629231482a51cc4cf34618830c2),(121,p 0x3e7b583dab3662922d482649cc3cd24418820c2),(361,p 0x3e7b583dab325a9229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step6787 : Forces 16 158 12 [1,3,0,0,0,6,0,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step3035 : Forces 16 158 11 [1,3,0,0,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6781⟩, step6782⟩, step6783⟩, True.intro⟩, step6784⟩, True.intro⟩, True.intro⟩, step6785⟩, True.intro⟩, step6786⟩, step6787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3036 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(103,p 0x7df3d8b1ec50f624cae59cc4cf3c718838c2),(82,p 0x7df3d8b1ec50f624cae59cc4cf34618830c2),(369,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(102,p 0x7df3d8b1ec50c624bae51cc44f34618830c2),(123,p 0x1f6cc62caa239cc34924418820c2),(349,p 0x7cc63099e39cc2c91c318818c2),(10,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3037 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(144,p 0x7cf6b07b567cd524cae51cc4cf34618830c2),(638,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(185,p 0x7cf6b07b5664c524aa649cc3cd24418820c2),(21,p 0x1f35ac14a513447398314a1c318818c2),(247,p 0x111ce70e18c4),(144,p 0x739c18c6)] ?_
  decide +kernel

theorem step6788 : Forces 16 158 12 [1,3,0,0,0,6,0,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6789 : Forces 16 158 12 [1,3,11,0,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step12221 : Forces 16 158 13 [1,3,0,11,0,6,0,0,8,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step12222 : Forces 16 158 13 [1,3,12,11,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12223 : Forces 16 158 13 [1,3,0,11,12,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10005 [(435,p 0xf9ec59f31492eb94730939439c834618830c2),(217,p 0xf9ec59b31492ea92730839439c834618830c2),(218,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step17337 : Forces 16 158 14 [1,3,0,11,0,6,12,0,8,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step17338 : Forces 16 158 14 [1,3,13,11,0,6,12,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17339 : Forces 16 158 14 [1,3,0,11,13,6,12,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(115,p 0x7cf62cf98a4972d0714830941442083c718838c2),(115,p 0x3e7b167cc524b96838a4184a0a34618830c2),(115,p 0x3e7b166cc524b96838a4184a0a34618830c2),(517,p 0x3e7b166cc524b948389418420a34518828c2),(58,p 0x18c6172d49264a0e24418820c2)] ?_
  decide +kernel

theorem step17340 : Forces 16 158 14 [1,3,0,11,0,6,12,13,8,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17341 : Forces 16 158 14 [1,3,0,11,0,6,12,0,8,13,9,0,10,5,2] [] Required := by
  refine priced 10003 [(417,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(416,p 0x1f358b2a4a0e25061e314824418820c2),(417,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step17342 : Forces 16 158 14 [1,3,0,11,0,6,12,0,8,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step12224 : Forces 16 158 13 [1,3,0,11,0,6,12,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step17337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17338⟩, True.intro⟩, step17339⟩, True.intro⟩, True.intro⟩, step17340⟩, True.intro⟩, step17341⟩, True.intro⟩, step17342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17343 : Forces 16 158 14 [1,3,0,11,0,6,0,12,8,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17344 : Forces 16 158 14 [1,3,13,11,0,6,0,12,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17345 : Forces 16 158 14 [1,3,0,11,13,6,0,12,8,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(370,p 0x7cf62cf9aa48b520a94730939441c834618830c2),(371,p 0x7cf62cd98a48b520a92730939439c834618830c2),(370,p 0x1ac61529491e39cc1c318818c2),(370,p 0xa52839ce)] ?_
  decide +kernel

theorem step17346 : Forces 16 158 14 [1,3,0,11,0,6,13,12,8,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17347 : Forces 16 158 14 [1,3,0,11,0,6,0,12,8,13,9,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x7cf62c7b14358918c4172ce626414834618830c2),(3,p 0xe98c59120e61a314824418820c2)] ?_
  decide +kernel

theorem step17348 : Forces 16 158 14 [1,3,0,11,0,6,0,12,8,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12225 : Forces 16 158 13 [1,3,0,11,0,6,0,12,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step17343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17344⟩, True.intro⟩, step17345⟩, True.intro⟩, step17346⟩, True.intro⟩, True.intro⟩, step17347⟩, True.intro⟩, step17348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12226 : Forces 16 158 13 [1,3,0,11,0,6,0,0,8,12,9,0,10,5,2] [] Required := by
  refine priced 10004 [(115,p 0xf9ec58f6286b125d72ce626414834618830c2),(230,p 0xf9ec58f6286b125d728e626394834618830c2),(115,p 0xf9ec58f6286b125d728e622394834618830c2),(230,p 0xf9ec58f62863125d728e622394834618830c2),(574,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step12227 : Forces 16 158 13 [1,3,0,11,0,6,0,0,8,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step6790 : Forces 16 158 12 [1,3,0,11,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12222⟩, True.intro⟩, step12223⟩, True.intro⟩, step12224⟩, step12225⟩, True.intro⟩, step12226⟩, True.intro⟩, step12227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6791 : Forces 16 158 12 [1,3,0,0,11,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6792 : Forces 16 158 12 [1,3,0,0,0,6,11,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step12228 : Forces 16 158 13 [1,3,0,0,0,6,0,11,8,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12229 : Forces 16 158 13 [1,3,12,0,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step17349 : Forces 16 158 14 [1,3,0,12,0,6,0,11,8,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17350 : Forces 16 158 14 [1,3,13,12,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17351 : Forces 16 158 14 [1,3,0,12,13,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step17352 : Forces 16 158 14 [1,3,0,12,0,6,13,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step17353 : Forces 16 158 14 [1,3,0,12,0,6,0,11,8,13,9,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x7cf62c7b14358918c4172ce626414834618830c2),(3,p 0xe98c59120e61a314824418820c2)] ?_
  decide +kernel

theorem step17354 : Forces 16 158 14 [1,3,0,12,0,6,0,11,8,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12230 : Forces 16 158 13 [1,3,0,12,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step17349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17350⟩, True.intro⟩, step17351⟩, True.intro⟩, step17352⟩, True.intro⟩, True.intro⟩, step17353⟩, True.intro⟩, step17354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12231 : Forces 16 158 13 [1,3,0,0,12,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(184,p 0xf9ec59f314916a41728e612729134618830c2),(245,p 0xf9ec59f314916a41728e612728f34618830c2),(184,p 0xf9ec59d314916a41528e612728f34618830c2),(62,p 0xf9ec59b314916a41524e610728f34518828c2),(123,p 0xf9ec5992d4914a41324e610728d24418820c2),(429,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step12232 : Forces 16 158 13 [1,3,0,0,0,6,12,11,8,0,9,0,10,5,2] [] Required := by
  refine priced 10001 [(250,p 0xf9ec59f3d4918a40b51c5a8c5533c718838c2),(250,p 0x3e7b165cb5245a9044d2c418820c2),(250,p 0x3e6b165cb52452903cd24418820c2),(417,p 0x3e63165cb52452903cb24418820c2),(166,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step12233 : Forces 16 158 13 [1,3,0,0,0,6,0,11,8,12,9,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12234 : Forces 16 158 13 [1,3,0,0,0,6,0,11,8,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6793 : Forces 16 158 12 [1,3,0,0,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12229⟩, step12230⟩, step12231⟩, True.intro⟩, step12232⟩, True.intro⟩, True.intro⟩, step12233⟩, True.intro⟩, step12234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6794 : Forces 16 158 12 [1,3,0,0,0,6,0,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 9999 [(136,p 0x1f3d8b1ec50f624cae51cc4cf34618830c2),(408,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(136,p 0x1f3d8b1ec50c624bae51cc44f34618830c2),(544,p 0xc63099e39cc2c91c318818c2),(69,p 0x318c2239ce2c91c318818c2),(136,p 0x739c2108)] ?_
  decide +kernel

theorem step6795 : Forces 16 158 12 [1,3,0,0,0,6,0,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3038 : Forces 16 158 11 [1,3,0,0,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step6788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6789⟩, step6790⟩, step6791⟩, True.intro⟩, step6792⟩, step6793⟩, True.intro⟩, step6794⟩, True.intro⟩, step6795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1316 : Forces 16 158 10 [1,3,0,0,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step3030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3031⟩, step3032⟩, step3033⟩, True.intro⟩, step3034⟩, step3035⟩, True.intro⟩, step3036⟩, True.intro⟩, step3037⟩, step3038⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
