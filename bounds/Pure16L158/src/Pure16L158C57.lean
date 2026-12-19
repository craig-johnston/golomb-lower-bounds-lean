import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3102 : Forces 16 158 11 [1,3,0,0,0,6,0,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d92d282e51cc4cf34618830c2),(4,p 0xfbe7b166d92d282a49cc44f34518828c2),(4,p 0xfbe63165d729282641cc3cb24418820c2),(2,p 0x3e63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6892 : Forces 16 158 12 [1,3,10,0,0,6,0,9,0,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ec96941728e62678c41862083102),(4,p 0x7df3d8b36c96941524e62278c41852082902),(4,p 0x7df318b2eb94941320e61e58841842082102),(2,p 0x1f318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step6893 : Forces 16 158 12 [1,3,10,11,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(215,p 0x3ef9ec59b64b4a0a92731120a40e51862883142),(108,p 0x3ef9ec59b64b4a0a92730f18a40c51862883142),(215,p 0x3ef9ec5995cb4a0a92730f18a40c51862883142),(1613,p 0x1f64c62cbaa4a50447398314a)] ?_
  decide +kernel

theorem step6894 : Forces 16 158 12 [1,3,10,0,11,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(451,p 0x3ef9ec59f64b4a0b94730939478c41862083102),(151,p 0x3ef9ec59b64b4a0a92730939478c41862083102),(150,p 0x3ef9ec5995cb4a0a92730939468c41862083102),(376,p 0x7cc630a92948739c2108),(601,p 0x3663185494a439ce)] ?_
  decide +kernel

theorem step6895 : Forces 16 158 12 [1,3,10,0,0,6,11,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec59f64c4a05a4e2d262688e41872083902),(1,p 0x3ef9ec59f64b4a05a4e29262678c41862083102),(2,p 0x3ef9ac5995ca4a04a4e25261e68841842082102),(4,p 0x3ec98c5974c94a06922106)] ?_
  decide +kernel

theorem step12299 : Forces 16 158 13 [1,3,10,0,0,6,0,9,11,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12300 : Forces 16 158 13 [1,3,10,12,0,6,0,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12301 : Forces 16 158 13 [1,3,10,0,12,6,0,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(580,p 0x1f7cf62cf98a48b520b94730939478c41862083102),(145,p 0x1f7cf62cc98a48b520a92730939478c41862083102),(145,p 0x1f64c62c52944473982108),(434,p 0x1f318c14a50739c2108)] ?_
  decide +kernel

theorem step12302 : Forces 16 158 13 [1,3,10,0,0,6,12,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12303 : Forces 16 158 13 [1,3,10,0,0,6,0,9,11,12,8,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step12304 : Forces 16 158 13 [1,3,10,0,0,6,0,9,11,0,8,12,0,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step12305 : Forces 16 158 13 [1,3,10,0,0,6,0,9,11,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step6896 : Forces 16 158 12 [1,3,10,0,0,6,0,9,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12300⟩, step12301⟩, True.intro⟩, step12302⟩, True.intro⟩, True.intro⟩, step12303⟩, True.intro⟩, step12304⟩, step12305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6897 : Forces 16 158 12 [1,3,10,0,0,6,0,9,0,11,8,0,0,5,2] [] Required := by
  refine priced 9999 [(323,p 0x3ef9ec58f628c98941728e62678c41862083102),(322,p 0x3ef9ec58f628c96941528e62278c41862083102),(323,p 0x1f6cc62ca92941120e61a48841842082102),(322,p 0x7cc630a9294111ce61a2108)] ?_
  decide +kernel

theorem step6898 : Forces 16 158 12 [1,3,10,0,0,6,0,9,0,0,8,11,0,5,2] [] Required := by
  refine priced 10004 [(217,p 0x3e7b583dab3ec98941728e62678c41862083102),(218,p 0x3e7b583dab3ec98941528e62678c41862083102),(435,p 0x3e7b583dab32b96941324e62268a41852082102),(217,p 0x1f35ac2ea92941120e61a48841842082102),(217,p 0x39ce)] ?_
  decide +kernel

theorem step6899 : Forces 16 158 12 [1,3,10,0,0,6,0,9,0,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step3103 : Forces 16 158 11 [1,3,10,0,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6893⟩, step6894⟩, True.intro⟩, step6895⟩, True.intro⟩, step6896⟩, step6897⟩, True.intro⟩, step6898⟩, step6899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6900 : Forces 16 158 12 [1,3,0,10,0,6,0,9,0,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ec96941728e626394834618830c2),(4,p 0x7df3d8b36c96941524e622394834518828c2),(4,p 0x7df318b2eb94941320e61e294824418820c2),(2,p 0x7cc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step6901 : Forces 16 158 12 [1,3,11,10,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(215,p 0x3ef9ec59b64b4a0a92731120a40e51862883142),(108,p 0x3ef9ec59b64b4a0a92730f18a40c51862883142),(215,p 0x3ef9ec5995cb4a0a92730f18a40c51862883142),(1613,p 0x1f64c62cbaa4a50447398314a)] ?_
  decide +kernel

theorem step6902 : Forces 16 158 12 [1,3,0,10,11,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f64b4a0b94730939439c834618830c2),(4,p 0x3ef9ec59b64b4a0a92730839439c834518828c2),(4,p 0x1f7cc62cbae52504c839839ca24418820c2),(2,p 0x3e63185494a439ce1c318818c2)] ?_
  decide +kernel

theorem step6903 : Forces 16 158 12 [1,3,0,10,0,6,11,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(200,p 0x3ef9ec59f64c4a05a4e2d262641483c718838c2),(200,p 0x3ef9ec59f64b4a05a4e29262241483c618830c2),(600,p 0x3ef9ac5995ca4a04a4e25261e314824418820c2),(133,p 0xfb663165d525281a294824418820c2)] ?_
  decide +kernel

theorem step6904 : Forces 16 158 12 [1,3,0,10,0,6,0,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(125,p 0x3ef9ec59f354918a4172ce626414834618830c2),(458,p 0x3ef9ec59b314916a41528e622394834618830c2),(167,p 0x3ef9cc5992d4916a41324e61e314824418820c2),(250,p 0x3ef9ac5972d4914a41324e61a314824418820c2),(83,p 0x3ed98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6905 : Forces 16 158 12 [1,3,0,10,0,6,0,9,0,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(648,p 0x3ef9ec58f628c96941728e622414834618830c2),(93,p 0x3ef9cc58c628b96941320e61a314824418820c2),(278,p 0x7db318b2a4a50448398314a24418820c2)] ?_
  decide +kernel

theorem step6906 : Forces 16 158 12 [1,3,0,10,0,6,0,9,0,0,8,11,0,5,2] [] Required := by
  refine priced 10002 [(847,p 0x3e7b583dab36c96941524e622394834518828c2),(43,p 0x3e7b583dab36c96941324e61e314824418820c2),(42,p 0x3e7b5835ab32b96941324e61a294824418820c2),(43,p 0x3e7b5835ab32b96941320e61a294824418820c2),(42,p 0x1f3dac32b94941320e61a294824418820c2),(42,p 0xf6b4caa4a50448398294a24418820c2),(43,p 0xf6b4baa4a50448398294a24418820c2)] ?_
  decide +kernel

theorem step12306 : Forces 16 158 13 [1,3,0,10,0,6,0,9,0,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step12307 : Forces 16 158 13 [1,3,12,10,0,6,0,9,0,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12308 : Forces 16 158 13 [1,3,0,10,12,6,0,9,0,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step12309 : Forces 16 158 13 [1,3,0,10,0,6,12,9,0,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12310 : Forces 16 158 13 [1,3,0,10,0,6,0,9,12,0,8,0,11,5,2] [] Required := by
  refine priced 10003 [(385,p 0xf9ec59f314916a41728e626414834618830c2),(128,p 0xf9ec59b314916a41528e622394834618830c2),(384,p 0xf9ac5972d4914a41320e61a314824418820c2),(257,p 0xf98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12311 : Forces 16 158 13 [1,3,0,10,0,6,0,9,0,12,8,0,11,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ec58f628c96941728e622414834618830c2),(555,p 0x7cc62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step12312 : Forces 16 158 13 [1,3,0,10,0,6,0,9,0,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ec96941728e626394834618830c2),(4,p 0x36c96941524e622394834518828c2),(4,p 0x2eb94941320e61e294824418820c2),(2,p 0xa92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step6907 : Forces 16 158 12 [1,3,0,10,0,6,0,9,0,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step12306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12307⟩, True.intro⟩, step12308⟩, True.intro⟩, step12309⟩, True.intro⟩, step12310⟩, step12311⟩, True.intro⟩, step12312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3104 : Forces 16 158 11 [1,3,0,10,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6901⟩, True.intro⟩, step6902⟩, True.intro⟩, step6903⟩, True.intro⟩, step6904⟩, step6905⟩, True.intro⟩, step6906⟩, step6907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3105 : Forces 16 158 11 [1,3,0,0,10,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x7df3d8b3ec96941728e612728f34618830c2),(185,p 0x7df3d8b36c96941524e612728f34618830c2),(185,p 0x3ed98c5954c94a088e73091c318818c2),(185,p 0xf98c61525290e73891c318818c2),(185,p 0xd6b44a52)] ?_
  decide +kernel

theorem step3106 : Forces 16 158 11 [1,3,0,0,0,6,10,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(145,p 0x7df3d8b3ec98940b49c5a4c4d13c718838c2),(290,p 0x7df3d8b3ec96940b49c5a4c4d13c618830c2),(435,p 0x7df398b32b94940949c4a4c3cd24418820c2),(144,p 0x3ec98c5974c94a04a4e34924318818c2),(145,p 0x7d9318b2e4a522c91c318818c2),(145,p 0x1f318c2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step6908 : Forces 16 158 12 [1,3,0,0,0,6,0,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12313 : Forces 16 158 13 [1,3,11,0,0,6,0,9,10,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12314 : Forces 16 158 13 [1,3,11,12,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12315 : Forces 16 158 13 [1,3,11,0,12,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(580,p 0x1f7cf62cf98a48b520b94730939478c41862083102),(145,p 0x1f7cf62cc98a48b520a92730939478c41862083102),(145,p 0x1f64c62c52944473982108),(434,p 0x1f318c14a50739c2108)] ?_
  decide +kernel

theorem step12316 : Forces 16 158 13 [1,3,11,0,0,6,12,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12317 : Forces 16 158 13 [1,3,11,0,0,6,0,9,10,12,8,0,0,5,2] [] Required := by
  refine priced 9999 [(516,p 0x1f7cf62c7b14358918c4172ce62678c41862083102),(129,p 0xfbe7b16318a18c49528e62268c41862083102),(258,p 0x3ec98c59120e61a58841842082102),(452,p 0x3e63181ce7162108)] ?_
  decide +kernel

theorem step12318 : Forces 16 158 13 [1,3,11,0,0,6,0,9,10,0,8,12,0,5,2] [] Required := by
  refine priced 10001 [(109,p 0x1f3dac1ed59f314918a41728e62678c41862083102),(108,p 0x1f3dac1ed59b314918a41728e62678c41862083102),(435,p 0x1f3dac1ed599314916a41524e62268c41852082902),(218,p 0x1f3dac1ed5992d4916a41324e62268a41842082102),(217,p 0x1f3dac1cd5992d4916a41324e61e68841842082102)] ?_
  decide +kernel

theorem step12319 : Forces 16 158 13 [1,3,11,0,0,6,0,9,10,0,8,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step6909 : Forces 16 158 12 [1,3,11,0,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12314⟩, step12315⟩, True.intro⟩, step12316⟩, True.intro⟩, True.intro⟩, step12317⟩, True.intro⟩, step12318⟩, step12319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6910 : Forces 16 158 12 [1,3,0,11,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(125,p 0x3ef9ec59f354918a4172ce626414834618830c2),(458,p 0x3ef9ec59b314916a41528e622394834618830c2),(167,p 0x3ef9cc5992d4916a41324e61e314824418820c2),(250,p 0x3ef9ac5972d4914a41324e61a314824418820c2),(83,p 0x3ed98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6911 : Forces 16 158 12 [1,3,0,0,11,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(415,p 0x3ef9ec59f354918a41728e612728f34618830c2),(310,p 0x3ef9ec599314916a41524e612728f34618830c2),(35,p 0x3ef9ec5992d4914a41324e610728d24418820c2),(276,p 0xf98c60a52888e73091c318818c2),(87,p 0x3e6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step6912 : Forces 16 158 12 [1,3,0,0,0,6,11,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x3ef9ec59f354918a40c51c5a8c4d13c718838c2),(98,p 0xfbe731664b524529044d24418820c2),(392,p 0xfbe6b165cb524529044d24418820c2),(392,p 0xfbe63165cb52452903cb24418820c2),(99,p 0x1f64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step6913 : Forces 16 158 12 [1,3,0,0,0,6,0,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step6914 : Forces 16 158 12 [1,3,0,0,0,6,0,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step12320 : Forces 16 158 13 [1,3,0,0,0,6,0,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12321 : Forces 16 158 13 [1,3,12,0,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step17392 : Forces 16 158 14 [1,3,0,12,0,6,0,9,10,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17393 : Forces 16 158 14 [1,3,13,12,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17394 : Forces 16 158 14 [1,3,0,12,13,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step17395 : Forces 16 158 14 [1,3,0,12,0,6,13,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step17396 : Forces 16 158 14 [1,3,0,12,0,6,0,9,10,13,8,0,11,5,2] [] Required := by
  refine priced 10003 [(192,p 0x7cf62c7b14358918c41728e626414834618830c2),(193,p 0x3e7b163d8a18c49728e626414834618830c2),(128,p 0x3e7b16358a18c49528e622394834618830c2),(641,p 0xf98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step17397 : Forces 16 158 14 [1,3,0,12,0,6,0,9,10,0,8,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12322 : Forces 16 158 13 [1,3,0,12,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step17392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17393⟩, True.intro⟩, step17394⟩, True.intro⟩, step17395⟩, True.intro⟩, True.intro⟩, step17396⟩, True.intro⟩, step17397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12323 : Forces 16 158 13 [1,3,0,0,12,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step12324 : Forces 16 158 13 [1,3,0,0,0,6,12,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12325 : Forces 16 158 13 [1,3,0,0,0,6,0,9,10,12,8,0,11,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12326 : Forces 16 158 13 [1,3,0,0,0,6,0,9,10,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6915 : Forces 16 158 12 [1,3,0,0,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step12320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12321⟩, step12322⟩, step12323⟩, True.intro⟩, step12324⟩, True.intro⟩, True.intro⟩, step12325⟩, True.intro⟩, step12326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3107 : Forces 16 158 11 [1,3,0,0,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6909⟩, step6910⟩, step6911⟩, True.intro⟩, step6912⟩, True.intro⟩, True.intro⟩, step6913⟩, True.intro⟩, step6914⟩, step6915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3108 : Forces 16 158 11 [1,3,0,0,0,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x7df3d8b1ec51931282e51cc44f34618830c2),(1,p 0x7df3d8b1ec5192d282e51cc44f34618830c2),(1,p 0xf98c61525282241cc34924318818c2)] ?_
  decide +kernel

theorem step3109 : Forces 16 158 11 [1,3,0,0,0,6,0,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x7cf6b07b567d931282e51cc4cf34618830c2),(3,p 0x7cf6b07b566d92d282a49cc44f34518828c2),(1,p 0x7cf6b07b5665729282649cc3cb24418820c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step6916 : Forces 16 158 12 [1,3,0,0,0,6,0,9,0,0,8,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6917 : Forces 16 158 12 [1,3,11,0,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step12327 : Forces 16 158 13 [1,3,0,11,0,6,0,9,0,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step12328 : Forces 16 158 13 [1,3,12,11,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12329 : Forces 16 158 13 [1,3,0,11,12,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(217,p 0xf9ec59f64b4a0b94730939441c834618830c2),(218,p 0xf9ec59f64b4a0b94730939439c834618830c2),(217,p 0xf9ec59b64b4a0a92730839439c834618830c2),(218,p 0xf9ec5995cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step12330 : Forces 16 158 13 [1,3,0,11,0,6,12,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(513,p 0xf9ec59f64b4a05a4e292622414834618830c2),(513,p 0xf9ac5975ca4a04a4e25261e314824418820c2),(256,p 0x63185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step17398 : Forces 16 158 14 [1,3,0,11,0,6,0,9,12,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17399 : Forces 16 158 14 [1,3,13,11,0,6,0,9,12,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17400 : Forces 16 158 14 [1,3,0,11,13,6,0,9,12,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(532,p 0x7cf62cf98a48b520b94730939439c834618830c2),(106,p 0x7cf62cd98a48b520a92730839439c834618830c2),(107,p 0x7cf62cc96a48b520992730839439c834618830c2),(106,p 0x7cf62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step17401 : Forces 16 158 14 [1,3,0,11,0,6,13,9,12,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17402 : Forces 16 158 14 [1,3,0,11,0,6,0,9,12,13,8,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step17403 : Forces 16 158 14 [1,3,0,11,0,6,0,9,12,0,8,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step12331 : Forces 16 158 13 [1,3,0,11,0,6,0,9,12,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step17398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17399⟩, True.intro⟩, step17400⟩, True.intro⟩, step17401⟩, True.intro⟩, True.intro⟩, step17402⟩, True.intro⟩, step17403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12332 : Forces 16 158 13 [1,3,0,11,0,6,0,9,0,12,8,0,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ec58f628c96941728e622414834618830c2),(555,p 0x7cc62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step12333 : Forces 16 158 13 [1,3,0,11,0,6,0,9,0,0,8,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ec96941728e626394834618830c2),(4,p 0x36c96941524e622394834518828c2),(4,p 0x2eb94941320e61e294824418820c2),(2,p 0xa92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step6918 : Forces 16 158 12 [1,3,0,11,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12328⟩, True.intro⟩, step12329⟩, True.intro⟩, step12330⟩, True.intro⟩, step12331⟩, step12332⟩, True.intro⟩, step12333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6919 : Forces 16 158 12 [1,3,0,0,11,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6920 : Forces 16 158 12 [1,3,0,0,0,6,11,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step12334 : Forces 16 158 13 [1,3,0,0,0,6,0,9,11,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12335 : Forces 16 158 13 [1,3,12,0,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step17404 : Forces 16 158 14 [1,3,0,12,0,6,0,9,11,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17405 : Forces 16 158 14 [1,3,13,12,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17406 : Forces 16 158 14 [1,3,0,12,13,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(532,p 0x7cf62cf98a48b520b94730939439c834618830c2),(106,p 0x7cf62cd98a48b520a92730839439c834618830c2),(107,p 0x7cf62cc96a48b520992730839439c834618830c2),(106,p 0x7cf62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step17407 : Forces 16 158 14 [1,3,0,12,0,6,13,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17408 : Forces 16 158 14 [1,3,0,12,0,6,0,9,11,13,8,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x7cf62c7b14358918c4172ce626414834618830c2),(3,p 0xe98c59120e61a314824418820c2)] ?_
  decide +kernel

theorem step17409 : Forces 16 158 14 [1,3,0,12,0,6,0,9,11,0,8,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12336 : Forces 16 158 13 [1,3,0,12,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step17404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17405⟩, True.intro⟩, step17406⟩, True.intro⟩, step17407⟩, True.intro⟩, True.intro⟩, step17408⟩, True.intro⟩, step17409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12337 : Forces 16 158 13 [1,3,0,0,12,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(421,p 0xf9ec59f314916a41728e612728f34618830c2),(211,p 0xf9ec59b314916a41528e612728f34618830c2),(210,p 0xf9ec5992d4916a41324e610728d2c418820c2),(316,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step12338 : Forces 16 158 13 [1,3,0,0,0,6,12,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(233,p 0xf9ec59f314916a40b51c528c4d134618830c2),(232,p 0xf9ec59d314916a40b51c528c4cf34618830c2),(155,p 0x3e7b1664b524529044d24418820c2),(543,p 0x3e63165cb52452903cb24418820c2),(77,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step12339 : Forces 16 158 13 [1,3,0,0,0,6,0,9,11,12,8,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step12340 : Forces 16 158 13 [1,3,0,0,0,6,0,9,11,0,8,12,10,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step6921 : Forces 16 158 12 [1,3,0,0,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12335⟩, step12336⟩, step12337⟩, True.intro⟩, step12338⟩, True.intro⟩, True.intro⟩, step12339⟩, True.intro⟩, step12340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6922 : Forces 16 158 12 [1,3,0,0,0,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine priced 10002 [(83,p 0x1f3d8b1ec5192d282e51cc45134618830c2),(584,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(83,p 0x1f398b18c5172d282649cc3cd24418820c2),(83,p 0xe98c59729282241cc34b24418820c2),(250,p 0x18c61525282239cc3491c318818c2),(84,p 0x18c61325282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step6923 : Forces 16 158 12 [1,3,0,0,0,6,0,9,0,0,8,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d92d282e51cc4cf34618830c2),(4,p 0x6d92d282a49cc44f34518828c2),(4,p 0x5d729282641cc3cb24418820c2),(2,p 0x5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step3110 : Forces 16 158 11 [1,3,0,0,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step6916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6917⟩, step6918⟩, step6919⟩, True.intro⟩, step6920⟩, True.intro⟩, step6921⟩, step6922⟩, True.intro⟩, step6923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1334 : Forces 16 158 10 [1,3,0,0,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step3102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3103⟩, step3104⟩, step3105⟩, True.intro⟩, step3106⟩, True.intro⟩, step3107⟩, step3108⟩, True.intro⟩, step3109⟩, step3110⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
