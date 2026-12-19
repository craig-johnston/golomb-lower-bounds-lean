import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2967 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282e51cc4cf34618830c2),(4,p 0xfbef9ab5192d282a49cc44f34518828c2),(4,p 0xfbec96b51729282641cc3cb24418820c2),(2,p 0x3ec96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6644 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941728e62678c41862083102),(4,p 0x7df7cd5a8c96941524e62278c41852082902),(4,p 0x7df64b5a8b94941320e61e58841842082102),(2,p 0x1f64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step6645 : Forces 16 158 12 [1,3,10,11,0,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(199,p 0x3efbe6ad464b4a0a9473111ca40c51862883142),(85,p 0x3efbe6ad464b4a0a9273111ca40c51862883142),(199,p 0x3efbe62d464b4a0a92730f18a40c51862883142),(85,p 0x3efb662d45ca4a0992730f18a40c51862883142),(398,p 0x7df64c5a8b94941120e61a3148),(795,p 0x1f6592d6a2a4a50448398314a)] ?_
  decide +kernel

theorem step6646 : Forces 16 158 12 [1,3,10,0,11,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x3efbe7ad464b4a0b94730939478c41862083102),(244,p 0x3efbe6ad464b4a0a94730939478c41862083102),(488,p 0x7d92d6b12948739c2108),(243,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step6647 : Forces 16 158 12 [1,3,10,0,0,6,11,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(338,p 0x3efbe7ad464c4a05a4e29262688e41862083102),(608,p 0x3efb662d45ca4a04a4e25262268841842082102),(270,p 0xfb6c96b51525281a48841842082102),(203,p 0x3ecae5ad425291a2108)] ?_
  decide +kernel

theorem step6648 : Forces 16 158 12 [1,3,10,0,0,6,0,8,11,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(89,p 0x3efbe72d4316918b41728e62678c41862083102),(357,p 0x3efbe72d4316918b41528e62268c41862083102),(179,p 0x3efbe62d4316916b41528e62268c41862083102),(417,p 0x1f7d92d6a16b49320e61e58841842082102),(327,p 0xfb2b96b5111ce61a2108)] ?_
  decide +kernel

theorem step6649 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,9,11,0,0,5,2] [] Required := by
  refine priced 9999 [(323,p 0x3ef9ec58f628c98941728e62678c41862083102),(322,p 0x3ef9ec58f628c96941528e62278c41862083102),(323,p 0x1f6cc62ca92941120e61a48841842082102),(322,p 0x7cc630a9294111ce61a2108)] ?_
  decide +kernel

theorem step6650 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,9,0,11,0,5,2] [] Required := by
  refine priced 9998 [(23,p 0x3e7b587cf5a8c98941728e62a89041872083902),(12,p 0x3e7b587cf5a8c98941528e62688e41862083102),(456,p 0x3e7b587cf5a8c98941528e62678c41862083102),(11,p 0x3e7b587cd5a8c96941528e62678c41862083102),(316,p 0x3e7b5864c5a8b94941320e61e58841842082102),(350,p 0x3e7b5864c5a8a94941120e61e58841842082102),(140,p 0x12948739c294a)] ?_
  decide +kernel

theorem step6651 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step2968 : Forces 16 158 11 [1,3,10,0,0,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6645⟩, step6646⟩, True.intro⟩, step6647⟩, True.intro⟩, step6648⟩, True.intro⟩, step6649⟩, step6650⟩, step6651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2969 : Forces 16 158 11 [1,3,0,10,0,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 9997 [(490,p 0x7df7cf5a8c96941728e622414834618830c2),(490,p 0x7df64c5a8b94941320e61e314824418820c2),(98,p 0x7df64b5a8b94941120e61a314824418820c2),(98,p 0x7db5cb5a8a9494111ce61a294824418820c2),(197,p 0xd6b44a52)] ?_
  decide +kernel

theorem step2970 : Forces 16 158 11 [1,3,0,0,10,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(10,p 0x7df7cf5a8c98941728e614729134618830c2),(179,p 0x7df7cf5a8c96941728e612729134618830c2),(325,p 0x7df7cf5a8c96941528e612729134618830c2),(199,p 0x7df7cf5a8c96941528e612728f34618830c2),(10,p 0x7df7cd5a8c96941528e612728f34618830c2),(42,p 0x7df64b5a8a92941120e60e728b1c318818c2),(294,p 0xfb25ad65494a039ce1c318818c2),(105,p 0xe98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step2971 : Forces 16 158 11 [1,3,0,0,0,6,10,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(279,p 0x7df7cf5a8c98940b49c5a4c4d13c618830c2),(69,p 0x7df7cf5a8c96940b49c524c4d134618830c2),(70,p 0x7df7cf5a8c96940b49c524c45134618830c2),(70,p 0x7df7cf5a8c96940a49c524c45134618830c2),(139,p 0x7df74c5a8b94940a49c4a4c44d24418820c2),(140,p 0x3efb262d45ca4a04a4e3cb24418820c2),(69,p 0x3efb262d454a4a04a4e3cb24418820c2),(140,p 0x3efb25ad454a4a04a4e3cb24418820c2),(313,p 0x1f64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step2972 : Forces 16 158 11 [1,3,0,0,0,6,0,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(205,p 0x7df7cf5a862d231682e51cc4cf34618830c2),(154,p 0x7df7cf5a862d22d682e51cc4cf34618830c2),(205,p 0x7df7cf5a862d22d682a51cc4cf34618830c2),(205,p 0x3efb25ad42d692641cc3cd24418820c2),(257,p 0x3efb25ad42d692641cc34b24418820c2),(102,p 0x1f6572d6a2239cc3491c318818c2),(51,p 0x1f64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step2973 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x7df3d8b1ec51931282e51cc44f34618830c2),(1,p 0x7df3d8b1ec5192d282e51cc44f34618830c2),(1,p 0xf98c61525282241cc34924318818c2)] ?_
  decide +kernel

theorem step2974 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 9998 [(44,p 0x7cf6b0f9eb51931282e51cc4cf34618830c2),(351,p 0x7cf6b0f9eb51931282a51cc4cf34618830c2),(44,p 0x7cf6b0f9eb51931282a51cc44f34618830c2),(131,p 0x7cf6b0f9eb5192d282a51cc44f34618830c2),(132,p 0x7cf6b0c98b51729282641cc44d24418820c2),(87,p 0x7cf6b0c98b51729282641cc3cb24418820c2),(88,p 0x7cf6b0c98b51529282641cc3cb24418820c2),(44,p 0x7cf6b0c96b51529282641cc3cb24418820c2),(175,p 0x7cf6b0c96b51529282641cc3c924418820c2)] ?_
  decide +kernel

theorem step6652 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6653 : Forces 16 158 12 [1,3,11,0,0,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6654 : Forces 16 158 12 [1,3,0,11,0,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622414834618830c2),(277,p 0x1f64b5a8b94941320e61e314824418820c2),(278,p 0x1f64b5a8b94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step6655 : Forces 16 158 12 [1,3,0,0,11,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6656 : Forces 16 158 12 [1,3,0,0,0,6,11,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step6657 : Forces 16 158 12 [1,3,0,0,0,6,0,8,11,9,0,0,10,5,2] [] Required := by
  refine priced 10006 [(152,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(151,p 0x1f7cf5a86ad231682e51cc4cf34618830c2),(152,p 0x1f7cf5a862d231682e51cc4cf34618830c2),(454,p 0xfb25ad42d692641cc3cd24418820c2),(152,p 0xfb25ad42d692241cc34d24418820c2),(151,p 0x6572d6a2239cc3491c318818c2),(152,p 0x64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step6658 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,9,11,0,10,5,2] [] Required := by
  refine priced 9999 [(650,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(163,p 0x1f358b18c5172d282641cc3cd24418820c2),(325,p 0x18c61525282239cc3491c318818c2),(82,p 0x631825292239cc2c91c318818c2)] ?_
  decide +kernel

theorem step6659 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,9,0,11,10,5,2] [] Required := by
  refine priced 9997 [(90,p 0xf9eb5192d282e51cc4d134618830c2),(270,p 0xf9eb5192d282e51cc4cf34618830c2),(90,p 0xf9eb5192d282a51cc44f34618830c2),(271,p 0xe98b51729282641cc3cd24418820c2),(360,p 0xc96b51529282241cc3cd24418820c2),(270,p 0xc96b51529282239cc3491c318818c2)] ?_
  decide +kernel

theorem step2975 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step6652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6653⟩, step6654⟩, step6655⟩, True.intro⟩, step6656⟩, True.intro⟩, step6657⟩, True.intro⟩, step6658⟩, step6659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1305 : Forces 16 158 10 [1,3,0,0,0,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step2967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2968⟩, step2969⟩, step2970⟩, True.intro⟩, step2971⟩, True.intro⟩, step2972⟩, True.intro⟩, step2973⟩, step2974⟩, step2975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2976 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d92d282e51cc4cf34618830c2),(4,p 0xfbe7b166d92d282a49cc44f34518828c2),(4,p 0xfbe63165d729282641cc3cb24418820c2),(2,p 0x3e63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6660 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ec96941728e62678c41862083102),(4,p 0x7df3d8b36c96941524e62278c41852082902),(4,p 0x7df318b2eb94941320e61e58841842082102),(2,p 0x1f318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step6661 : Forces 16 158 12 [1,3,10,11,0,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(215,p 0x3ef9ec59b64b4a0a92731120a40e51862883142),(108,p 0x3ef9ec59b64b4a0a92730f18a40c51862883142),(215,p 0x3ef9ec5995cb4a0a92730f18a40c51862883142),(1613,p 0x1f64c62cbaa4a50447398314a)] ?_
  decide +kernel

theorem step6662 : Forces 16 158 12 [1,3,10,0,11,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(451,p 0x3ef9ec59f64b4a0b94730939478c41862083102),(151,p 0x3ef9ec59b64b4a0a92730939478c41862083102),(150,p 0x3ef9ec5995cb4a0a92730939468c41862083102),(376,p 0x7cc630a92948739c2108),(601,p 0x3663185494a439ce)] ?_
  decide +kernel

theorem step6663 : Forces 16 158 12 [1,3,10,0,0,6,11,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10005 [(350,p 0x3ef9ec59f64c4a05a4e2d262688e41872083902),(419,p 0x3ef9ac5995ca4a04a4e25261e68841842082102),(105,p 0x1f7cc62cbae525025271e58841842082102),(140,p 0xfb663165d325281a48841842082102),(315,p 0xfb663165d325281a2108),(140,p 0xfb263165d325281a2108)] ?_
  decide +kernel

theorem step12100 : Forces 16 158 13 [1,3,10,0,0,6,0,8,11,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12101 : Forces 16 158 13 [1,3,10,12,0,6,0,8,11,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12102 : Forces 16 158 13 [1,3,10,0,12,6,0,8,11,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f7cf62cf98a48b520b94730939478c41862083102),(180,p 0x1f7cf62cc98a48b520a94730939478c41862083102),(90,p 0x7cc63052944473982108),(540,p 0x1f318c14a50739c2108)] ?_
  decide +kernel

theorem step12103 : Forces 16 158 13 [1,3,10,0,0,6,12,8,11,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(153,p 0x1f7cf62cf9aa48c5205a8e2d462688e41872083902),(230,p 0x1f7cf62cd98a48b5205a8e29462678c41862083102),(422,p 0x7df3d8b325a922d482268a41842082102),(306,p 0x3ed98c5972d491a48841842082102),(230,p 0xfb263162d4a1a2108)] ?_
  decide +kernel

theorem step12104 : Forces 16 158 13 [1,3,10,0,0,6,0,8,11,12,9,0,0,5,2] [] Required := by
  refine priced 9999 [(516,p 0x1f7cf62c7b14358918c4172ce62678c41862083102),(129,p 0xfbe7b16318a18c49528e62268c41862083102),(258,p 0x3ec98c59120e61a58841842082102),(452,p 0x3e63181ce7162108)] ?_
  decide +kernel

theorem step12105 : Forces 16 158 13 [1,3,10,0,0,6,0,8,11,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(109,p 0x1f3dac1ed59f314918a41728e62678c41862083102),(108,p 0x1f3dac1ed59b314918a41728e62678c41862083102),(435,p 0x1f3dac1ed599314916a41524e62268c41852082902),(218,p 0x1f3dac1ed5992d4916a41324e62268a41842082102),(217,p 0x1f3dac1cd5992d4916a41324e61e68841842082102)] ?_
  decide +kernel

theorem step12106 : Forces 16 158 13 [1,3,10,0,0,6,0,8,11,0,9,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step6664 : Forces 16 158 12 [1,3,10,0,0,6,0,8,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12101⟩, step12102⟩, True.intro⟩, step12103⟩, True.intro⟩, True.intro⟩, step12104⟩, True.intro⟩, step12105⟩, step12106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6665 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,11,9,0,0,5,2] [] Required := by
  refine priced 9999 [(323,p 0x3ef9ec58f628c98941728e62678c41862083102),(322,p 0x3ef9ec58f628c96941528e62278c41862083102),(323,p 0x1f6cc62ca92941120e61a48841842082102),(322,p 0x7cc630a9294111ce61a2108)] ?_
  decide +kernel

theorem step6666 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,0,9,11,0,5,2] [] Required := by
  refine priced 10004 [(217,p 0x3e7b583dab3ec98941728e62678c41862083102),(218,p 0x3e7b583dab3ec98941528e62678c41862083102),(435,p 0x3e7b583dab32b96941324e62268a41852082102),(217,p 0x1f35ac2ea92941120e61a48841842082102),(217,p 0x39ce)] ?_
  decide +kernel

theorem step6667 : Forces 16 158 12 [1,3,10,0,0,6,0,8,0,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step2977 : Forces 16 158 11 [1,3,10,0,0,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6661⟩, step6662⟩, True.intro⟩, step6663⟩, True.intro⟩, step6664⟩, step6665⟩, True.intro⟩, step6666⟩, step6667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2978 : Forces 16 158 11 [1,3,0,10,0,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(351,p 0x7df3d8b3ec96941728e622414834618830c2),(44,p 0x7df3d8b36c96941728e622394834618830c2),(175,p 0x7df3d8b36c96941528e622394834618830c2),(176,p 0x7df358b2eb94941324e61e314824418820c2),(307,p 0x7df358b2eb94941320e61a314824418820c2),(43,p 0x7db318b2eb94941320e61a294824418820c2)] ?_
  decide +kernel

theorem step2979 : Forces 16 158 11 [1,3,0,0,10,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x7df3d8b3ec96941728e612728f34618830c2),(185,p 0x7df3d8b36c96941524e612728f34618830c2),(185,p 0x3ed98c5954c94a088e73091c318818c2),(185,p 0xf98c61525290e73891c318818c2),(185,p 0xd6b44a52)] ?_
  decide +kernel

theorem step2980 : Forces 16 158 11 [1,3,0,0,0,6,10,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(156,p 0x7df3d8b3ec98940b49c5a4c4d13c718838c2),(22,p 0x7df3d8b3ec96940b49c524c4d134618830c2),(268,p 0x7df3d8b3ec96940b49c524c4cf34618830c2),(22,p 0x7df3d8b3ac96940b49c524c44f34618830c2),(67,p 0x7df3d8b32b94940949c4a4c44d2c418820c2),(401,p 0x7df358b32b94940949c4a4c3cd24418820c2),(23,p 0x1f6cc62cba64a5034924418820c2),(301,p 0x1f318c2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step6668 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12107 : Forces 16 158 13 [1,3,11,0,0,6,0,8,10,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12108 : Forces 16 158 13 [1,3,11,12,0,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12109 : Forces 16 158 13 [1,3,11,0,12,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step12110 : Forces 16 158 13 [1,3,11,0,0,6,12,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step12111 : Forces 16 158 13 [1,3,11,0,0,6,0,8,10,12,9,0,0,5,2] [] Required := by
  refine priced 9999 [(516,p 0x1f7cf62c7b14358918c4172ce62678c41862083102),(129,p 0xfbe7b16318a18c49528e62268c41862083102),(258,p 0x3ec98c59120e61a58841842082102),(452,p 0x3e63181ce7162108)] ?_
  decide +kernel

theorem step12112 : Forces 16 158 13 [1,3,11,0,0,6,0,8,10,0,9,12,0,5,2] [] Required := by
  refine priced 10001 [(109,p 0x1f3dac1ed59f314918a41728e62678c41862083102),(108,p 0x1f3dac1ed59b314918a41728e62678c41862083102),(435,p 0x1f3dac1ed599314916a41524e62268c41852082902),(218,p 0x1f3dac1ed5992d4916a41324e62268a41842082102),(217,p 0x1f3dac1cd5992d4916a41324e61e68841842082102)] ?_
  decide +kernel

theorem step12113 : Forces 16 158 13 [1,3,11,0,0,6,0,8,10,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step6669 : Forces 16 158 12 [1,3,11,0,0,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12108⟩, step12109⟩, True.intro⟩, step12110⟩, True.intro⟩, True.intro⟩, step12111⟩, True.intro⟩, step12112⟩, step12113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6670 : Forces 16 158 12 [1,3,0,11,0,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(125,p 0x3ef9ec59f354918a4172ce626414834618830c2),(458,p 0x3ef9ec59b314916a41528e622394834618830c2),(167,p 0x3ef9cc5992d4916a41324e61e314824418820c2),(250,p 0x3ef9ac5972d4914a41324e61a314824418820c2),(83,p 0x3ed98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6671 : Forces 16 158 12 [1,3,0,0,11,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x3ef9ec59f314916a41728e612728f34618830c2),(2,p 0x3ef9ec59b314916a41524e610728f34518828c2),(1,p 0xf98c60a52888e73091c318818c2),(1,p 0x3e6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step6672 : Forces 16 158 12 [1,3,0,0,0,6,11,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 10007 [(313,p 0x3ef9ec59f354918a40b51c5a8c4d13c718838c2),(312,p 0xfbe7b1664b5245a9044d2c418820c2),(313,p 0xfbe6b165cb52452903cd24418820c2),(312,p 0x7d9318b2e529234924318818c2)] ?_
  decide +kernel

theorem step6673 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,11,9,0,0,5,2] [] Required := by
  refine priced 10003 [(180,p 0x1f7cf62c7b1431892e51cc4cf34618830c2),(270,p 0x1f7cf62c731431892a51cc44f34618830c2),(91,p 0x1f7cf62c6b1431892a51cc44f34618830c2),(450,p 0xfbe6b16318a2649cc3cd24418820c2),(270,p 0x1f318c1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step6674 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,0,9,11,0,5,2] [] Required := by
  refine priced 9999 [(120,p 0x3e7b583dab3a629231482e51cc4cf34618830c2),(422,p 0x3e7b583dab36629231482a51cc4cf34618830c2),(121,p 0x3e7b583dab3662922d482649cc3cd24418820c2),(361,p 0x3e7b583dab325a9229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step6675 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,0,9,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step2981 : Forces 16 158 11 [1,3,0,0,0,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6669⟩, step6670⟩, step6671⟩, True.intro⟩, step6672⟩, True.intro⟩, True.intro⟩, step6673⟩, True.intro⟩, step6674⟩, step6675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2982 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x7df3d8b1ec51931282e51cc44f34618830c2),(1,p 0x7df3d8b1ec5192d282e51cc44f34618830c2),(1,p 0xf98c61525282241cc34924318818c2)] ?_
  decide +kernel

theorem step2983 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x7cf6b07b567d931282e51cc4cf34618830c2),(3,p 0x7cf6b07b566d92d282a49cc44f34518828c2),(1,p 0x7cf6b07b5665729282649cc3cb24418820c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step6676 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,0,9,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6677 : Forces 16 158 12 [1,3,11,0,0,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step12114 : Forces 16 158 13 [1,3,0,11,0,6,0,8,0,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step12115 : Forces 16 158 13 [1,3,12,11,0,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12116 : Forces 16 158 13 [1,3,0,11,12,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(217,p 0xf9ec59f64b4a0b94730939441c834618830c2),(218,p 0xf9ec59f64b4a0b94730939439c834618830c2),(217,p 0xf9ec59b64b4a0a92730839439c834618830c2),(218,p 0xf9ec5995cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step12117 : Forces 16 158 13 [1,3,0,11,0,6,12,8,0,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(465,p 0xf9ec59f64b4a05a4e292622414834618830c2),(44,p 0xf9ec59b5cb4a0524e252622394834518828c2),(88,p 0xf9ec5995ca4a04a4e25261e314824418820c2),(421,p 0xf98c5975ca4a04a4e25261e314824418820c2),(155,p 0x3a63165d525281a294824418820c2)] ?_
  decide +kernel

theorem step12118 : Forces 16 158 13 [1,3,0,11,0,6,0,8,12,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(385,p 0xf9ec59f314916a41728e626414834618830c2),(128,p 0xf9ec59b314916a41528e622394834618830c2),(384,p 0xf9ac5972d4914a41320e61a314824418820c2),(257,p 0xf98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12119 : Forces 16 158 13 [1,3,0,11,0,6,0,8,0,12,9,0,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ec58f628c96941728e622414834618830c2),(555,p 0x7cc62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step12120 : Forces 16 158 13 [1,3,0,11,0,6,0,8,0,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ec96941728e626394834618830c2),(4,p 0x36c96941524e622394834518828c2),(4,p 0x2eb94941320e61e294824418820c2),(2,p 0xa92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step6678 : Forces 16 158 12 [1,3,0,11,0,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12115⟩, True.intro⟩, step12116⟩, True.intro⟩, step12117⟩, True.intro⟩, step12118⟩, step12119⟩, True.intro⟩, step12120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6679 : Forces 16 158 12 [1,3,0,0,11,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6680 : Forces 16 158 12 [1,3,0,0,0,6,11,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step12121 : Forces 16 158 13 [1,3,0,0,0,6,0,8,11,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12122 : Forces 16 158 13 [1,3,12,0,0,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step17323 : Forces 16 158 14 [1,3,0,12,0,6,0,8,11,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17324 : Forces 16 158 14 [1,3,13,12,0,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17325 : Forces 16 158 14 [1,3,0,12,13,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step17326 : Forces 16 158 14 [1,3,0,12,0,6,13,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step17327 : Forces 16 158 14 [1,3,0,12,0,6,0,8,11,13,9,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x7cf62c7b14358918c4172ce626414834618830c2),(3,p 0xe98c59120e61a314824418820c2)] ?_
  decide +kernel

theorem step17328 : Forces 16 158 14 [1,3,0,12,0,6,0,8,11,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12123 : Forces 16 158 13 [1,3,0,12,0,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step17323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17324⟩, True.intro⟩, step17325⟩, True.intro⟩, step17326⟩, True.intro⟩, True.intro⟩, step17327⟩, True.intro⟩, step17328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12124 : Forces 16 158 13 [1,3,0,0,12,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(184,p 0xf9ec59f314916a41728e612729134618830c2),(245,p 0xf9ec59f314916a41728e612728f34618830c2),(184,p 0xf9ec59d314916a41528e612728f34618830c2),(62,p 0xf9ec59b314916a41524e610728f34518828c2),(123,p 0xf9ec5992d4914a41324e610728d24418820c2),(429,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step12125 : Forces 16 158 13 [1,3,0,0,0,6,12,8,11,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(119,p 0xf9ec59f354916a40b51c5a8c4d13c618830c2),(357,p 0xf9ec59b314916a40b51c528c4cf34618830c2),(417,p 0x3e7b1664b5245a903cd2c418820c2),(59,p 0x3e6b165cb52452903cd24418820c2),(298,p 0xc6305a942c91c318818c2)] ?_
  decide +kernel

theorem step12126 : Forces 16 158 13 [1,3,0,0,0,6,0,8,11,12,9,0,10,5,2] [] Required := by
  refine priced 9999 [(370,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(124,p 0xf9ec58f628631231882e51cc4cf34618830c2),(123,p 0x7cf62c7b1431892e51cc44f34618830c2),(247,p 0x1b318b2241cc34b24418820c2),(371,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step12127 : Forces 16 158 13 [1,3,0,0,0,6,0,8,11,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6681 : Forces 16 158 12 [1,3,0,0,0,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12122⟩, step12123⟩, step12124⟩, True.intro⟩, step12125⟩, True.intro⟩, True.intro⟩, step12126⟩, True.intro⟩, step12127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6682 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,11,9,0,10,5,2] [] Required := by
  refine priced 10002 [(83,p 0x1f3d8b1ec5192d282e51cc45134618830c2),(584,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(83,p 0x1f398b18c5172d282649cc3cd24418820c2),(83,p 0xe98c59729282241cc34b24418820c2),(250,p 0x18c61525282239cc3491c318818c2),(84,p 0x18c61325282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step6683 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,0,9,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d92d282e51cc4cf34618830c2),(4,p 0x6d92d282a49cc44f34518828c2),(4,p 0x5d729282641cc3cb24418820c2),(2,p 0x5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step2984 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step6676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6677⟩, step6678⟩, step6679⟩, True.intro⟩, step6680⟩, True.intro⟩, step6681⟩, step6682⟩, True.intro⟩, step6683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1306 : Forces 16 158 10 [1,3,0,0,0,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step2976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2977⟩, step2978⟩, step2979⟩, True.intro⟩, step2980⟩, True.intro⟩, step2981⟩, step2982⟩, True.intro⟩, step2983⟩, step2984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1307 : Forces 16 158 10 [1,3,0,0,0,6,0,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 10004 [(541,p 0xf9ed61f7d931282a51cc4cf34618830c2),(135,p 0xf9ed61b65729282649cc3cd2c418820c2),(135,p 0xf9ed61b65729282649cc3cb24418820c2),(270,p 0xf9ed6195d525282641cc3cb24418820c2)] ?_
  decide +kernel

end Pure16L158
