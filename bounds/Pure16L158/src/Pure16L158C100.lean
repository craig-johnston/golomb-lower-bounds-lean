import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3606 : Forces 16 158 11 [1,3,0,0,9,0,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282ea92628f34618830c2),(4,p 0xfbef9ab5192d282a990628f34518828c2),(4,p 0xfbec96b51729282688e628b24418820c2),(2,p 0x3ec96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step7969 : Forces 16 158 12 [1,3,10,0,9,0,0,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step7970 : Forces 16 158 12 [1,3,10,11,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step13598 : Forces 16 158 13 [1,3,10,0,9,11,0,6,0,8,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0b94730939478c41862083102),(4,p 0x3efbe6ad464b4a0a92730839478c41852082902),(4,p 0x3efb25ad45ca4a0990730739458841842082102),(2,p 0x7d92d6b12948739c2108)] ?_
  decide +kernel

theorem step13599 : Forces 16 158 13 [1,3,10,12,9,11,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0b94730939439c8),(4,p 0x3efbe6ad464b4a0a92730839439c8),(4,p 0x1f7d92d6a2e52504c839839ca),(2,p 0x3ec96b5894a439ce)] ?_
  decide +kernel

theorem step13600 : Forces 16 158 13 [1,3,10,0,9,11,12,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(163,p 0x1f7df3d6a3262502d2714930a49489041872083902),(487,p 0x1f7df3d6a325a502d2714930949478c41862083102),(488,p 0xfb25ad64c94a02108),(244,p 0x3ec96b5894a42108),(651,p 0x6318)] ?_
  decide +kernel

theorem step13601 : Forces 16 158 13 [1,3,10,0,9,11,0,6,12,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step13602 : Forces 16 158 13 [1,3,10,0,9,11,0,6,0,8,12,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step13603 : Forces 16 158 13 [1,3,10,0,9,11,0,6,0,8,0,12,0,5,2] [] Required := by
  refine priced 9998 [(649,p 0x1f3dac3e7ad464c4a0a94730939478c41862083102),(130,p 0x1f3dac3262d454a4a0990730839468a41842082102),(130,p 0x1f3dac325ad454a4a0990730839458841842082102),(260,p 0x1ad6894a439ce),(130,p 0xd6b439ce),(259,p 0x6b5a)] ?_
  decide +kernel

theorem step13604 : Forces 16 158 13 [1,3,10,0,9,11,0,6,0,8,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b12948739c2108)] ?_
  decide +kernel

theorem step7971 : Forces 16 158 12 [1,3,10,0,9,11,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13599⟩, True.intro⟩, True.intro⟩, step13600⟩, True.intro⟩, step13601⟩, True.intro⟩, step13602⟩, step13603⟩, step13604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7972 : Forces 16 158 12 [1,3,10,0,9,0,11,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3efbe7ad464c4a05a4e54a31488e41872083902),(1,p 0x3efbe6ad45cb4a0524e4c831478a41852082902),(6,p 0x3efbe62d45cb4a0524e4c831468a41852082902),(2,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x7d95cb5a84a523c63142108),(7,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step7973 : Forces 16 158 12 [1,3,10,0,9,0,0,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(211,p 0x3efbe6ad4316918b4154c831468c41852082902),(842,p 0x3efb662d42d6916b4154c831468a41852082902),(210,p 0xfb6c96b5113463142108),(105,p 0xfb25ad63c63182108),(843,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step7974 : Forces 16 158 12 [1,3,10,0,9,0,0,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(403,p 0x3ef9ec58f628c98941754931488c41862083102),(242,p 0x3ef9ec58f628c9694174c831478c41862083102),(40,p 0x3ef9ec58d628b96941544831468a41852082902),(41,p 0x3ef9ac58c628b96941544831458a41852082902),(262,p 0x1f318c2a4a504463182108),(262,p 0x7cc6304a524463182108)] ?_
  decide +kernel

theorem step7975 : Forces 16 158 12 [1,3,10,0,9,0,0,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 9999 [(32,p 0x3e7b587cf5a8c98941754a31478c41862083102),(354,p 0x3e7b587cf5a8c98941554931478c41862083102),(193,p 0x3e7b587cd5a8c9694154c831468a41852082902),(128,p 0x3e7b586cc5a8b94941544831468a41852082902),(418,p 0x3e7b5864c5a8a94941344731458841842082102),(33,p 0x35ad1e318c)] ?_
  decide +kernel

theorem step7976 : Forces 16 158 12 [1,3,10,0,9,0,0,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step3607 : Forces 16 158 11 [1,3,10,0,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7970⟩, True.intro⟩, step7971⟩, step7972⟩, True.intro⟩, step7973⟩, True.intro⟩, step7974⟩, step7975⟩, step7976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3608 : Forces 16 158 11 [1,3,0,10,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(40,p 0x7df7cd5a8c969417549314418834618830c2),(773,p 0x7df7cd5a8c9694154c8314398834518828c2),(80,p 0x7df64c5a8b9694154c831439882c518828c2),(99,p 0x7df64b5a8b96941544831431882c518828c2),(20,p 0x7df5cb5a8a94941344731431882c518828c2),(139,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step3609 : Forces 16 158 11 [1,3,0,0,9,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x7df7cf5a8c98941728e614729134618830c2),(166,p 0x7df7cf5a8c98941528e612729134618830c2),(207,p 0x7df7cf5a8c96941528e612729134618830c2),(166,p 0x7df7cf5a8c96941528e612728f34618830c2),(83,p 0x7df7ce5a8c96941528e612728f34618830c2),(42,p 0x7df64b5a8a94941120e60e728b24318818c2),(249,p 0x3ec96b59525281073891c318818c2),(207,p 0x3ec96b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step3610 : Forces 16 158 11 [1,3,0,0,9,0,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(236,p 0x7df7cf5a8c96940b49ca92629134618830c2),(437,p 0x7df7cd5a8b96940a49c990628d2c518828c2),(202,p 0x7df6cc5a8b96940a49c990628d2c518828c2),(169,p 0x7df64c5a8a94940949c890628b24418820c2),(101,p 0x3ecae5ad45494a078c62891c318818c2),(33,p 0x3ac96b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step3611 : Forces 16 158 11 [1,3,0,0,9,0,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(125,p 0x7df7cf5a862d231682ea92629134618830c2),(104,p 0x7df7cf5a862d231682ea92628f34618830c2),(124,p 0x7df7cd5a862d22d682aa92628f34618830c2),(541,p 0x7df74c5a862d22d682a990628d2c518828c2),(21,p 0x1f7d92d6a2678c628b24318818c2),(83,p 0x7db2d6b2268c628b1c318818c2),(104,p 0x7db2d6b2268c62891c318818c2),(83,p 0x7d92d6b1e68c62891c318818c2)] ?_
  decide +kernel

theorem step3612 : Forces 16 158 11 [1,3,0,0,9,0,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10000 [(551,p 0x7df3d8b1ec5192d282ea92628f34618830c2),(43,p 0x7df3d8b1ac5172d282e990628d2c518828c2),(192,p 0x7df3d8b1ac5172d282a890628d2c518828c2),(43,p 0x7df398b18c5172d282a890628d2c518828c2),(13,p 0x3ec98c5972d282a88e628d2c518828c2),(102,p 0x3e63185494a088c63091c318818c2),(13,p 0xf98c6094a488c63091c318818c2),(103,p 0x1ed6894a488c63091c318818c2)] ?_
  decide +kernel

theorem step3613 : Forces 16 158 11 [1,3,0,0,9,0,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x7cf6b0f9eb51931282aa92628f34618830c2),(371,p 0x7cf6b0f98b5172d282a990628d2c518828c2),(370,p 0x7cf6b0c98b51529282688e628b24418820c2)] ?_
  decide +kernel

theorem step7977 : Forces 16 158 12 [1,3,0,0,9,0,0,6,0,8,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step7978 : Forces 16 158 12 [1,3,11,0,9,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7979 : Forces 16 158 12 [1,3,0,11,9,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1f7cd5a8c9694154c8314398834518828c2),(172,p 0x1f6cc5a8b9694154c831431882c518828c2)] ?_
  decide +kernel

theorem step7980 : Forces 16 158 12 [1,3,0,0,9,11,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 42 [(1,p 0x1f7cf5a8c96941528e612729134618830c2),(2,p 0x1f7cf5a8c96941528e612728f34618830c2),(1,p 0xdae5ad45494a088e73091c318818c2),(1,p 0xc96b59525281073891c318818c2)] ?_
  decide +kernel

theorem step7981 : Forces 16 158 12 [1,3,0,0,9,0,11,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step7982 : Forces 16 158 12 [1,3,0,0,9,0,0,6,11,8,0,0,10,5,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step7983 : Forces 16 158 12 [1,3,0,0,9,0,0,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 99 [(2,p 0x1f3d8b1ec5192d282ea92629134618830c2),(3,p 0x1f3d8b1ec5192d282ea92628f34618830c2),(3,p 0x1f3d8b1ac5172d282a890628d2c518828c2),(1,p 0x18c61525282268c628b1c318818c2),(1,p 0x18c61525282268c62891c318818c2),(2,p 0x63184c94a088c63091c318818c2)] ?_
  decide +kernel

theorem step7984 : Forces 16 158 12 [1,3,0,0,9,0,0,6,0,8,0,11,10,5,2] [] Required := by
  refine priced 13 [(1,p 0xf9ab5192d282a990628f34518828c2),(1,p 0xb96b51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step3614 : Forces 16 158 11 [1,3,0,0,9,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step7977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7978⟩, step7979⟩, True.intro⟩, step7980⟩, step7981⟩, True.intro⟩, step7982⟩, True.intro⟩, step7983⟩, step7984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1462 : Forces 16 158 10 [1,3,0,0,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3607⟩, step3608⟩, True.intro⟩, step3609⟩, step3610⟩, True.intro⟩, step3611⟩, True.intro⟩, step3612⟩, step3613⟩, step3614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3615 : Forces 16 158 11 [1,3,0,0,0,9,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282e51cc4cf34618830c2),(4,p 0xfbef9ab5192d282a49cc44f34518828c2),(4,p 0xfbec96b51729282641cc3cb24418820c2),(2,p 0x3ec96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step7985 : Forces 16 158 12 [1,3,10,0,0,9,0,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941728e62678c41862083102),(4,p 0x7df7cd5a8c96941524e62278c41852082902),(4,p 0x7df64b5a8b94941320e61e58841842082102),(2,p 0x1f64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step7986 : Forces 16 158 12 [1,3,10,11,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(313,p 0x3efbe7ad464c4a0b94731320a40c51862883142),(220,p 0x3efbe6ad45cb4a0a92731118a40c51852882942),(219,p 0x3efbe62d45cb4a0a92731118a40a51852882942),(94,p 0x7df64b5a8a94941320e61a2948),(157,p 0x7df64b5a8a94941120e61a2948),(188,p 0x1f6572d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step7987 : Forces 16 158 12 [1,3,10,0,11,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(169,p 0x3efbe7ad464c4a0a94730939478c41862083102),(339,p 0x3efbe7ad464b4a0a94730939478c41862083102),(170,p 0x3efbe72d464b4a0a94730939478c41862083102),(169,p 0x3efb25ad454a4a0890730739458841842082102),(339,p 0x1f6572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step7988 : Forces 16 158 12 [1,3,10,0,0,9,11,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(435,p 0x3efbe7ad464c4a05a4e29262688e41862083102),(87,p 0x3efb662d45ca4a0524e25262268a41842082102),(261,p 0x1f7d9316a2a525025271e58841842082102),(174,p 0xfb6c96b51525281a48841842082102),(347,p 0x3edb25ad45494a06922106),(174,p 0xfb2b96b51325281a2108)] ?_
  decide +kernel

theorem step7989 : Forces 16 158 12 [1,3,10,0,0,9,0,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(488,p 0x3efbe72d4316918b41528e62268c41862083102),(244,p 0x3efb662d42d6916b41524e62268a41852082902),(325,p 0x1f7d92d6a16b49320e61e58841842082102),(325,p 0xfb2b96b5111ce61a2108)] ?_
  decide +kernel

theorem step7990 : Forces 16 158 12 [1,3,10,0,0,9,0,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0x3ef9ec58f628c98941728e62278c41862083102),(217,p 0x3ef9ec58f628c96941728e62278c41862083102),(218,p 0x1f6cc62ca94941120e61a58841842082102),(434,p 0x7cc63099294111ce61a2108)] ?_
  decide +kernel

theorem step7991 : Forces 16 158 12 [1,3,10,0,0,9,0,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3e7b587cf5a8c98941528e62678c41862083102),(555,p 0x3e7b5864c5a8a94941320e61e58841842082102)] ?_
  decide +kernel

theorem step7992 : Forces 16 158 12 [1,3,10,0,0,9,0,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step3616 : Forces 16 158 11 [1,3,10,0,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7986⟩, step7987⟩, True.intro⟩, step7988⟩, True.intro⟩, step7989⟩, True.intro⟩, step7990⟩, step7991⟩, step7992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3617 : Forces 16 158 11 [1,3,0,10,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x7df7cf5a8c96941728e622414834618830c2),(555,p 0x7df64b5a8b94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step3618 : Forces 16 158 11 [1,3,0,0,10,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x7df7cf5a8c98941728e614729134618830c2),(166,p 0x7df7cf5a8c98941528e612729134618830c2),(207,p 0x7df7cf5a8c96941528e612729134618830c2),(166,p 0x7df7cf5a8c96941528e612728f34618830c2),(83,p 0x7df7ce5a8c96941528e612728f34618830c2),(42,p 0x7df64b5a8a94941120e60e728b24318818c2),(249,p 0x3ec96b59525281073891c318818c2),(207,p 0x3ec96b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step3619 : Forces 16 158 11 [1,3,0,0,0,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(328,p 0x7df7cf5a8c98940b49c524c4d134618830c2),(218,p 0x7df7cf5a8c96940b49c524c45134618830c2),(110,p 0x3efb262d45ca4a04a4e3cb24418820c2),(218,p 0x3efb25ad45ca4a04a4e3cb24418820c2),(110,p 0x3efb25ad454a4a04a4e3c924418820c2),(109,p 0x1f64b5ac4a523491c318818c2),(164,p 0x1f64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step3620 : Forces 16 158 11 [1,3,0,0,0,9,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 5001 [(185,p 0x7df7cf5a86ad231682e51cc4d134618830c2),(93,p 0x7df7cd5a862d231682a51cc44d34618830c2),(185,p 0x3efb25ad42d692641cc34d24418820c2),(185,p 0x7d92d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step3621 : Forces 16 158 11 [1,3,0,0,0,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(108,p 0x7df3d8b1ec51931282e51cc4d134618830c2),(216,p 0x7df3d8b1ec51931282e51cc44f34618830c2),(379,p 0x7df3d8b1ec5192d282e51cc44f34618830c2),(54,p 0x3ed98c59729282241cc34b24418820c2),(108,p 0xf98c61525282239cc34924318818c2),(270,p 0xf98c61325282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step3622 : Forces 16 158 11 [1,3,0,0,0,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x7cf6b0f9eb51931282e51cc4cf34618830c2),(186,p 0x7cf6b0f9eb5192d282a51cc4cf34618830c2),(370,p 0x7cf6b0c98b51529282641cc3cb24418820c2),(185,p 0x7cf6b0c96b51529282241cc34b24418820c2)] ?_
  decide +kernel

theorem step7993 : Forces 16 158 12 [1,3,0,0,0,9,0,6,0,8,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step7994 : Forces 16 158 12 [1,3,11,0,0,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7995 : Forces 16 158 12 [1,3,0,11,0,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622414834618830c2),(555,p 0x1f64b5a8b94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step7996 : Forces 16 158 12 [1,3,0,0,11,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 42 [(1,p 0x1f7cf5a8c96941528e612729134618830c2),(2,p 0x1f7cf5a8c96941528e612728f34618830c2),(1,p 0xdae5ad45494a088e73091c318818c2),(1,p 0xc96b59525281073891c318818c2)] ?_
  decide +kernel

theorem step7997 : Forces 16 158 12 [1,3,0,0,0,9,11,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step7998 : Forces 16 158 12 [1,3,0,0,0,9,0,6,11,8,0,0,10,5,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step7999 : Forces 16 158 12 [1,3,0,0,0,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(370,p 0x18c61525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step8000 : Forces 16 158 12 [1,3,0,0,0,9,0,6,0,8,0,11,10,5,2] [] Required := by
  refine priced 10004 [(443,p 0xf9eb51931282a51cc4d134618830c2),(124,p 0xf9ab51729282a49cc44d24418820c2),(83,p 0xd98b51529282241cc3cd24418820c2),(42,p 0xd98b51529282241cc3cb24418820c2),(138,p 0xd98b51529282241cc34b24418820c2),(83,p 0xc96b51529282241cc34b24418820c2),(124,p 0xc96b51529282241cc34b24318818c2),(249,p 0xb96b51529282239cc34b24318818c2),(125,p 0xb96b51525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3623 : Forces 16 158 11 [1,3,0,0,0,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step7993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7994⟩, step7995⟩, step7996⟩, True.intro⟩, step7997⟩, True.intro⟩, step7998⟩, True.intro⟩, step7999⟩, step8000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1463 : Forces 16 158 10 [1,3,0,0,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3616⟩, step3617⟩, step3618⟩, True.intro⟩, step3619⟩, True.intro⟩, step3620⟩, True.intro⟩, step3621⟩, step3622⟩, step3623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3624 : Forces 16 158 11 [1,3,0,0,0,0,9,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d281693954cf34618830c2),(4,p 0xfbef9ab5192d2814939344f34518828c2),(4,p 0xfbec96b51729281293913cb24418820c2),(2,p 0x7d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step3625 : Forces 16 158 11 [1,3,10,0,0,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(48,p 0x7df7cf5a8c98940b49caa688e41862083102),(169,p 0x7df7cf5a8c98940b49caa688c41862083102),(48,p 0x7df7cf5a8c96940b49caa288c41862083102),(24,p 0x7df7cd5a8b96940a49c9a268a41852082902),(362,p 0x7df6cc5a8b96940a49c8a268a41852082902),(506,p 0x7df64c5a8b94940949c89e58841842082102),(241,p 0xfb2b96b5094a47962108),(289,p 0x6d92d6b1a294a)] ?_
  decide +kernel

theorem step3626 : Forces 16 158 11 [1,3,0,10,0,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(186,p 0x7df7cf5a8c96940b49caa241483c618830c2),(24,p 0x7df7cf5a8c96940b49caa2414834518828c2),(489,p 0x7df7cd5a8b96940a49c9a239482c518828c2),(280,p 0x7df64c5a8b94940a49c89e314824418820c2),(70,p 0x7dd64b5a8b94940949c89a294824418820c2),(70,p 0x7db64b5a8b94940949c89a294824418820c2),(70,p 0x7db64b5a8a92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step3627 : Forces 16 158 11 [1,3,0,0,10,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(236,p 0x7df7cf5a8c96940b49ca92629134618830c2),(437,p 0x7df7cd5a8b96940a49c990628d2c518828c2),(202,p 0x7df6cc5a8b96940a49c990628d2c518828c2),(169,p 0x7df64c5a8a94940949c890628b24418820c2),(101,p 0x3ecae5ad45494a078c62891c318818c2),(33,p 0x3ac96b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step3628 : Forces 16 158 11 [1,3,0,0,0,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(328,p 0x7df7cf5a8c98940b49c524c4d134618830c2),(218,p 0x7df7cf5a8c96940b49c524c45134618830c2),(110,p 0x3efb262d45ca4a04a4e3cb24418820c2),(218,p 0x3efb25ad45ca4a04a4e3cb24418820c2),(110,p 0x3efb25ad454a4a04a4e3c924418820c2),(109,p 0x1f64b5ac4a523491c318818c2),(164,p 0x1f64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step3629 : Forces 16 158 11 [1,3,0,0,0,0,9,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d22d6816b3954cf34618830c2),(4,p 0x3efbe6ad4316916b41344f34518828c2),(4,p 0x1f7d92d6a16b4913cb24418820c2),(2,p 0x3ec96b58d2c91c318818c2)] ?_
  decide +kernel

theorem step3630 : Forces 16 158 11 [1,3,0,0,0,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10001 [(107,p 0x7df3d8b1ec51931281893974d13c618830c2),(71,p 0x7df3d8b1ec5192d281693954513c618830c2),(71,p 0x7df3d8b1ec5192d2816939544f2c518828c2),(605,p 0x7df3d8b1ac5172d2816939344f2c518828c2),(36,p 0x1f64c62ca9294112c924418820c2),(427,p 0x1d318c12948f2c91c318818c2)] ?_
  decide +kernel

theorem step3631 : Forces 16 158 11 [1,3,0,0,0,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x7cf6b0f9eb51931281693954d13c618830c2),(1,p 0x7cf6b0f9eb5192d2816939544f2c518828c2),(2,p 0x7cf6b0f9ab517292814939344d2c518828c2),(2,p 0x7cf6b0c98b517292814939144b2c418820c2),(2,p 0x7cf6b0c98b51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step3632 : Forces 16 158 11 [1,3,0,0,0,0,9,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 14 15 ?_
  decide +kernel

theorem step1464 : Forces 16 158 10 [1,3,0,0,0,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3625⟩, step3626⟩, step3627⟩, step3628⟩, True.intro⟩, True.intro⟩, step3629⟩, True.intro⟩, step3630⟩, step3631⟩, step3632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1465 : Forces 16 158 10 [1,3,0,0,0,0,0,6,9,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0xfbef9eb50d5a462d05d555134618830c2),(208,p 0xfbed98b50b5a45ad055344d2c518828c2),(417,p 0x7df64b5a85ad24cf34b24418820c2),(208,p 0xfb25ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step1466 : Forces 16 158 10 [1,3,0,0,0,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10001 [(62,p 0xfbe7b163d8a3262505d54d134618830c2),(82,p 0xfbe7b163d8a3262505d545134618830c2),(206,p 0xfbe7b163d8a325a505d545134618830c2),(62,p 0xfbe7b163d8a325a505d544f34618830c2),(144,p 0xfbe7b163d8a325a505d544d34618830c2),(185,p 0xfbe7b16358a2e5a5055344d2c518828c2),(61,p 0xfbe6b16318a2e5a505513cd2c518828c2),(309,p 0x1f318c2a4a5044f2c91c318818c2),(41,p 0x7cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step1467 : Forces 16 158 10 [1,3,0,0,0,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 9999 [(208,p 0xf9ed61f3d6a3262505554d134618830c2),(38,p 0xf9ed61f3d6a3262505554cf34618830c2),(95,p 0xf9ed61f3d6a3262505554cd34618830c2),(38,p 0xf9ed61f356a3262505554cd34618830c2),(227,p 0xf9ed61f356a325a5055344d2c518828c2),(76,p 0xf9ed61b316a2e525055144d2c518828c2),(454,p 0xf9ed619316a2a52504d13cb24418820c2)] ?_
  decide +kernel

theorem step3633 : Forces 16 158 11 [1,3,0,0,0,0,0,6,0,8,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a325a505d54cf34618830c2),(4,p 0x7df356a325a5055344f34518828c2),(4,p 0x7d92d6a2e52504d13cb24418820c2),(2,p 0x64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step3634 : Forces 16 158 11 [1,3,10,0,0,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step3635 : Forces 16 158 11 [1,3,0,10,0,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(370,p 0x3ef9eb5192d282eaa2414834618830c2),(186,p 0x3ef9ab5172d282a9a231482c518828c2),(185,p 0x3ee98b5172d282a9a231482c518828c2),(370,p 0x3ec96b51729282689a314824418820c2)] ?_
  decide +kernel

theorem step8001 : Forces 16 158 12 [1,3,0,0,10,0,0,6,0,8,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step8002 : Forces 16 158 12 [1,3,11,0,10,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8003 : Forces 16 158 12 [1,3,0,11,10,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(240,p 0x1f7cf5a8c989417549314418834618830c2),(337,p 0x1f7cd5a8c9694154c8314398834518828c2),(240,p 0x1f6cc5a8b9694154c831431882c518828c2),(145,p 0x1f6cc5a8b94941344731431882c518828c2),(48,p 0x1f64b5a8a949413446314318824418820c2)] ?_
  decide +kernel

theorem step13605 : Forces 16 158 13 [1,3,0,0,10,11,0,6,0,8,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96941728e612728f34618830c2),(4,p 0x1f7cd5a8c96941524e610728f34518828c2),(4,p 0x1f64b5a8b94941320e60e728b24418820c2),(2,p 0x325ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step13606 : Forces 16 158 13 [1,3,12,0,10,11,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13607 : Forces 16 158 13 [1,3,0,12,10,11,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(167,p 0xfbe7ad464c4a0b94730939441c834618830c2),(166,p 0xfbe7ad464b4a0b94730939439c834618830c2),(167,p 0xfbe7ad464b4a0a94730939439c834618830c2),(167,p 0x7df356a2e5a5054939841ca34618830c2),(333,p 0x7d92d6a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step13608 : Forces 16 158 13 [1,3,0,0,10,11,12,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 9999 [(645,p 0xfbe7ad464b4a0524e292612929134618830c2),(215,p 0x1f64b5a8a94940b1c318818c2),(430,p 0x195cb5a8a9294091c318818c2),(108,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step13609 : Forces 16 158 13 [1,3,0,0,10,11,0,6,12,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(299,p 0xfbe7ad4356918b41728e614729134618830c2),(298,p 0xfbe7ad4316916b41528e612729134618830c2),(75,p 0xfb662d42d6916b41524e610728d2c518828c2),(149,p 0x1f5cb5a888e730b24318818c2),(522,p 0x192d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step13610 : Forces 16 158 13 [1,3,0,0,10,11,0,6,0,8,12,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f628c96941728e612728f34618830c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step13611 : Forces 16 158 13 [1,3,0,0,10,11,0,6,0,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step8004 : Forces 16 158 12 [1,3,0,0,10,11,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13606⟩, step13607⟩, True.intro⟩, True.intro⟩, step13608⟩, True.intro⟩, step13609⟩, True.intro⟩, step13610⟩, step13611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8005 : Forces 16 158 12 [1,3,0,0,10,0,11,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(268,p 0x1f7cf5a8c96940b49ca92629134618830c2),(460,p 0x1f7cd5a8b96940a49c990628d2c518828c2),(115,p 0x1f74c5a8b94940a49c990628d2c518828c2),(77,p 0x1f64b5a8a94940949c890628d24418820c2),(229,p 0xdae5ad454a4a078c628b1c318818c2),(154,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step8006 : Forces 16 158 12 [1,3,0,0,10,0,0,6,11,8,0,0,9,5,2] [] Required := by
  refine priced 9999 [(370,p 0x1f7cf5a862d231682ea92629134618830c2),(371,p 0x1f74c5a85ad22d682a990628d2c518828c2),(555,p 0x7572d6a2268c628b1c318818c2),(185,p 0x195cb5a888c630b1c318818c2)] ?_
  decide +kernel

theorem step8007 : Forces 16 158 12 [1,3,0,0,10,0,0,6,0,8,11,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x1f3d8b1ec5192d282ea92629134618830c2),(3,p 0x1f3d8b1ec5192d282ea92628f34618830c2),(3,p 0x1f3d8b1ac5172d282a890628d2c518828c2),(1,p 0x18c61525282268c628b1c318818c2),(1,p 0x18c61525282268c62891c318818c2),(2,p 0x63184c94a088c63091c318818c2)] ?_
  decide +kernel

theorem step8008 : Forces 16 158 12 [1,3,0,0,10,0,0,6,0,8,0,11,9,5,2] [] Required := by
  refine priced 13 [(1,p 0xf9ab5192d282a990628f34518828c2),(1,p 0xb96b51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step3636 : Forces 16 158 11 [1,3,0,0,10,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step8001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8002⟩, step8003⟩, True.intro⟩, step8004⟩, step8005⟩, True.intro⟩, step8006⟩, True.intro⟩, step8007⟩, step8008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8009 : Forces 16 158 12 [1,3,0,0,0,10,0,6,0,8,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step8010 : Forces 16 158 12 [1,3,11,0,0,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8011 : Forces 16 158 12 [1,3,0,11,0,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622414834618830c2),(555,p 0x1f64b5a8b94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step13612 : Forces 16 158 13 [1,3,0,0,11,10,0,6,0,8,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96941728e612728f34618830c2),(4,p 0x1f7cd5a8c96941524e610728f34518828c2),(4,p 0x1f64b5a8b94941320e60e728b24418820c2),(2,p 0x325ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step13613 : Forces 16 158 13 [1,3,12,0,11,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13614 : Forces 16 158 13 [1,3,0,12,11,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(167,p 0xfbe7ad464c4a0b94730939441c834618830c2),(166,p 0xfbe7ad464b4a0b94730939439c834618830c2),(167,p 0xfbe7ad464b4a0a94730939439c834618830c2),(167,p 0x7df356a2e5a5054939841ca34618830c2),(333,p 0x7d92d6a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step13615 : Forces 16 158 13 [1,3,0,0,11,10,12,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 9999 [(645,p 0xfbe7ad464b4a0524e292612929134618830c2),(215,p 0x1f64b5a8a94940b1c318818c2),(430,p 0x195cb5a8a9294091c318818c2),(108,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step13616 : Forces 16 158 13 [1,3,0,0,11,10,0,6,12,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(299,p 0xfbe7ad4356918b41728e614729134618830c2),(298,p 0xfbe7ad4316916b41528e612729134618830c2),(75,p 0xfb662d42d6916b41524e610728d2c518828c2),(149,p 0x1f5cb5a888e730b24318818c2),(522,p 0x192d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step13617 : Forces 16 158 13 [1,3,0,0,11,10,0,6,0,8,12,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f628c96941728e612728f34618830c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step13618 : Forces 16 158 13 [1,3,0,0,11,10,0,6,0,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step8012 : Forces 16 158 12 [1,3,0,0,11,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13613⟩, step13614⟩, True.intro⟩, True.intro⟩, step13615⟩, True.intro⟩, step13616⟩, True.intro⟩, step13617⟩, step13618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8013 : Forces 16 158 12 [1,3,0,0,0,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(325,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(259,p 0x1f7cf5a8c96940b49c524c45134518828c2),(195,p 0xfb25ad45ca4a04a4e3cb24418820c2),(195,p 0xfb25ad454a4a04a4e3cb24418820c2),(65,p 0x6d72d6a2a4a503491c318818c2),(325,p 0x64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step8014 : Forces 16 158 12 [1,3,0,0,0,10,0,6,11,8,0,0,9,5,2] [] Required := by
  refine priced 9999 [(424,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(364,p 0xfb25ad42d692641cc3cd24418820c2),(242,p 0xfb25ad42d692641cc34d24418820c2),(122,p 0x6d72d6a2239cc3491c318818c2),(60,p 0x1b5cb5a839ce3491c318818c2),(182,p 0x195cb5a839ce3491c318818c2),(61,p 0x64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step8015 : Forces 16 158 12 [1,3,0,0,0,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(370,p 0x18c61525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step8016 : Forces 16 158 12 [1,3,0,0,0,10,0,6,0,8,0,11,9,5,2] [] Required := by
  refine priced 10004 [(443,p 0xf9eb51931282a51cc4d134618830c2),(124,p 0xf9ab51729282a49cc44d24418820c2),(83,p 0xd98b51529282241cc3cd24418820c2),(42,p 0xd98b51529282241cc3cb24418820c2),(138,p 0xd98b51529282241cc34b24418820c2),(83,p 0xc96b51529282241cc34b24418820c2),(124,p 0xc96b51529282241cc34b24318818c2),(249,p 0xb96b51529282239cc34b24318818c2),(125,p 0xb96b51525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3637 : Forces 16 158 11 [1,3,0,0,0,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step8009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8010⟩, step8011⟩, step8012⟩, True.intro⟩, step8013⟩, True.intro⟩, step8014⟩, True.intro⟩, step8015⟩, step8016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3638 : Forces 16 158 11 [1,3,0,0,0,0,10,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step3639 : Forces 16 158 11 [1,3,0,0,0,0,0,6,10,8,0,0,9,5,2] [] Required := by
  refine collision 7 9 12 15 16 ?_
  decide +kernel

theorem step3640 : Forces 16 158 11 [1,3,0,0,0,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine priced 10004 [(309,p 0x3e7b163d8a3262505d545134618830c2),(103,p 0x3e7b163d8a3262505d544f34618830c2),(207,p 0x3e7b163d8a325a505d544f34618830c2),(103,p 0x3e7b163d8a325a505d544f34518828c2),(206,p 0x318c2a4a5044d2c91c318818c2),(309,p 0x4a5244d2c91c318818c2)] ?_
  decide +kernel

theorem step3641 : Forces 16 158 11 [1,3,0,0,0,0,0,6,0,8,0,10,9,5,2] [] Required := by
  refine priced 9997 [(313,p 0x1f3d6a3262505d54d134618830c2),(220,p 0x1f356a2e5a5055344d34518828c2),(219,p 0x1f316a2e5a5055344d2c518828c2),(94,p 0x192d6a2a52504d134b24418820c2),(157,p 0x192d6a2a525045134b24418820c2),(188,p 0x172d6a2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1468 : Forces 16 158 10 [1,3,0,0,0,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step3633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3634⟩, step3635⟩, step3636⟩, step3637⟩, step3638⟩, True.intro⟩, step3639⟩, True.intro⟩, step3640⟩, step3641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
