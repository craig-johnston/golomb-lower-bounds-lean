import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4092 : Forces 16 158 11 [1,3,0,0,8,0,0,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282ea92628f34618830c2),(4,p 0xfbef9ab5192d282a990628f34518828c2),(4,p 0xfbec96b51729282688e628b24418820c2),(2,p 0x3ec96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step8895 : Forces 16 158 12 [1,3,10,0,8,0,0,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step8896 : Forces 16 158 12 [1,3,10,11,8,0,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step8897 : Forces 16 158 12 [1,3,10,0,8,11,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(93,p 0x3efbe7ad464b4a0b94730939478c41862083102),(185,p 0x3efbe7ad464b4a0a94730939478c41862083102),(278,p 0x3efbe72d464b4a0a94730939478c41862083102),(185,p 0x3efbe72d464b4a0a94730839478c41862083102),(370,p 0x1f6d72d6a2a4a504473982108),(93,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step14791 : Forces 16 158 13 [1,3,10,0,8,0,11,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14792 : Forces 16 158 13 [1,3,10,12,8,0,11,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step14793 : Forces 16 158 13 [1,3,10,0,8,12,11,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step14794 : Forces 16 158 13 [1,3,10,0,8,0,11,9,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14795 : Forces 16 158 13 [1,3,10,0,8,0,11,9,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step14796 : Forces 16 158 13 [1,3,10,0,8,0,11,9,0,6,0,12,0,5,2] [] Required := by
  refine priced 10004 [(390,p 0x1f3dac3e7ad464c4a05a4e54931478c41862083102),(86,p 0x1f3dac3e72d464b4a0524e4c831468a41852082902),(520,p 0x1f3dac3662d45ca4a0524e44831458a41852082902),(43,p 0x1ad6894a4318c),(693,p 0xd6b4318c)] ?_
  decide +kernel

theorem step14797 : Forces 16 158 13 [1,3,10,0,8,0,11,9,0,6,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1294863182108)] ?_
  decide +kernel

theorem step8898 : Forces 16 158 12 [1,3,10,0,8,0,11,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14792⟩, True.intro⟩, step14793⟩, True.intro⟩, True.intro⟩, step14794⟩, True.intro⟩, step14795⟩, step14796⟩, step14797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8899 : Forces 16 158 12 [1,3,10,0,8,0,0,9,11,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(149,p 0x3efbe7ad4316918b41754a31478c41862083102),(896,p 0x3efb662d4316916b41544831468a41852082902),(597,p 0x1f64b5ac79a318a),(149,p 0x1b318c1e318c)] ?_
  decide +kernel

theorem step8900 : Forces 16 158 12 [1,3,10,0,8,0,0,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x3ef9ec58f628c96941754931478c41862083102),(63,p 0x3ef9ec58d628c9694174c831478c41852082902),(63,p 0x3ef9ec58d628c96941544831468a41852082902),(126,p 0x3ef9ac58c628b96941544731458a41852082902),(347,p 0x7cc6304a523c63182108)] ?_
  decide +kernel

theorem step8901 : Forces 16 158 12 [1,3,10,0,8,0,0,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x3e7b587cf5a8c98941554931478c41862083102),(322,p 0x3e7b587cd5a8c9694154c831468a41852082902),(323,p 0x3e7b586cc5a8b94941544831468a41852082902),(322,p 0x6b5a25291e318c),(323,p 0x35ad1e318c)] ?_
  decide +kernel

theorem step8902 : Forces 16 158 12 [1,3,10,0,8,0,0,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step4093 : Forces 16 158 11 [1,3,10,0,8,0,0,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8896⟩, True.intro⟩, step8897⟩, step8898⟩, True.intro⟩, step8899⟩, True.intro⟩, step8900⟩, step8901⟩, step8902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4094 : Forces 16 158 11 [1,3,0,10,8,0,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(40,p 0x7df7cd5a8c969417549314418834618830c2),(773,p 0x7df7cd5a8c9694154c8314398834518828c2),(80,p 0x7df64c5a8b9694154c831439882c518828c2),(99,p 0x7df64b5a8b96941544831431882c518828c2),(20,p 0x7df5cb5a8a94941344731431882c518828c2),(139,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step4095 : Forces 16 158 11 [1,3,0,0,8,10,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x7df7cf5a8c98941728e614729134618830c2),(166,p 0x7df7cf5a8c98941528e612729134618830c2),(207,p 0x7df7cf5a8c96941528e612729134618830c2),(166,p 0x7df7cf5a8c96941528e612728f34618830c2),(83,p 0x7df7ce5a8c96941528e612728f34618830c2),(42,p 0x7df64b5a8a94941120e60e728b24318818c2),(249,p 0x3ec96b59525281073891c318818c2),(207,p 0x3ec96b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step8903 : Forces 16 158 12 [1,3,0,0,8,0,10,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14798 : Forces 16 158 13 [1,3,11,0,8,0,10,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14799 : Forces 16 158 13 [1,3,11,12,8,0,10,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step14800 : Forces 16 158 13 [1,3,11,0,8,12,10,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(169,p 0x1f7df3d6a325a502d2714930a49488e41872083902),(509,p 0x1f7df3d6a325a502d2714930949478c41862083102),(508,p 0x3ec96b58a4a42108),(339,p 0x366318)] ?_
  decide +kernel

theorem step14801 : Forces 16 158 13 [1,3,11,0,8,0,10,9,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14802 : Forces 16 158 13 [1,3,11,0,8,0,10,9,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step18873 : Forces 16 158 14 [1,3,11,0,8,0,10,9,0,6,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step18874 : Forces 16 158 14 [1,3,11,13,8,0,10,9,0,6,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step18875 : Forces 16 158 14 [1,3,11,0,8,13,10,9,0,6,0,12,0,5,2] [] Required := by
  refine priced 10004 [(278,p 0xf9ed61f3d6a3262502d2714930a49488e41862083102),(278,p 0xf9ed61f3d6a325a50292714930949478c41862083102),(277,p 0x3e7b5864c5a8a94940949c58841842082102),(278,p 0x7cf6b0c98b5152928162106)] ?_
  decide +kernel

theorem step18876 : Forces 16 158 14 [1,3,11,0,8,0,10,9,13,6,0,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step18877 : Forces 16 158 14 [1,3,11,0,8,0,10,9,0,6,13,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step18878 : Forces 16 158 14 [1,3,11,0,8,0,10,9,0,6,0,12,13,5,2] [] Required := by
  refine priced 10001 [(476,p 0x3e7ad464b4a0524e54831478c41852082902),(953,p 0x3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step14803 : Forces 16 158 13 [1,3,11,0,8,0,10,9,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step18873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18874⟩, True.intro⟩, step18875⟩, True.intro⟩, True.intro⟩, step18876⟩, True.intro⟩, step18877⟩, True.intro⟩, step18878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14804 : Forces 16 158 13 [1,3,11,0,8,0,10,9,0,6,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step8904 : Forces 16 158 12 [1,3,11,0,8,0,10,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14799⟩, True.intro⟩, step14800⟩, True.intro⟩, True.intro⟩, step14801⟩, True.intro⟩, step14802⟩, step14803⟩, step14804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8905 : Forces 16 158 12 [1,3,0,11,8,0,10,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step8906 : Forces 16 158 12 [1,3,0,0,8,11,10,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step8907 : Forces 16 158 12 [1,3,0,0,8,0,10,9,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(339,p 0x3efbe7ad4356918b40b59ca94629134618830c2),(85,p 0x3efbe72d4316918b40b59ca92628f34518828c2),(254,p 0x1f7d9316a16b48b5a088e628b2c518828c2),(452,p 0xfbec96b50b5a488e628b24418820c2),(28,p 0x1f6572d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step8908 : Forces 16 158 12 [1,3,0,0,8,0,10,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 10001 [(534,p 0x3ef9ec58f628c96940b49ca92628f34618830c2),(59,p 0x3ef9ec58d628c96940b49c990628f34518828c2),(60,p 0x3ef9ec58d628c96940a49c990628f34518828c2),(59,p 0x3ef9ec58d628c96940a49c990628d2c518828c2),(119,p 0x3ef9ac58c628b96940a49c88e628b2c518828c2),(267,p 0x3e631825290c63091c318818c2)] ?_
  decide +kernel

theorem step14805 : Forces 16 158 13 [1,3,0,0,8,0,10,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8c96940b49ca92628f34618830c2),(4,p 0x3e7b587cd5a8c96940a49c990628f34518828c2),(4,p 0x3e7b5864b5a8b94940949c88e628b24418820c2),(2,p 0xf6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step18879 : Forces 16 158 14 [1,3,12,0,8,0,10,9,0,6,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step18880 : Forces 16 158 14 [1,3,12,13,8,0,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step18881 : Forces 16 158 14 [1,3,12,0,8,13,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(278,p 0xf9ed61f3d6a3262502d2714930a49488e41862083102),(278,p 0xf9ed61f3d6a325a50292714930949478c41862083102),(277,p 0x3e7b5864c5a8a94940949c58841842082102),(278,p 0x7cf6b0c98b5152928162106)] ?_
  decide +kernel

theorem step18882 : Forces 16 158 14 [1,3,12,0,8,0,10,9,13,6,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step18883 : Forces 16 158 14 [1,3,12,0,8,0,10,9,0,6,13,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step18884 : Forces 16 158 14 [1,3,12,0,8,0,10,9,0,6,0,11,13,5,2] [] Required := by
  refine priced 10001 [(476,p 0x3e7ad464b4a0524e54831478c41852082902),(953,p 0x3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step14806 : Forces 16 158 13 [1,3,12,0,8,0,10,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step18879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18880⟩, True.intro⟩, step18881⟩, True.intro⟩, True.intro⟩, step18882⟩, True.intro⟩, step18883⟩, True.intro⟩, step18884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14807 : Forces 16 158 13 [1,3,0,12,8,0,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(76,p 0x1f3dac3e7ad464b4a05a4e549314398834618830c2),(757,p 0x1f3dac3e6ad464b4a0524e4c8314398834518828c2),(152,p 0x1f3dac3262d454a4a0524e448314398834518828c2)] ?_
  decide +kernel

theorem step14808 : Forces 16 158 13 [1,3,0,0,8,12,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(444,p 0x1f3dac3e7ad464b4a05a4e29261492913c618830c2),(223,p 0x1f3dac3e7ad464b4a05a4e292612928f34618830c2),(222,p 0x3e7b5864b5a8a94940b1c318818c2),(667,p 0xd6b418c6)] ?_
  decide +kernel

theorem step14809 : Forces 16 158 13 [1,3,0,0,8,0,10,9,12,6,0,11,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1f3dac3e7ad4356918b40b59ca94629134618830c2),(769,p 0x7cf6b0c98b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step14810 : Forces 16 158 13 [1,3,0,0,8,0,10,9,0,6,12,11,0,5,2] [] Required := by
  refine priced 10002 [(106,p 0x1f3dac1ed58f6a8c98940b49ca92628f34618830c2),(320,p 0x1f3dac1ed58f6a8c96940b49ca92628f34618830c2),(106,p 0x1f3dac1ed58f6a8c96940b49c990628f34518828c2),(213,p 0x1f3dac1ed58d6a8c96940a49c990628f34518828c2),(106,p 0x1f3dac1ed58d6a8c96940a49c990628d2c518828c2),(426,p 0xd6b418c6)] ?_
  decide +kernel

theorem step14811 : Forces 16 158 13 [1,3,0,0,8,0,10,9,0,6,0,11,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step8909 : Forces 16 158 12 [1,3,0,0,8,0,10,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step14805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14806⟩, step14807⟩, True.intro⟩, step14808⟩, True.intro⟩, True.intro⟩, step14809⟩, True.intro⟩, step14810⟩, True.intro⟩, step14811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14812 : Forces 16 158 13 [1,3,0,0,8,0,10,9,0,6,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14813 : Forces 16 158 13 [1,3,12,0,8,0,10,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14814 : Forces 16 158 13 [1,3,0,12,8,0,10,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(142,p 0xfbe6ad464b4a05a4e549314418834618830c2),(638,p 0xfbe6ad464b4a0524e4c8314398834518828c2),(213,p 0xfb262d45cb4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step14815 : Forces 16 158 13 [1,3,0,0,8,12,10,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 10003 [(342,p 0xfbe7ad464b4a05a4e292614929134618830c2),(342,p 0xfbe7ad464b4a0524e292612928f34618830c2),(171,p 0x1f5cb5a8a94940b1c318818c2),(427,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step14816 : Forces 16 158 13 [1,3,0,0,8,0,10,9,12,6,0,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14817 : Forces 16 158 13 [1,3,0,0,8,0,10,9,0,6,12,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step14818 : Forces 16 158 13 [1,3,0,0,8,0,10,9,0,6,0,12,11,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step8910 : Forces 16 158 12 [1,3,0,0,8,0,10,9,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step14812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14813⟩, step14814⟩, True.intro⟩, step14815⟩, True.intro⟩, True.intro⟩, step14816⟩, True.intro⟩, step14817⟩, step14818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4096 : Forces 16 158 11 [1,3,0,0,8,0,10,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8904⟩, step8905⟩, True.intro⟩, step8906⟩, True.intro⟩, True.intro⟩, step8907⟩, True.intro⟩, step8908⟩, step8909⟩, step8910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4097 : Forces 16 158 11 [1,3,0,0,8,0,0,9,10,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x7df7cf5a86ad231682ea94629134618830c2),(196,p 0x7df7cf5a862d231682ea92628f34618830c2),(392,p 0x7df6cc5a85ad22d682a88e628d2c518828c2),(589,p 0x1f6d72d6a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step4098 : Forces 16 158 11 [1,3,0,0,8,0,0,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(551,p 0x7df3d8b1ec5192d282ea92628f34618830c2),(43,p 0x7df3d8b1ac5172d282e990628d2c518828c2),(192,p 0x7df3d8b1ac5172d282a890628d2c518828c2),(43,p 0x7df398b18c5172d282a890628d2c518828c2),(13,p 0x3ec98c5972d282a88e628d2c518828c2),(102,p 0x3e63185494a088c63091c318818c2),(13,p 0xf98c6094a488c63091c318818c2),(103,p 0x1ed6894a488c63091c318818c2)] ?_
  decide +kernel

theorem step4099 : Forces 16 158 11 [1,3,0,0,8,0,0,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 10004 [(35,p 0x7cf6b0f9eb51b31282ea94629134618830c2),(346,p 0x7cf6b0f9eb51931282aa92628f34618830c2),(18,p 0x7cf6b0f9eb5192d282aa90628f34518828c2),(173,p 0x7cf6b0f9ab5192d282a990628d2c518828c2),(121,p 0x7cf6b0d98b51729282a890628d2c518828c2),(434,p 0x7cf6b0c98b51529282688e628b24418820c2)] ?_
  decide +kernel

theorem step8911 : Forces 16 158 12 [1,3,0,0,8,0,0,9,0,6,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step8912 : Forces 16 158 12 [1,3,11,0,8,0,0,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step8913 : Forces 16 158 12 [1,3,0,11,8,0,0,9,0,6,0,0,10,5,2] [] Required := by
  refine priced 9996 [(52,p 0x1f7cf5a8c969417549314418834618830c2),(103,p 0x1f7cf5a8c969417549314398834618830c2),(52,p 0x1f7cf5a8c969415549314398834618830c2),(518,p 0x1f7cd5a8c9694154c8314398834518828c2),(104,p 0x1f6cc5a8b96941544831439882c518828c2),(52,p 0x1f6cc5a8b94941544831439882c518828c2),(103,p 0x1f64b5a8b94941544731431882c518828c2)] ?_
  decide +kernel

theorem step8914 : Forces 16 158 12 [1,3,0,0,8,11,0,9,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(66,p 0x1f7cf5a8c96941728e614729134618830c2),(618,p 0x1f7cf5a8c96941528e612728f34618830c2),(37,p 0x1f6cc5a8b96941524e610728f34618830c2),(9,p 0x1f6cc5a8b94941520e610728d2c518828c2),(57,p 0xdae5ad45494a088e730b1c318818c2),(309,p 0xdae5ad45494a088e73091c318818c2),(56,p 0x18c61525280e73891c318818c2)] ?_
  decide +kernel

theorem step14819 : Forces 16 158 13 [1,3,0,0,8,0,11,9,0,6,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14820 : Forces 16 158 13 [1,3,12,0,8,0,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14821 : Forces 16 158 13 [1,3,0,12,8,0,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step14822 : Forces 16 158 13 [1,3,0,0,8,12,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step14823 : Forces 16 158 13 [1,3,0,0,8,0,11,9,12,6,0,0,10,5,2] [] Required := by
  refine priced 9999 [(185,p 0xfbe7ad4356918b40b59ca94629134618830c2),(185,p 0xfbe7ad4316916b40b59ca92628f2c518828c2),(371,p 0x7db316a16b48b5a0890628d2c518828c2),(370,p 0x3ec96b50b5a488e628b24418820c2),(185,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14824 : Forces 16 158 13 [1,3,0,0,8,0,11,9,0,6,12,0,10,5,2] [] Required := by
  refine priced 10003 [(489,p 0xf9ec58f628c96940b49ca92629134618830c2),(111,p 0xf9ec58f628c96940b49c990628f2c518828c2),(122,p 0xf9ec58e628b96940a49c890628d2c518828c2),(45,p 0xf9ac58c628b96940a49c88e628d2c518828c2),(544,p 0x631829290c63091c318818c2)] ?_
  decide +kernel

theorem step14825 : Forces 16 158 13 [1,3,0,0,8,0,11,9,0,6,0,12,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step8915 : Forces 16 158 12 [1,3,0,0,8,0,11,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step14819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14820⟩, step14821⟩, True.intro⟩, step14822⟩, True.intro⟩, True.intro⟩, step14823⟩, True.intro⟩, step14824⟩, step14825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8916 : Forces 16 158 12 [1,3,0,0,8,0,0,9,11,6,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step8917 : Forces 16 158 12 [1,3,0,0,8,0,0,9,0,6,11,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step8918 : Forces 16 158 12 [1,3,0,0,8,0,0,9,0,6,0,11,10,5,2] [] Required := by
  refine priced 10000 [(243,p 0xf9eb5192d282aa90629134618830c2),(278,p 0xf9cb51729282a890628f2c518828c2),(104,p 0xc98b515292826890628d2c518828c2),(1215,p 0xc96b51529282278c628b1c318818c2)] ?_
  decide +kernel

theorem step4100 : Forces 16 158 11 [1,3,0,0,8,0,0,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step8911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8912⟩, step8913⟩, True.intro⟩, step8914⟩, step8915⟩, True.intro⟩, step8916⟩, True.intro⟩, step8917⟩, step8918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1604 : Forces 16 158 10 [1,3,0,0,8,0,0,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4093⟩, step4094⟩, True.intro⟩, step4095⟩, step4096⟩, True.intro⟩, step4097⟩, True.intro⟩, step4098⟩, step4099⟩, step4100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4101 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4baea92628f34618830c2),(4,p 0xfbef9ab50c5a4baa990628f34518828c2),(4,p 0xfbec96b50b5a4aa688e628b24418820c2),(2,p 0x7d92d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step4102 : Forces 16 158 11 [1,3,10,0,8,0,0,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(196,p 0x7df7cf5a87ad265754a31488e41872083902),(294,p 0x7df6cc5a862d25d544731468a41852082902),(392,p 0x7df64c5a85ad255344731468a41852082902),(196,p 0x3ecae5ad44cf3463142108),(295,p 0x3ac96b5913c63182108),(1470,p 0x1b64b5ac89e318c)] ?_
  decide +kernel

theorem step4103 : Forces 16 158 11 [1,3,0,10,8,0,0,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(69,p 0x7df7cf5a86ad265754a31449883c618830c2),(139,p 0x7df7cf5a862d25d7549314398834618830c2),(556,p 0x7df7cd5a862d25d54c8314398834518828c2),(208,p 0x7df64b5a85ad255544731431882c518828c2)] ?_
  decide +kernel

theorem step4104 : Forces 16 158 11 [1,3,0,0,8,10,0,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(171,p 0x7df7cf5a86ad25d728e614728f34618830c2),(171,p 0x7df7cf5a86ad25d528e614728f34618830c2),(171,p 0x7df7cf5a862d25d528e612728f34618830c2),(171,p 0x7df7cd5a862d25d528e612728f34618830c2),(171,p 0x7df64b5a85ad255320e60e728b24418820c2),(256,p 0x1f64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step8919 : Forces 16 158 12 [1,3,0,0,8,0,10,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step8920 : Forces 16 158 12 [1,3,11,0,8,0,10,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step8921 : Forces 16 158 12 [1,3,0,11,8,0,10,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(51,p 0x3efbe7ad43d6936620e5ca31449883c718838c2),(25,p 0x3efbe7ad435692e5a0e54a31441883c718838c2),(76,p 0x3efbe6ad431692e5a0e4c8314398834518828c2),(559,p 0x3efbe6ad431692e520e4c8314398834518828c2),(76,p 0x3efba62d431692e520e4c831439882c518828c2),(203,p 0x3efb25ad42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step8922 : Forces 16 158 12 [1,3,0,0,8,11,10,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(267,p 0x3efbe7ad43d69325a0e29061482933c718838c2),(266,p 0x3efbe7ad431692e5a0e290612828f34618830c2),(267,p 0x1f7d92d6a16b495250710830b24418820c2),(400,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step8923 : Forces 16 158 12 [1,3,0,0,8,0,10,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(339,p 0x3efbe7ad4356918b40b59ca94629134618830c2),(85,p 0x3efbe72d4316918b40b59ca92628f34518828c2),(254,p 0x1f7d9316a16b48b5a088e628b2c518828c2),(452,p 0xfbec96b50b5a488e628b24418820c2),(28,p 0x1f6572d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step8924 : Forces 16 158 12 [1,3,0,0,8,0,10,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(1,p 0x3ef9cc58d62863125cb41c88e628d2c518828c2),(1,p 0x3ef9ac58c62863125cb41c88e628d2c518828c2),(3,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step8925 : Forces 16 158 12 [1,3,0,0,8,0,10,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 999999 [(27778,p 0x3e7b587cf5a87ad264b41ca9462913c718838c2),(5555,p 0x3e7b587cf5a87ad264b41ca94628f3c618830c2),(22223,p 0x3e7b5864c5a85ad254a41c88e628d2c418820c2),(5555,p 0x3e7b5864c5a85ad254a41c88e628b2c418820c2),(47222,p 0x3e7b5864c5a85ad254941c78e628b24418820c2),(8334,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step14826 : Forces 16 158 13 [1,3,0,0,8,0,10,0,9,6,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14827 : Forces 16 158 13 [1,3,12,0,8,0,10,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14828 : Forces 16 158 13 [1,3,0,12,8,0,10,0,9,6,0,0,11,5,2] [] Required := by
  refine priced 101 [(2,p 0xfbe7ad431692e5a0e549314418834618830c2),(5,p 0xfbe6ad431692e520e4c8314398834518828c2),(1,p 0xfb662d42d692e520e44731439882c518828c2),(1,p 0xfb662d42d692a520e44731439882c518828c2),(1,p 0xfb262d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step14829 : Forces 16 158 13 [1,3,0,0,8,12,10,0,9,6,0,0,11,5,2] [] Required := by
  refine priced 10006 [(455,p 0xfbe7ad43d692e5a0e29061482913c618830c2),(454,p 0x7d92d6a16b495250710830d24418820c2),(455,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step14830 : Forces 16 158 13 [1,3,0,0,8,0,10,12,9,6,0,0,11,5,2] [] Required := by
  refine priced 9999 [(185,p 0xfbe7ad4356918b40b59ca94629134618830c2),(185,p 0xfbe7ad4316916b40b59ca92628f2c518828c2),(371,p 0x7db316a16b48b5a0890628d2c518828c2),(370,p 0x3ec96b50b5a488e628b24418820c2),(185,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14831 : Forces 16 158 13 [1,3,0,0,8,0,10,0,9,6,12,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step14832 : Forces 16 158 13 [1,3,0,0,8,0,10,0,9,6,0,12,11,5,2] [] Required := by
  refine priced 10003 [(26,p 0x7cf5a87ad264b41ca9462913c718838c2),(129,p 0x7cf5a87ad264b41ca9462913c618830c2),(206,p 0x7cf5a87ad264b41ca94628f3c618830c2),(412,p 0x6cc5a85ad254a41c88e628d2c518828c2),(516,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step8926 : Forces 16 158 12 [1,3,0,0,8,0,10,0,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step14826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14827⟩, step14828⟩, True.intro⟩, step14829⟩, True.intro⟩, step14830⟩, True.intro⟩, True.intro⟩, step14831⟩, step14832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4105 : Forces 16 158 11 [1,3,0,0,8,0,10,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8920⟩, step8921⟩, True.intro⟩, step8922⟩, True.intro⟩, step8923⟩, True.intro⟩, True.intro⟩, step8924⟩, step8925⟩, step8926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4106 : Forces 16 158 11 [1,3,0,0,8,0,0,10,9,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x7df7cf5a86ad231682ea94629134618830c2),(196,p 0x7df7cf5a862d231682ea92628f34618830c2),(392,p 0x7df6cc5a85ad22d682a88e628d2c518828c2),(589,p 0x1f6d72d6a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step4107 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(463,p 0x7df3d8b1ec50c624baea92628f34618830c2),(154,p 0x7df3d8b1ac50c624bae990628f34518828c2),(51,p 0x7df3d8b1ac50c624baa990628f34518828c2),(103,p 0x7df3d8b18c50c624baa990628d2c518828c2),(52,p 0x3ef9ac58c628baa88e628d2c518828c2),(334,p 0x1f318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step8927 : Forces 16 158 12 [1,3,0,0,8,0,0,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb50c5a4baea92628f34618830c2),(4,p 0x7cf6b0f9ab50c5a4baa990628f34518828c2),(4,p 0x7cf6b0c96b50b5a4aa688e628b24418820c2),(2,p 0x7b5a2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step8928 : Forces 16 158 12 [1,3,11,0,8,0,0,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step8929 : Forces 16 158 12 [1,3,0,11,8,0,0,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(12,p 0x3e7b587cf5a86ad265554a31449883c618830c2),(847,p 0x3e7b587cd5a862d25d54c8314398834518828c2),(23,p 0x3e7b5864c5a85ad25554c831439882c518828c2),(130,p 0x1f3dac325ad45533c731431882c518828c2),(459,p 0xd6b489e318c)] ?_
  decide +kernel

theorem step8930 : Forces 16 158 12 [1,3,0,0,8,11,0,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(32,p 0x3e7b587cf5a87ad265728e61472913c718838c2),(127,p 0x3e7b587cf5a86ad265728e614728f34618830c2),(244,p 0x3e7b587cf5a86ad25d528e612728f34618830c2),(329,p 0x3e7b587cd5a862d25d528e612728f34618830c2),(351,p 0x3e6b582d6b2678e73091c318818c2),(63,p 0x739c18c6)] ?_
  decide +kernel

theorem step8931 : Forces 16 158 12 [1,3,0,0,8,0,11,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 999999 [(27778,p 0x3e7b587cf5a87ad264b41ca9462913c718838c2),(5555,p 0x3e7b587cf5a87ad264b41ca94628f3c618830c2),(22223,p 0x3e7b5864c5a85ad254a41c88e628d2c418820c2),(5555,p 0x3e7b5864c5a85ad254a41c88e628b2c418820c2),(47222,p 0x3e7b5864c5a85ad254941c78e628b24418820c2),(8334,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step8932 : Forces 16 158 12 [1,3,0,0,8,0,0,11,9,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x3e7b587cf5a872d231682ea94629134618830c2),(416,p 0x1f3dac3262d42d692a88e628d2c518828c2),(417,p 0xf9ad6172d6a2268c62891c318818c2)] ?_
  decide +kernel

theorem step8933 : Forces 16 158 12 [1,3,0,0,8,0,0,0,9,6,11,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed58f6a8baea92628f34618830c2),(4,p 0x1f3dac1ed58d6a8baa990628f34518828c2),(4,p 0x7cf6b0aa688e628b24418820c2),(2,p 0x3dad2278c63091c318818c2)] ?_
  decide +kernel

theorem step8934 : Forces 16 158 12 [1,3,0,0,8,0,0,0,9,6,0,10,11,5,2] [] Required := by
  refine priced 10003 [(265,p 0xf9eb50f5a4caea94628f34618830c2),(185,p 0xf9eb50d5a4baaa92628f34618830c2),(370,p 0xd98b50b5a4aaa88e628d2c518828c2),(397,p 0xb5ac9a278c628b1c318818c2),(26,p 0x2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step4108 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step8927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8928⟩, step8929⟩, True.intro⟩, step8930⟩, step8931⟩, step8932⟩, True.intro⟩, True.intro⟩, step8933⟩, True.intro⟩, step8934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4109 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 14 15 ?_
  decide +kernel

theorem step1605 : Forces 16 158 10 [1,3,0,0,8,0,0,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4102⟩, step4103⟩, True.intro⟩, step4104⟩, step4105⟩, step4106⟩, True.intro⟩, True.intro⟩, step4107⟩, step4108⟩, step4109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1606 : Forces 16 158 10 [1,3,0,0,8,0,0,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 9999 [(527,p 0xfbe7b163d8a32baea92628f34618830c2),(109,p 0xfbe7b16358a32bae990628f34518828c2),(54,p 0xfbe7b16358a32baa990628f34518828c2),(73,p 0xfbe7b16358a32baa890628d2c518828c2),(36,p 0xfbe6b16318a2ebaa88e628b2c518828c2),(55,p 0x7cc630aa688c630b1c318818c2),(245,p 0x7cc6309a278c63091c318818c2),(54,p 0x3dad2688e73891c318818c2)] ?_
  decide +kernel

end Pure16L158
