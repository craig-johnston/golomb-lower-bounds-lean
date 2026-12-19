import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2850 : Forces 16 158 11 [1,3,0,0,6,0,0,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282ea92628f34618830c2),(4,p 0xfbef9ab5192d282a990628f34518828c2),(4,p 0xfbec96b51729282688e628b24418820c2),(2,p 0x3ec96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step6458 : Forces 16 158 12 [1,3,10,0,6,0,0,9,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step6459 : Forces 16 158 12 [1,3,10,11,6,0,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step6460 : Forces 16 158 12 [1,3,10,0,6,11,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x3efbe7ad464b4a0b94730939478c41862083102),(244,p 0x3efbe6ad464b4a0a94730939478c41862083102),(488,p 0x7d92d6b12948739c2108),(243,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step6461 : Forces 16 158 12 [1,3,10,0,6,0,11,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(322,p 0x3efba62d45cb4a0524e44831468a41852082902),(323,p 0x3efb662d45ca4a0524e44831468a41852082902),(322,p 0x3ac96b5894a4318c),(645,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step6462 : Forces 16 158 12 [1,3,10,0,6,0,0,9,11,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(426,p 0x3efbe7ad4356918b41754a31478c41862083102),(425,p 0x3efb262d42d6916b41544831468a41852082902),(638,p 0xfb25ad63c63182108)] ?_
  decide +kernel

theorem step6463 : Forces 16 158 12 [1,3,10,0,6,0,0,9,0,8,11,0,0,5,2] [] Required := by
  refine priced 196 [(11,p 0x3ef9ec58f628c96941754931478c41862083102),(1,p 0x3ef9ec58f628c9694174c831478c41862083102),(2,p 0x3ef9ec58d628b96941544831468a41852082902),(2,p 0x3ef9ac58c628b96941544731458a41852082902),(2,p 0x1f318c2a4a504463182108),(4,p 0x7cc6304a524463182108)] ?_
  decide +kernel

theorem step6464 : Forces 16 158 12 [1,3,10,0,6,0,0,9,0,8,0,11,0,5,2] [] Required := by
  refine priced 10006 [(234,p 0x3e7b587cf5a8c98941754931478c41862083102),(157,p 0x3e7b587cf5a8c96941554931478c41862083102),(156,p 0x3e7b587cd5a8c96941544831468a41852082902),(391,p 0x3e7b586cc5a8b94941544831468a41852082902),(312,p 0xe6b45ad625291e318c),(78,p 0xd6b45ad625291e318c),(313,p 0x6b5a25291e318c)] ?_
  decide +kernel

theorem step6465 : Forces 16 158 12 [1,3,10,0,6,0,0,9,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step2851 : Forces 16 158 11 [1,3,10,0,6,0,0,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6459⟩, True.intro⟩, step6460⟩, step6461⟩, True.intro⟩, step6462⟩, True.intro⟩, step6463⟩, step6464⟩, step6465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2852 : Forces 16 158 11 [1,3,0,10,6,0,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 82 [(1,p 0x7df7cd5a8c9694154c8314398834618830c2),(6,p 0x7df7cd5a8c9694154c8314398834518828c2),(1,p 0x7df64b5a8b9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step2853 : Forces 16 158 11 [1,3,0,0,6,10,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(10,p 0x7df7cf5a8c98941728e614729134618830c2),(179,p 0x7df7cf5a8c96941728e612729134618830c2),(325,p 0x7df7cf5a8c96941528e612729134618830c2),(199,p 0x7df7cf5a8c96941528e612728f34618830c2),(10,p 0x7df7cd5a8c96941528e612728f34618830c2),(42,p 0x7df64b5a8a92941120e60e728b1c318818c2),(294,p 0xfb25ad65494a039ce1c318818c2),(105,p 0xe98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step6466 : Forces 16 158 12 [1,3,0,0,6,0,10,9,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step11944 : Forces 16 158 13 [1,3,11,0,6,0,10,9,0,8,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step11945 : Forces 16 158 13 [1,3,11,12,6,0,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step11946 : Forces 16 158 13 [1,3,11,0,6,12,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(220,p 0x1f7df3d6a3262502d2714930a49488e41872083902),(439,p 0x1f7df3d6a325a502d2714930949478c41862083102),(550,p 0x3ec96b5894a42108),(439,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step11947 : Forces 16 158 13 [1,3,11,0,6,0,10,9,12,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(364,p 0x1f7df3d6a1ab48c5a05ace54a31478c41862083102),(545,p 0x7df64c5a85ad244831468a41852082902),(182,p 0x3ecae5ad43463142108),(182,p 0xfb25ad63463142108),(909,p 0xdb25ad6)] ?_
  decide +kernel

theorem step11948 : Forces 16 158 13 [1,3,11,0,6,0,10,9,0,8,12,0,0,5,2] [] Required := by
  refine priced 10002 [(491,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(45,p 0x1f7cf62c731464b4a05a4e4c831468a41852082902),(104,p 0x1f7cf62c6b145cb4a0524e44831468a41852082902),(253,p 0x1f7cd62c63145cb4a0524e44831468a41852082902),(268,p 0xf98c6094a4318c)] ?_
  decide +kernel

theorem step17251 : Forces 16 158 14 [1,3,11,0,6,0,10,9,0,8,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step17252 : Forces 16 158 14 [1,3,11,13,6,0,10,9,0,8,0,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step17253 : Forces 16 158 14 [1,3,11,0,6,13,10,9,0,8,0,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step17254 : Forces 16 158 14 [1,3,11,0,6,0,10,9,13,8,0,12,0,5,2] [] Required := by
  refine priced 10001 [(326,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(119,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(475,p 0x3e7b586cc5a85ad244831468a41852082902),(208,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17255 : Forces 16 158 14 [1,3,11,0,6,0,10,9,0,8,13,12,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0xf9ed60f6ac7b5464b4a05a4e54931478c41862083102),(107,p 0xf9ed60f6ac7b5464b4a05a4e4c831478c41852082902),(323,p 0xf9ed60f6ac6b5464b4a0524e4c831478c41852082902),(107,p 0xf9ed60f6ac6b5464b4a0524e4c831468a41852082902),(108,p 0x1f39ac2a4a503c63142108)] ?_
  decide +kernel

theorem step17256 : Forces 16 158 14 [1,3,11,0,6,0,10,9,0,8,0,12,13,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a62d45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step11949 : Forces 16 158 13 [1,3,11,0,6,0,10,9,0,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17252⟩, True.intro⟩, step17253⟩, True.intro⟩, True.intro⟩, step17254⟩, True.intro⟩, step17255⟩, True.intro⟩, step17256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11950 : Forces 16 158 13 [1,3,11,0,6,0,10,9,0,8,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step6467 : Forces 16 158 12 [1,3,11,0,6,0,10,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11945⟩, True.intro⟩, step11946⟩, True.intro⟩, True.intro⟩, step11947⟩, True.intro⟩, step11948⟩, step11949⟩, step11950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6468 : Forces 16 158 12 [1,3,0,11,6,0,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(56,p 0x3efbe7ad464b4a05a4e549314398834618830c2),(777,p 0x3efbe6ad464b4a0524e4c8314398834518828c2),(56,p 0x3efb25ad45ca4a0524e4c8314398834518828c2),(111,p 0x3eeb25ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step6469 : Forces 16 158 12 [1,3,0,0,6,11,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(71,p 0x3efbe7ad464b4a05a4e29261492913c718838c2),(496,p 0x3efbe7ad464b4a05a4e292612928f34618830c2),(71,p 0x3efbe7ad464b4a0524e292612928f34618830c2),(213,p 0xfbec96b517292812938b24418820c2),(71,p 0x1f7cb5aca92940b1c318818c2),(213,p 0x7d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step6470 : Forces 16 158 12 [1,3,0,0,6,0,10,9,11,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step6471 : Forces 16 158 12 [1,3,0,0,6,0,10,9,0,8,11,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step6472 : Forces 16 158 12 [1,3,0,0,6,0,10,9,0,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(71,p 0x3e7b587cf5a8c98940b49ca94628f34618830c2),(286,p 0x3e7b587cf5a8c98940b49ca92628f34618830c2),(500,p 0x3e7b5874c5a8b94940a49c890628d2c518828c2),(286,p 0x3e7b5864c5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step6473 : Forces 16 158 12 [1,3,0,0,6,0,10,9,0,8,0,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step2854 : Forces 16 158 11 [1,3,0,0,6,0,10,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6467⟩, step6468⟩, True.intro⟩, step6469⟩, True.intro⟩, True.intro⟩, step6470⟩, True.intro⟩, step6471⟩, step6472⟩, step6473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2855 : Forces 16 158 11 [1,3,0,0,6,0,0,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x7df7cf5a86ad231682ea94628f34618830c2),(65,p 0x7df7cf5a862d231682aa92628f34618830c2),(32,p 0x7df7cc5a862d22d682a990628d2c518828c2),(544,p 0x7df74c5a85ad22d682a990628d2c518828c2),(129,p 0x7dd2d6b2268c628b1c318818c2),(192,p 0x7d92d6b1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step2856 : Forces 16 158 11 [1,3,0,0,6,0,0,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 10002 [(45,p 0x7df3d8b1ec51931282ea92628f34618830c2),(535,p 0x7df3d8b1ec5192d282ea92628f34618830c2),(45,p 0x7df3d8b1ac5172d282e890628d2c518828c2),(134,p 0x7df3d8b1ac5172d282a890628d2c518828c2),(45,p 0x7df358b18c5172d282a890628d2c518828c2),(134,p 0x3e63185494a088c630b1c318818c2),(178,p 0xf98c6094a488c63091c318818c2)] ?_
  decide +kernel

theorem step2857 : Forces 16 158 11 [1,3,0,0,6,0,0,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 999999 [(33333,p 0x7cf6b0f9eb51931282ea92628f34618830c2),(7143,p 0x7cf6b0f9eb51931282aa92628f34618830c2),(3572,p 0x7cf6b0f9ab5192d282a990628d2c518828c2),(28571,p 0x7cf6b0e98b51729282a890628d2c518828c2),(15476,p 0x7cf6b0d98b51729282a890628d2c518828c2),(22619,p 0x7cf6b0c96b51529282278e628b1c318818c2),(5953,p 0x6b5a25291e318c1c318818c2)] ?_
  decide +kernel

theorem step6474 : Forces 16 158 12 [1,3,0,0,6,0,0,9,0,8,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step6475 : Forces 16 158 12 [1,3,11,0,6,0,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6476 : Forces 16 158 12 [1,3,0,11,6,0,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 12 15 17 ?_
  decide +kernel

theorem step6477 : Forces 16 158 12 [1,3,0,0,6,11,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6478 : Forces 16 158 12 [1,3,0,0,6,0,11,9,0,8,0,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step6479 : Forces 16 158 12 [1,3,0,0,6,0,0,9,11,8,0,0,10,5,2] [] Required := by
  refine priced 10000 [(280,p 0x1f7cf5a86ad231682ea94629134618830c2),(187,p 0x1f7cd5a862d22d682a990628f34518828c2),(187,p 0x1f74c5a85ad22d682a990628d2c518828c2),(94,p 0x1f64b5a85ad22d682a890628d2c518828c2),(747,p 0x6d72d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6480 : Forces 16 158 12 [1,3,0,0,6,0,0,9,0,8,11,0,10,5,2] [] Required := by
  refine priced 10001 [(556,p 0x1f3d8b1ec5192d282ea92628f34618830c2),(277,p 0x1f3d8b18c5172d282a890628d2c518828c2),(139,p 0x63185494a088c63091c318818c2),(139,p 0x18c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step6481 : Forces 16 158 12 [1,3,0,0,6,0,0,9,0,8,0,11,10,5,2] [] Required := by
  refine priced 10003 [(278,p 0xf9eb5192d282aa92629134618830c2),(278,p 0xf9ab51729282a990628d2c518828c2),(277,p 0xf98b51729282a890628d2c518828c2),(186,p 0xc96b51529282288e628b1c318818c2),(370,p 0xc96b51529282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2858 : Forces 16 158 11 [1,3,0,0,6,0,0,9,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step6474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6475⟩, step6476⟩, True.intro⟩, step6477⟩, step6478⟩, True.intro⟩, step6479⟩, True.intro⟩, step6480⟩, step6481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1264 : Forces 16 158 10 [1,3,0,0,6,0,0,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step2850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2851⟩, step2852⟩, True.intro⟩, step2853⟩, step2854⟩, True.intro⟩, step2855⟩, True.intro⟩, step2856⟩, step2857⟩, step2858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2859 : Forces 16 158 11 [1,3,0,0,6,0,0,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4baea92628f34618830c2),(4,p 0xfbef9ab50c5a4baa990628f34518828c2),(4,p 0xfbec96b50b5a4aa688e628b24418820c2),(2,p 0x7d92d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step2860 : Forces 16 158 11 [1,3,10,0,6,0,0,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(95,p 0x7df7cf5a87ad265754a31478e41872083902),(189,p 0x7df7cf5a86ad265754931478c41862083102),(126,p 0x7df6cc5a862d255544731468a41852082902),(505,p 0x7df64c5a85ad255544731468a41852082902),(347,p 0x3ecae5ad444f3463142108),(1167,p 0x1b64b5ac89e318c)] ?_
  decide +kernel

theorem step2861 : Forces 16 158 11 [1,3,0,10,6,0,0,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 5001 [(52,p 0x7df7cd5a862d25d54c9314398834618830c2),(366,p 0x7df7cd5a862d25d54c8314398834518828c2),(52,p 0x7df64c5a85ad25d54c8314398834518828c2),(13,p 0x7df64b5a85ad255544731431882c518828c2),(13,p 0x3edae5ad42d692a9a2398a24418820c2)] ?_
  decide +kernel

theorem step2862 : Forces 16 158 11 [1,3,0,0,6,10,0,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(111,p 0x7df7cf5a86ad265728e61472913c718838c2),(222,p 0x7df7cf5a86ad265528e614729134618830c2),(111,p 0x7df7cf5a86ad25d528e614729134618830c2),(112,p 0x7df7cf5a862d25d528e614728f34618830c2),(111,p 0x7df7ce5a862d25d528e612728f34618830c2),(555,p 0x1f64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step6482 : Forces 16 158 12 [1,3,0,0,6,0,10,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11951 : Forces 16 158 13 [1,3,11,0,6,0,10,0,9,8,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step11952 : Forces 16 158 13 [1,3,11,12,6,0,10,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step11953 : Forces 16 158 13 [1,3,11,0,6,12,10,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step11954 : Forces 16 158 13 [1,3,11,0,6,0,10,12,9,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(364,p 0x1f7df3d6a1ab48c5a05ace54a31478c41862083102),(545,p 0x7df64c5a85ad244831468a41852082902),(182,p 0x3ecae5ad43463142108),(182,p 0xfb25ad63463142108),(909,p 0xdb25ad6)] ?_
  decide +kernel

theorem step11955 : Forces 16 158 13 [1,3,11,0,6,0,10,0,9,8,12,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b143589325a0e54931478c41862083102),(2,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(1,p 0xfbe6b16318a2e520e44731468a41852082902),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17257 : Forces 16 158 14 [1,3,11,0,6,0,10,0,9,8,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17258 : Forces 16 158 14 [1,3,11,13,6,0,10,0,9,8,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17259 : Forces 16 158 14 [1,3,11,0,6,13,10,0,9,8,0,12,0,5,2] [] Required := by
  refine priced 9999 [(260,p 0xf9ed61f3d6a1eb4992d0714830a41488e41872083902),(389,p 0xf9ed61f396a18b497290714830941478c41862083102),(130,p 0x1f3dac325ad44c841c2908),(260,p 0x7cd6b05ad64c841c2108)] ?_
  decide +kernel

theorem step17260 : Forces 16 158 14 [1,3,11,0,6,0,10,13,9,8,0,12,0,5,2] [] Required := by
  refine priced 10001 [(326,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(119,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(475,p 0x3e7b586cc5a85ad244831468a41852082902),(208,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17261 : Forces 16 158 14 [1,3,11,0,6,0,10,0,9,8,13,12,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17262 : Forces 16 158 14 [1,3,11,0,6,0,10,0,9,8,0,12,13,5,2] [] Required := by
  refine priced 10001 [(536,p 0x3e6ad431692e520e4c831468a41852082902),(357,p 0x3662d42d692a520e44731468a41852082902),(178,p 0x64b5a8a90838f1cc5162106),(1429,p 0xb5ac42103463142108)] ?_
  decide +kernel

theorem step11956 : Forces 16 158 13 [1,3,11,0,6,0,10,0,9,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17258⟩, True.intro⟩, step17259⟩, True.intro⟩, step17260⟩, True.intro⟩, True.intro⟩, step17261⟩, True.intro⟩, step17262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11957 : Forces 16 158 13 [1,3,11,0,6,0,10,0,9,8,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step6483 : Forces 16 158 12 [1,3,11,0,6,0,10,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11952⟩, True.intro⟩, step11953⟩, True.intro⟩, step11954⟩, True.intro⟩, True.intro⟩, step11955⟩, step11956⟩, step11957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6484 : Forces 16 158 12 [1,3,0,11,6,0,10,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step6485 : Forces 16 158 12 [1,3,0,0,6,11,10,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step6486 : Forces 16 158 12 [1,3,0,0,6,0,10,11,9,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(118,p 0x3efbe7ad4356918b40b59ca92628f34518828c2),(157,p 0x3efbe6ad4316916b40b59ca92628f34518828c2),(118,p 0x3efbe6ad4316916b40b59ca92628f2c518828c2),(589,p 0x1f7db316a16b48b5a0990628d2c518828c2),(197,p 0x7df64b5a878c628b1c318818c2),(98,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step6487 : Forces 16 158 12 [1,3,0,0,6,0,10,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x3ef9ec58f6286b125cb41ca92628f3c618830c2),(322,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(161,p 0x3ef9ec58d62863125cb41c990628f2c518828c2),(162,p 0x3e63184c841c78c628b1c318818c2),(484,p 0xd6b418c6)] ?_
  decide +kernel

theorem step11958 : Forces 16 158 13 [1,3,0,0,6,0,10,0,9,8,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17263 : Forces 16 158 14 [1,3,12,0,6,0,10,0,9,8,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17264 : Forces 16 158 14 [1,3,12,13,6,0,10,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17265 : Forces 16 158 14 [1,3,12,0,6,13,10,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 9999 [(260,p 0xf9ed61f3d6a1eb4992d0714830a41488e41872083902),(389,p 0xf9ed61f396a18b497290714830941478c41862083102),(130,p 0x1f3dac325ad44c841c2908),(260,p 0x7cd6b05ad64c841c2108)] ?_
  decide +kernel

theorem step17266 : Forces 16 158 14 [1,3,12,0,6,0,10,13,9,8,0,11,0,5,2] [] Required := by
  refine priced 10001 [(326,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(119,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(475,p 0x3e7b586cc5a85ad244831468a41852082902),(208,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17267 : Forces 16 158 14 [1,3,12,0,6,0,10,0,9,8,13,11,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step19851 : Forces 16 158 15 [1,3,12,0,6,0,10,0,9,8,0,11,13,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step19852 : Forces 16 158 15 [1,3,12,14,6,0,10,0,9,8,0,11,13,5,2] [] Required := by
  refine collision 3 5 12 15 20 ?_
  decide +kernel

theorem step19853 : Forces 16 158 15 [1,3,12,0,6,14,10,0,9,8,0,11,13,5,2] [] Required := by
  refine collision 4 6 12 15 20 ?_
  decide +kernel

theorem step19854 : Forces 16 158 15 [1,3,12,0,6,0,10,14,9,8,0,11,13,5,2] [] Required := by
  refine collision 7 10 11 15 31 ?_
  decide +kernel

theorem step19855 : Forces 16 158 15 [1,3,12,0,6,0,10,0,9,8,14,11,13,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step17268 : Forces 16 158 14 [1,3,12,0,6,0,10,0,9,8,0,11,13,5,2] [] Required := by
  refine splitGap ?_ step19851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19852⟩, True.intro⟩, step19853⟩, True.intro⟩, step19854⟩, True.intro⟩, True.intro⟩, step19855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11959 : Forces 16 158 13 [1,3,12,0,6,0,10,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step17263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17264⟩, True.intro⟩, step17265⟩, True.intro⟩, step17266⟩, True.intro⟩, True.intro⟩, step17267⟩, True.intro⟩, step17268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11960 : Forces 16 158 13 [1,3,0,12,6,0,10,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x1f3dac3e6ad431692e520e54931441883c718838c2),(784,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(54,p 0x1f3dac3e6ad431692a520e4c8314398834518828c2),(81,p 0xf9ed6192d6a2a4a0e447314398834518828c2)] ?_
  decide +kernel

theorem step11961 : Forces 16 158 13 [1,3,0,0,6,12,10,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 2501 [(125,p 0x1f3dac3e7ad43d69325a0e29061482913c718838c2),(14,p 0x1f3dac3e6ad431692e520e290612828f34618830c2),(97,p 0xf9cd60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step11962 : Forces 16 158 13 [1,3,0,0,6,0,10,12,9,8,0,11,0,5,2] [] Required := by
  refine priced 10004 [(148,p 0x1f3dac3e7ad4356918b40b59ca9462913c618830c2),(237,p 0xf9ed61f356a18b48b5a0990628d2c518828c2),(562,p 0x7cf6b0d98b50c5a4990628d2c518828c2),(207,p 0x7cf6b0c96b50b5a478e628b1c318818c2),(89,p 0x3e7b5864b5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step11963 : Forces 16 158 13 [1,3,0,0,6,0,10,0,9,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(128,p 0x1f3dac1ed58f6a86b525cb41ca94628f3c618830c2),(128,p 0x1f3dac1ed58f6a86b525cb41ca92628f34618830c2),(257,p 0xf9ed60f6ac6b545ca41c992628f34518828c2),(128,p 0x7cf6b07b565ca41c890628d2c518828c2),(256,p 0x7cf6b0735654a41c890628d2c518828c2),(129,p 0x3e6b584c841c78c628b1c318818c2),(128,p 0x7b5a21081a318a1c318818c2)] ?_
  decide +kernel

theorem step11964 : Forces 16 158 13 [1,3,0,0,6,0,10,0,9,8,0,11,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step6488 : Forces 16 158 12 [1,3,0,0,6,0,10,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step11958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11959⟩, step11960⟩, True.intro⟩, step11961⟩, True.intro⟩, step11962⟩, True.intro⟩, True.intro⟩, step11963⟩, True.intro⟩, step11964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11965 : Forces 16 158 13 [1,3,0,0,6,0,10,0,9,8,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11966 : Forces 16 158 13 [1,3,12,0,6,0,10,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11967 : Forces 16 158 13 [1,3,0,12,6,0,10,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 12 15 18 ?_
  decide +kernel

theorem step11968 : Forces 16 158 13 [1,3,0,0,6,12,10,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step11969 : Forces 16 158 13 [1,3,0,0,6,0,10,12,9,8,0,0,11,5,2] [] Required := by
  refine priced 10001 [(139,p 0xfbe7ad4356918b40b59ca94629134618830c2),(417,p 0x7df356a18b48b5a0990628f2c518828c2),(138,p 0x7db316a16b48b5a0890628d2c518828c2),(139,p 0x3ed98b50b5a4890628d2c518828c2),(695,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step11970 : Forces 16 158 13 [1,3,0,0,6,0,10,0,9,8,12,0,11,5,2] [] Required := by
  refine priced 9997 [(256,p 0xf9ec58f6286b125cb41c992628f34618830c2),(513,p 0xf9ec58d62863125ca41c990628f2c518828c2),(513,p 0x63184c841c78c628b1c318818c2),(256,p 0x18c60842068c628b1c318818c2)] ?_
  decide +kernel

theorem step11971 : Forces 16 158 13 [1,3,0,0,6,0,10,0,9,8,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6489 : Forces 16 158 12 [1,3,0,0,6,0,10,0,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step11965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11966⟩, step11967⟩, True.intro⟩, step11968⟩, True.intro⟩, step11969⟩, True.intro⟩, True.intro⟩, step11970⟩, step11971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2863 : Forces 16 158 11 [1,3,0,0,6,0,10,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6483⟩, step6484⟩, True.intro⟩, step6485⟩, True.intro⟩, step6486⟩, True.intro⟩, True.intro⟩, step6487⟩, step6488⟩, step6489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2864 : Forces 16 158 11 [1,3,0,0,6,0,0,10,9,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x7df7cf5a86ad231682ea94628f34618830c2),(65,p 0x7df7cf5a862d231682aa92628f34618830c2),(32,p 0x7df7cc5a862d22d682a990628d2c518828c2),(544,p 0x7df74c5a85ad22d682a990628d2c518828c2),(129,p 0x7dd2d6b2268c628b1c318818c2),(192,p 0x7d92d6b1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step2865 : Forces 16 158 11 [1,3,0,0,6,0,0,0,9,8,10,0,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x7df3d8b1ec50d624caea92628f34618830c2),(389,p 0x7df3d8b1ec50c624baea92628f34618830c2),(247,p 0x7df3d8b1ac50c624baa990628f34518828c2),(35,p 0x3ef98c58c628baa88e628b2c518828c2),(142,p 0x1f318c2688c630b1c318818c2),(282,p 0x1f318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step6490 : Forces 16 158 12 [1,3,0,0,6,0,0,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb50c5a4baea92628f34618830c2),(4,p 0x7cf6b0f9ab50c5a4baa990628f34518828c2),(4,p 0x7cf6b0c96b50b5a4aa688e628b24418820c2),(2,p 0x7b5a2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step6491 : Forces 16 158 12 [1,3,11,0,6,0,0,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(260,p 0x3e7b587cf5a87ad265754a31478e41862083102),(65,p 0x3e7b587cf5a86ad25d554931478c41862083102),(65,p 0x3e7b587ce5a862d25d554931478c41862083102),(519,p 0x3e7b586cc5a862d255544731468a41852082902),(909,p 0xd6b489e318c)] ?_
  decide +kernel

theorem step6492 : Forces 16 158 12 [1,3,0,11,6,0,0,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step6493 : Forces 16 158 12 [1,3,0,0,6,11,0,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11972 : Forces 16 158 13 [1,3,0,0,6,0,11,0,9,8,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17269 : Forces 16 158 14 [1,3,12,0,6,0,11,0,9,8,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17270 : Forces 16 158 14 [1,3,12,13,6,0,11,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17271 : Forces 16 158 14 [1,3,12,0,6,13,11,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 9999 [(260,p 0xf9ed61f3d6a1eb4992d0714830a41488e41872083902),(389,p 0xf9ed61f396a18b497290714830941478c41862083102),(130,p 0x1f3dac325ad44c841c2908),(260,p 0x7cd6b05ad64c841c2108)] ?_
  decide +kernel

theorem step17272 : Forces 16 158 14 [1,3,12,0,6,0,11,13,9,8,0,10,0,5,2] [] Required := by
  refine priced 10001 [(326,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(119,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(475,p 0x3e7b586cc5a85ad244831468a41852082902),(208,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17273 : Forces 16 158 14 [1,3,12,0,6,0,11,0,9,8,13,10,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17274 : Forces 16 158 14 [1,3,12,0,6,0,11,0,9,8,0,10,13,5,2] [] Required := by
  refine priced 10001 [(536,p 0x3e6ad431692e520e4c831468a41852082902),(357,p 0x3662d42d692a520e44731468a41852082902),(178,p 0x64b5a8a90838f1cc5162106),(1429,p 0xb5ac42103463142108)] ?_
  decide +kernel

theorem step11973 : Forces 16 158 13 [1,3,12,0,6,0,11,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17270⟩, True.intro⟩, step17271⟩, True.intro⟩, step17272⟩, True.intro⟩, True.intro⟩, step17273⟩, True.intro⟩, step17274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11974 : Forces 16 158 13 [1,3,0,12,6,0,11,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x1f3dac3e6ad431692e520e54931441883c718838c2),(784,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(54,p 0x1f3dac3e6ad431692a520e4c8314398834518828c2),(81,p 0xf9ed6192d6a2a4a0e447314398834518828c2)] ?_
  decide +kernel

theorem step11975 : Forces 16 158 13 [1,3,0,0,6,12,11,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 2501 [(125,p 0x1f3dac3e7ad43d69325a0e29061482913c718838c2),(14,p 0x1f3dac3e6ad431692e520e290612828f34618830c2),(97,p 0xf9cd60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step11976 : Forces 16 158 13 [1,3,0,0,6,0,11,12,9,8,0,10,0,5,2] [] Required := by
  refine priced 10004 [(148,p 0x1f3dac3e7ad4356918b40b59ca9462913c618830c2),(237,p 0xf9ed61f356a18b48b5a0990628d2c518828c2),(562,p 0x7cf6b0d98b50c5a4990628d2c518828c2),(207,p 0x7cf6b0c96b50b5a478e628b1c318818c2),(89,p 0x3e7b5864b5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step11977 : Forces 16 158 13 [1,3,0,0,6,0,11,0,9,8,12,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(4,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(4,p 0x3e7b5854941c88e628b24418820c2),(2,p 0x7b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step11978 : Forces 16 158 13 [1,3,0,0,6,0,11,0,9,8,0,10,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step6494 : Forces 16 158 12 [1,3,0,0,6,0,11,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11973⟩, step11974⟩, True.intro⟩, step11975⟩, True.intro⟩, step11976⟩, True.intro⟩, True.intro⟩, step11977⟩, True.intro⟩, step11978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6495 : Forces 16 158 12 [1,3,0,0,6,0,0,11,9,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(165,p 0x3e7b587cf5a86ad231682aa92628f34618830c2),(184,p 0x3e7b587cd5a862d22d682aa92628f34618830c2),(542,p 0x3e7b5874c5a862d22d682a990628d2c518828c2),(156,p 0xf9ed6192d6a2678c628b1c318818c2),(119,p 0x3e73582d6b2268c628b1c318818c2),(37,p 0x3e6b582d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step6496 : Forces 16 158 12 [1,3,0,0,6,0,0,0,9,8,11,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed58f6a8baea92628f34618830c2),(4,p 0x1f3dac1ed58d6a8baa990628f34518828c2),(4,p 0x7cf6b0aa688e628b24418820c2),(2,p 0x3dad2278c63091c318818c2)] ?_
  decide +kernel

theorem step6497 : Forces 16 158 12 [1,3,0,0,6,0,0,0,9,8,0,10,11,5,2] [] Required := by
  refine priced 9996 [(40,p 0xf9cb50c5a4baaa92628f34618830c2),(648,p 0xf9ab50c5a4baa990628f34518828c2),(162,p 0x64b5a8aa678e628d24418820c2),(81,p 0x64b5a8aa678e628b1c318818c2),(526,p 0x64b5a89a278c628b1c318818c2),(81,p 0xb5ac9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2866 : Forces 16 158 11 [1,3,0,0,6,0,0,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step6490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6491⟩, step6492⟩, True.intro⟩, step6493⟩, step6494⟩, step6495⟩, True.intro⟩, True.intro⟩, step6496⟩, True.intro⟩, step6497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2867 : Forces 16 158 11 [1,3,0,0,6,0,0,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step1265 : Forces 16 158 10 [1,3,0,0,6,0,0,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step2859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2860⟩, step2861⟩, True.intro⟩, step2862⟩, step2863⟩, step2864⟩, True.intro⟩, True.intro⟩, step2865⟩, step2866⟩, step2867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1266 : Forces 16 158 10 [1,3,0,0,6,0,0,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(532,p 0xfbe7b163d8a32bae992628f34618830c2),(106,p 0xfbe7b16358a32bae992628f34518828c2),(213,p 0xfbe7b16318a2ebaa990628d2c518828c2),(213,p 0x3dad2689e318c1c318818c2),(213,p 0x94a439ce)] ?_
  decide +kernel

end Pure16L158
