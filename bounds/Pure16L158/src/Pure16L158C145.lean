import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4227 : Forces 16 158 11 [1,3,0,0,9,0,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282ea92628f34618830c2),(4,p 0xfbef9ab5192d282a990628f34518828c2),(4,p 0xfbec96b51729282688e628b24418820c2),(2,p 0x3ec96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step9151 : Forces 16 158 12 [1,3,10,0,9,0,0,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step9152 : Forces 16 158 12 [1,3,10,11,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step9153 : Forces 16 158 12 [1,3,10,0,9,11,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3efbe7ad464b4a0a94730939478c41862083102),(111,p 0x3efb662d45ca4a0a90730839468a41852082902),(333,p 0x1f6572d6a2a4a504473982108),(111,p 0xd98c6094a439ce),(111,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step14969 : Forces 16 158 13 [1,3,10,0,9,0,11,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14970 : Forces 16 158 13 [1,3,10,12,9,0,11,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step14971 : Forces 16 158 13 [1,3,10,0,9,12,11,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(317,p 0x1f7df3d6a3262502d2714930a49488e41872083902),(318,p 0x1f7df3d6a325a502d2714930949478c41862083102),(317,p 0x3ecae5ad45494a02108),(159,p 0x3ec96b5894a42108),(952,p 0x366318)] ?_
  decide +kernel

theorem step14972 : Forces 16 158 13 [1,3,10,0,9,0,11,8,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14973 : Forces 16 158 13 [1,3,10,0,9,0,11,8,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step14974 : Forces 16 158 13 [1,3,10,0,9,0,11,8,0,6,0,12,0,5,2] [] Required := by
  refine priced 10004 [(390,p 0x1f3dac3e7ad464c4a05a4e54931478c41862083102),(86,p 0x1f3dac3e72d464b4a0524e4c831468a41852082902),(520,p 0x1f3dac3662d45ca4a0524e44831458a41852082902),(43,p 0x1ad6894a4318c),(693,p 0xd6b4318c)] ?_
  decide +kernel

theorem step14975 : Forces 16 158 13 [1,3,10,0,9,0,11,8,0,6,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step9154 : Forces 16 158 12 [1,3,10,0,9,0,11,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14970⟩, True.intro⟩, step14971⟩, True.intro⟩, True.intro⟩, step14972⟩, True.intro⟩, step14973⟩, step14974⟩, step14975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9155 : Forces 16 158 12 [1,3,10,0,9,0,0,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(149,p 0x3efbe7ad4316918b41754a31478c41862083102),(896,p 0x3efb662d4316916b41544831468a41852082902),(597,p 0x1f64b5ac79a318a),(149,p 0x1b318c1e318c)] ?_
  decide +kernel

theorem step9156 : Forces 16 158 12 [1,3,10,0,9,0,0,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x3ef9ec58f628c96941754931478c41862083102),(63,p 0x3ef9ec58d628c9694174c831478c41852082902),(63,p 0x3ef9ec58d628c96941544831468a41852082902),(126,p 0x3ef9ac58c628b96941544731458a41852082902),(347,p 0x7cc6304a523c63182108)] ?_
  decide +kernel

theorem step14976 : Forces 16 158 13 [1,3,10,0,9,0,0,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8c96941754931478c41862083102),(4,p 0x3e7b587cd5a8c9694154c831478c41852082902),(4,p 0x3e7b5864b5a8b94941344731458841842082102),(2,p 0x1ed68b5ac4a523c63182108)] ?_
  decide +kernel

theorem step14977 : Forces 16 158 13 [1,3,10,12,9,0,0,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a0baa498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5192d282a99062873103186),(4,p 0x1f3dac325ad45ca4a09a2398a),(2,p 0xf6b45ad625291e318c)] ?_
  decide +kernel

theorem step14978 : Forces 16 158 13 [1,3,10,0,9,12,0,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f3dac3e7ad464c4a0a94730939478c41862083102),(555,p 0x1f3dac3262d454a4a0990730739458841842082102)] ?_
  decide +kernel

theorem step14979 : Forces 16 158 13 [1,3,10,0,9,0,12,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(390,p 0x1f3dac3e7ad464c4a05a4e54931478c41862083102),(86,p 0x1f3dac3e72d464b4a0524e4c831468a41852082902),(520,p 0x1f3dac3662d45ca4a0524e44831458a41852082902),(43,p 0x1ad6894a4318c),(693,p 0xd6b4318c)] ?_
  decide +kernel

theorem step14980 : Forces 16 158 13 [1,3,10,0,9,0,0,8,12,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(270,p 0x1f3dac3e6ad4316916b4154c831468a41852082902),(811,p 0x1f3dac3662d4316916b41544831468a41852082902),(270,p 0x7cd6b0b96b5113463142108),(541,p 0x35ad1e318c),(1081,p 0x318c)] ?_
  decide +kernel

theorem step14981 : Forces 16 158 13 [1,3,10,0,9,0,0,8,0,6,12,11,0,5,2] [] Required := by
  refine priced 10001 [(83,p 0x1f3dac1ed58f6a8d98941754931478c41862083102),(332,p 0x1f3dac1ed58f6a8c96941754931478c41862083102),(83,p 0x1f3dac1ed58f6a8c9694174c831478c41852082902),(249,p 0x1f3dac1ed58d6a8c9694154c831478c41852082902),(83,p 0x1f3dac1ed58d6a8c9694154c831468a41852082902),(207,p 0xf6b44a523c63182108)] ?_
  decide +kernel

theorem step14982 : Forces 16 158 13 [1,3,10,0,9,0,0,8,0,6,0,11,12,5,2] [] Required := by
  refine priced 9996 [(312,p 0x7cf5a8b96941544831468c41852082902),(625,p 0x64c5a8a94941144731458841842082102),(1250,p 0x192d6a2a525044f18c5162106),(625,p 0x1e318c)] ?_
  decide +kernel

theorem step9157 : Forces 16 158 12 [1,3,10,0,9,0,0,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step14976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14977⟩, True.intro⟩, step14978⟩, step14979⟩, True.intro⟩, step14980⟩, True.intro⟩, step14981⟩, True.intro⟩, step14982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9158 : Forces 16 158 12 [1,3,10,0,9,0,0,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step4228 : Forces 16 158 11 [1,3,10,0,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9152⟩, True.intro⟩, step9153⟩, step9154⟩, True.intro⟩, step9155⟩, True.intro⟩, step9156⟩, step9157⟩, step9158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4229 : Forces 16 158 11 [1,3,0,10,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(57,p 0x7df7cf5a8c969417549314418834618830c2),(114,p 0x7df7cf5a8c969417549314398834618830c2),(58,p 0x7df7cd5a8c969415549314398834618830c2),(571,p 0x7df7cd5a8c9694154c8314398834518828c2),(171,p 0x7df64b5a8b94941544731431882c518828c2)] ?_
  decide +kernel

theorem step4230 : Forces 16 158 11 [1,3,0,0,9,10,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(58,p 0x7df7cf5a8c96941728e61472913c618830c2),(605,p 0x7df7cf5a8c96941528e612728f34618830c2),(57,p 0x7df7cd5a8c96941528e612728f34618830c2),(29,p 0x7df64b5a8a94941120e60e728d24418820c2),(260,p 0x3edae5ad454a4a088e73091c318818c2),(86,p 0xfb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step9159 : Forces 16 158 12 [1,3,0,0,9,0,10,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14983 : Forces 16 158 13 [1,3,11,0,9,0,10,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14984 : Forces 16 158 13 [1,3,11,12,9,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step14985 : Forces 16 158 13 [1,3,11,0,9,12,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(317,p 0x1f7df3d6a3262502d2714930a49488e41872083902),(318,p 0x1f7df3d6a325a502d2714930949478c41862083102),(317,p 0x3ecae5ad45494a02108),(159,p 0x3ec96b5894a42108),(952,p 0x366318)] ?_
  decide +kernel

theorem step14986 : Forces 16 158 13 [1,3,11,0,9,0,10,8,12,6,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step14987 : Forces 16 158 13 [1,3,11,0,9,0,10,8,0,6,12,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step14988 : Forces 16 158 13 [1,3,11,0,9,0,10,8,0,6,0,12,0,5,2] [] Required := by
  refine priced 10002 [(216,p 0x1f3dac3e7ad464c4a05a4e54931488c41862083102),(144,p 0x1f3dac3e7ad464c4a05a4e54931478c41862083102),(216,p 0x1f3dac3e6ad45cb4a0524e4c831468a41852082902),(71,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(504,p 0x1f3dac3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step14989 : Forces 16 158 13 [1,3,11,0,9,0,10,8,0,6,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1294863182108)] ?_
  decide +kernel

theorem step9160 : Forces 16 158 12 [1,3,11,0,9,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14984⟩, True.intro⟩, step14985⟩, True.intro⟩, True.intro⟩, step14986⟩, True.intro⟩, step14987⟩, step14988⟩, step14989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9161 : Forces 16 158 12 [1,3,0,11,9,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(111,p 0x3efbe72d464b4a05a4e549314418834618830c2),(111,p 0x3efbe6ad464b4a05a4e549314418834518828c2),(556,p 0x3efbe6ad464b4a0524e4c8314398834518828c2),(222,p 0x3efb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step9162 : Forces 16 158 12 [1,3,0,0,9,11,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(601,p 0x3efbe7ad464b4a05a4e292612928f34618830c2),(109,p 0xfbec98b517292812938d2c418820c2),(110,p 0xfbec96b517292812938b24418820c2),(109,p 0xfbec96b515292812938b24418820c2),(55,p 0x7df5cb5a8a92940b24318818c2),(164,p 0x7d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step9163 : Forces 16 158 12 [1,3,0,0,9,0,10,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(339,p 0x3efbe7ad4356918b40b59ca94629134618830c2),(85,p 0x3efbe72d4316918b40b59ca92628f34518828c2),(254,p 0x1f7d9316a16b48b5a088e628b2c518828c2),(452,p 0xfbec96b50b5a488e628b24418820c2),(28,p 0x1f6572d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step9164 : Forces 16 158 12 [1,3,0,0,9,0,10,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 10001 [(534,p 0x3ef9ec58f628c96940b49ca92628f34618830c2),(59,p 0x3ef9ec58d628c96940b49c990628f34518828c2),(60,p 0x3ef9ec58d628c96940a49c990628f34518828c2),(59,p 0x3ef9ec58d628c96940a49c990628d2c518828c2),(119,p 0x3ef9ac58c628b96940a49c88e628b2c518828c2),(267,p 0x3e631825290c63091c318818c2)] ?_
  decide +kernel

theorem step9165 : Forces 16 158 12 [1,3,0,0,9,0,10,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x3e7b587cf5a8c98940b49ca92629134618830c2),(203,p 0x3e7b587cf5a8c98940b49ca92628f34618830c2),(153,p 0x3e7b587ce5a8c96940a49c990628f2c518828c2),(101,p 0x3e7b586cc5a8b94940a49c890628d2c518828c2),(559,p 0x3e7b5864c5a8a94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step9166 : Forces 16 158 12 [1,3,0,0,9,0,10,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step4231 : Forces 16 158 11 [1,3,0,0,9,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9160⟩, step9161⟩, True.intro⟩, step9162⟩, True.intro⟩, True.intro⟩, step9163⟩, True.intro⟩, step9164⟩, step9165⟩, step9166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4232 : Forces 16 158 11 [1,3,0,0,9,0,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x7df7cf5a86ad231682ea94629134618830c2),(196,p 0x7df7cf5a862d231682ea92628f34618830c2),(392,p 0x7df6cc5a85ad22d682a88e628d2c518828c2),(589,p 0x1f6d72d6a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step4233 : Forces 16 158 11 [1,3,0,0,9,0,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(521,p 0x7df3d8b1ec5192d282ea92628f34618830c2),(104,p 0x7df3d8b1ac5192d282e990628f2c518828c2),(104,p 0x7df3d8b1ac5172d282e890628d2c518828c2),(104,p 0x7df358b18c5172d282a890628d2c518828c2),(313,p 0xf98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step4234 : Forces 16 158 11 [1,3,0,0,9,0,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10004 [(35,p 0x7cf6b0f9eb51b31282ea94629134618830c2),(346,p 0x7cf6b0f9eb51931282aa92628f34618830c2),(18,p 0x7cf6b0f9eb5192d282aa90628f34518828c2),(173,p 0x7cf6b0f9ab5192d282a990628d2c518828c2),(121,p 0x7cf6b0d98b51729282a890628d2c518828c2),(434,p 0x7cf6b0c98b51529282688e628b24418820c2)] ?_
  decide +kernel

theorem step9167 : Forces 16 158 12 [1,3,0,0,9,0,0,8,0,6,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step9168 : Forces 16 158 12 [1,3,11,0,9,0,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step9169 : Forces 16 158 12 [1,3,0,11,9,0,0,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 9996 [(52,p 0x1f7cf5a8c969417549314418834618830c2),(103,p 0x1f7cf5a8c969417549314398834618830c2),(52,p 0x1f7cf5a8c969415549314398834618830c2),(518,p 0x1f7cd5a8c9694154c8314398834518828c2),(104,p 0x1f6cc5a8b96941544831439882c518828c2),(52,p 0x1f6cc5a8b94941544831439882c518828c2),(103,p 0x1f64b5a8b94941544731431882c518828c2)] ?_
  decide +kernel

theorem step9170 : Forces 16 158 12 [1,3,0,0,9,11,0,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(66,p 0x1f7cf5a8c96941728e614729134618830c2),(618,p 0x1f7cf5a8c96941528e612728f34618830c2),(37,p 0x1f6cc5a8b96941524e610728f34618830c2),(9,p 0x1f6cc5a8b94941520e610728d2c518828c2),(57,p 0xdae5ad45494a088e730b1c318818c2),(309,p 0xdae5ad45494a088e73091c318818c2),(56,p 0x18c61525280e73891c318818c2)] ?_
  decide +kernel

theorem step14990 : Forces 16 158 13 [1,3,0,0,9,0,11,8,0,6,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14991 : Forces 16 158 13 [1,3,12,0,9,0,11,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14992 : Forces 16 158 13 [1,3,0,12,9,0,11,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0xfbe7ad464b4a05a4e54931441883c618830c2),(113,p 0xfbe7ad464b4a05a4e549314418834518828c2),(509,p 0xfbe6ad464b4a0524e4c8314398834518828c2),(169,p 0xfb662d45cb4a0524e4c831439882c518828c2),(170,p 0xfb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step14993 : Forces 16 158 13 [1,3,0,0,9,12,11,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(342,p 0xfbe7ad464b4a05a4e292614929134618830c2),(342,p 0xfbe7ad464b4a0524e292612928f34618830c2),(171,p 0x1f5cb5a8a94940b1c318818c2),(427,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step14994 : Forces 16 158 13 [1,3,0,0,9,0,11,8,12,6,0,0,10,5,2] [] Required := by
  refine priced 125 [(2,p 0xfbe7ad4396918b40b59ca94629134618830c2),(4,p 0x7df356a18b48b5a0990628f2c518828c2),(3,p 0x7db316a16b48b5a0890628d2c518828c2),(2,p 0x3ec98b50b5a488e628d2c418820c2),(8,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14995 : Forces 16 158 13 [1,3,0,0,9,0,11,8,0,6,12,0,10,5,2] [] Required := by
  refine priced 10003 [(489,p 0xf9ec58f628c96940b49ca92629134618830c2),(111,p 0xf9ec58f628c96940b49c990628f2c518828c2),(122,p 0xf9ec58e628b96940a49c890628d2c518828c2),(45,p 0xf9ac58c628b96940a49c88e628d2c518828c2),(544,p 0x631829290c63091c318818c2)] ?_
  decide +kernel

theorem step14996 : Forces 16 158 13 [1,3,0,0,9,0,11,8,0,6,0,12,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step9171 : Forces 16 158 12 [1,3,0,0,9,0,11,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step14990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14991⟩, step14992⟩, True.intro⟩, step14993⟩, True.intro⟩, True.intro⟩, step14994⟩, True.intro⟩, step14995⟩, step14996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9172 : Forces 16 158 12 [1,3,0,0,9,0,0,8,11,6,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step9173 : Forces 16 158 12 [1,3,0,0,9,0,0,8,0,6,11,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step9174 : Forces 16 158 12 [1,3,0,0,9,0,0,8,0,6,0,11,10,5,2] [] Required := by
  refine priced 10000 [(243,p 0xf9eb5192d282aa90629134618830c2),(278,p 0xf9cb51729282a890628f2c518828c2),(104,p 0xc98b515292826890628d2c518828c2),(1215,p 0xc96b51529282278c628b1c318818c2)] ?_
  decide +kernel

theorem step4235 : Forces 16 158 11 [1,3,0,0,9,0,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9168⟩, step9169⟩, True.intro⟩, step9170⟩, step9171⟩, True.intro⟩, step9172⟩, True.intro⟩, step9173⟩, step9174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1632 : Forces 16 158 10 [1,3,0,0,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4228⟩, step4229⟩, True.intro⟩, step4230⟩, step4231⟩, True.intro⟩, step4232⟩, True.intro⟩, step4233⟩, step4234⟩, step4235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4236 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282e51cc4cf34618830c2),(4,p 0xfbef9ab5192d282a49cc44f34518828c2),(4,p 0xfbec96b51729282641cc3cb24418820c2),(2,p 0x3ec96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9175 : Forces 16 158 12 [1,3,10,0,0,9,0,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941728e62678c41862083102),(4,p 0x7df7cd5a8c96941524e62278c41852082902),(4,p 0x7df64b5a8b94941320e61e58841842082102),(2,p 0x1f64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step9176 : Forces 16 158 12 [1,3,10,11,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(41,p 0x3efbe7ad464b4a0a94731120a40e51862883142),(555,p 0x3efbe6ad464b4a0a9473111ca40c51862883142),(298,p 0x7df64c5a8b94941320e61a2948),(55,p 0x7df64c5a8b94941120e61a2948),(108,p 0x7db64c5a8b94941120e61a2948),(27,p 0x7db64c5a8b9494111ce61a2948),(163,p 0x7db64b5a8a9294111ce61a2948),(216,p 0x7d95cb5a84a52447398294a)] ?_
  decide +kernel

theorem step9177 : Forces 16 158 12 [1,3,10,0,11,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3efbe7ad464b4a0a94730939478c41862083102),(111,p 0x3efb662d45ca4a0a90730839468a41852082902),(333,p 0x1f6572d6a2a4a504473982108),(111,p 0xd98c6094a439ce),(111,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step9178 : Forces 16 158 12 [1,3,10,0,0,9,11,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(414,p 0x3efbe7ad464c4a05a4e29262688e41862083102),(414,p 0x1f7d9316a2e525025271e58841842082102),(191,p 0x1f7d9316a2a525025271e58841842082102),(64,p 0xfb6c96b51529281a58841842082102),(63,p 0x3ecae5ad45494a06922106),(319,p 0x3ecae5ad425291a2108)] ?_
  decide +kernel

theorem step9179 : Forces 16 158 12 [1,3,10,0,0,9,0,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3efbe6ad4316918b41528e62678c41862083102),(527,p 0x1f7d9316a16b49320e61a58841842082102),(263,p 0xfb2b96b5111ce61a2108),(263,p 0x3ecae5ad41ce71a2108)] ?_
  decide +kernel

theorem step9180 : Forces 16 158 12 [1,3,10,0,0,9,0,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0x3ef9ec58f628c98941728e62278c41862083102),(172,p 0x7cc6304a521ce7162108),(345,p 0xd6b44a521ce7162108),(345,p 0x39ce)] ?_
  decide +kernel

theorem step9181 : Forces 16 158 12 [1,3,10,0,0,9,0,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3e7b587cf5a8c96941528e62678c41862083102),(555,p 0x3e7b5864c5a8b94941320e61e58841842082102)] ?_
  decide +kernel

theorem step9182 : Forces 16 158 12 [1,3,10,0,0,9,0,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step4237 : Forces 16 158 11 [1,3,10,0,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9176⟩, step9177⟩, True.intro⟩, step9178⟩, True.intro⟩, step9179⟩, True.intro⟩, step9180⟩, step9181⟩, step9182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4238 : Forces 16 158 11 [1,3,0,10,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x7df7cf5a8c96941728e622394834618830c2),(555,p 0x7df64b5a8b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step4239 : Forces 16 158 11 [1,3,0,0,10,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(58,p 0x7df7cf5a8c96941728e61472913c618830c2),(605,p 0x7df7cf5a8c96941528e612728f34618830c2),(57,p 0x7df7cd5a8c96941528e612728f34618830c2),(29,p 0x7df64b5a8a94941120e60e728d24418820c2),(260,p 0x3edae5ad454a4a088e73091c318818c2),(86,p 0xfb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step4240 : Forces 16 158 11 [1,3,0,0,0,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x7df7cf5a8c98940b49c524c4d134618830c2),(333,p 0x7df7cf5a8c96940b49c524c45134618830c2),(167,p 0x3efb262d45ca4a04a4e3cd24418820c2),(333,p 0x3efb262d454a4a04a4e3cb24418820c2),(333,p 0x1f6572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step4241 : Forces 16 158 11 [1,3,0,0,0,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(148,p 0x7df7cf5a86ad231682e51cc55134618830c2),(266,p 0x7df7cf5a862d231682e51cc4cf34618830c2),(59,p 0x7df7cf5a862d231682a51cc4cf34618830c2),(148,p 0x7df64c5a85ad22d682a49cc3cd2c418820c2),(89,p 0x3efb25ad42d692641cc3cd24418820c2),(237,p 0x3efb25ad42d692641cc34d24418820c2),(89,p 0x3efb25ad42d692641cc34b24418820c2),(266,p 0x1f64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step4242 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(317,p 0x7df3d8b1ec5192d282e51cc4cf34618830c2),(318,p 0x7df3d8b1ec5192d282e51cc44f34618830c2),(317,p 0x3ef98c59729282641cc3cb24418820c2),(159,p 0xf98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step4243 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x7cf6b0f9eb51931282a51cc4cf34618830c2),(555,p 0x7cf6b0c98b51529282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step9183 : Forces 16 158 12 [1,3,0,0,0,9,0,8,0,6,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9184 : Forces 16 158 12 [1,3,11,0,0,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step9185 : Forces 16 158 12 [1,3,0,11,0,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622394834618830c2),(555,p 0x1f64b5a8b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9186 : Forces 16 158 12 [1,3,0,0,11,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(66,p 0x1f7cf5a8c96941728e614729134618830c2),(618,p 0x1f7cf5a8c96941528e612728f34618830c2),(37,p 0x1f6cc5a8b96941524e610728f34618830c2),(9,p 0x1f6cc5a8b94941520e610728d2c518828c2),(57,p 0xdae5ad45494a088e730b1c318818c2),(309,p 0xdae5ad45494a088e73091c318818c2),(56,p 0x18c61525280e73891c318818c2)] ?_
  decide +kernel

theorem step9187 : Forces 16 158 12 [1,3,0,0,0,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 10004 [(139,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(278,p 0x1f7cf5a8c96940b49c524c45134618830c2),(139,p 0x1f7cf5a8c96940b49c524c44f34618830c2),(138,p 0xfb262d45ca4a04a4e3cb24418820c2),(139,p 0xfb25ad45ca4a04a4e3cb24418820c2),(139,p 0xfb25ad454a4a04a4e3cb24418820c2),(278,p 0x6d72d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step9188 : Forces 16 158 12 [1,3,0,0,0,9,0,8,11,6,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step9189 : Forces 16 158 12 [1,3,0,0,0,9,0,8,0,6,11,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step9190 : Forces 16 158 12 [1,3,0,0,0,9,0,8,0,6,0,11,10,5,2] [] Required := by
  refine priced 10001 [(231,p 0xf9eb5192d282a51cc4d134618830c2),(371,p 0xf9eb5192d282a49cc44d2c518828c2),(278,p 0xc96b51529282241cc3cd24418820c2),(139,p 0xc96b51529282241cc34b24418820c2),(324,p 0xb96b51529282241cc34b1c318818c2),(138,p 0xb96b51529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step4244 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9184⟩, step9185⟩, step9186⟩, True.intro⟩, step9187⟩, True.intro⟩, step9188⟩, True.intro⟩, step9189⟩, step9190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1633 : Forces 16 158 10 [1,3,0,0,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4237⟩, step4238⟩, step4239⟩, True.intro⟩, step4240⟩, True.intro⟩, step4241⟩, True.intro⟩, step4242⟩, step4243⟩, step4244⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
