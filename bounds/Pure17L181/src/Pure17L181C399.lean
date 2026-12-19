import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20464 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,0,9,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36629264b41ca92628f34618830c2),(4,p 0x21861418b3662925cb41ca90628f34618830c2),(12,p 0x21861398b3662925ca41c990628f34518828c2),(8,p 0x2185b318b325a9254941c88e628b24418820c2),(4,p 0x216d9318b2e529244841c78c62891c318818c2),(2,p 0x216cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step39883 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,0,9,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step39884 : Forces 17 181 13 [1,3,11,12,8,0,6,0,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step39885 : Forces 17 181 13 [1,3,11,0,8,12,6,0,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(312,p 0x86185062cd9aa4992d0716830a41488e41872083902),(1,p 0x86185062cd9aa4972d0716830a41488e41872083902),(312,p 0x86185062cd98a4972d0714830941478c41862083102),(625,p 0x85b318c14a5084202108),(625,p 0x74d6b45294)] ?_
  decide +kernel

theorem step39886 : Forces 17 181 13 [1,3,11,0,8,0,6,12,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86184e62cc98a48b5205a8e4c931478a41852082902)] ?_
  decide +kernel

theorem step62395 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,12,9,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step62396 : Forces 17 181 14 [1,3,11,13,8,0,6,0,10,12,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62397 : Forces 17 181 14 [1,3,11,0,8,13,6,0,10,12,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62398 : Forces 17 181 14 [1,3,11,0,8,0,6,13,10,12,9,0,0,0,5,2] [] Required := by
  refine priced 4998 [(78,p 0x430c28316418a1ac48c620630e5c931478e41872083902),(78,p 0x21861418b1cc50d624631054931478e41872083902),(391,p 0x8616cd62c631444731458a41842082102),(156,p 0x10b6c98c5873182108)] ?_
  decide +kernel

theorem step62399 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,12,9,13,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step125178 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,12,9,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125179 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,12,9,0,13,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step125180 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,12,9,0,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step125181 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,12,9,0,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step125182 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,12,9,16,13,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125183 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,12,9,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step99353 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,12,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step125178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125179⟩, True.intro⟩, step125180⟩, True.intro⟩, step125181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125182⟩, True.intro⟩, step125183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79183 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,12,9,0,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step99353
  decide +kernel

theorem step62400 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,12,9,0,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step79183
  decide +kernel

theorem step125184 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,12,9,0,0,13,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step125185 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,12,9,0,0,13,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step125186 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,12,9,0,0,13,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step125187 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,12,9,0,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step153234 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,12,9,16,0,13,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step153235 : Forces 17 181 18 [1,3,11,17,8,0,6,0,10,12,9,16,0,13,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step153236 : Forces 17 181 18 [1,3,11,0,8,17,6,0,10,12,9,16,0,13,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step153237 : Forces 17 181 18 [1,3,11,0,8,0,6,17,10,12,9,16,0,13,5,2] [] Required := by
  refine priced 9998 [(476,p 0x10a0d60d6ac6b544c831468a41852082902),(476,p 0x84e6b06b5644731458a41852082902),(1905,p 0x1ad6873182108)] ?_
  decide +kernel

theorem step153238 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,12,9,16,17,13,5,2] [] Required := by
  refine collision 9 12 12 16 37 ?_
  decide +kernel

theorem step125188 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,12,9,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step153234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153235⟩, True.intro⟩, step153236⟩, True.intro⟩, step153237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153239 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,12,9,0,16,13,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153240 : Forces 17 181 18 [1,3,11,17,8,0,6,0,10,12,9,0,16,13,5,2] [] Required := by
  refine collision 2 5 12 16 36 ?_
  decide +kernel

theorem step153241 : Forces 17 181 18 [1,3,11,0,8,17,6,0,10,12,9,0,16,13,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step153242 : Forces 17 181 18 [1,3,11,0,8,0,6,17,10,12,9,0,16,13,5,2] [] Required := by
  refine priced 10000 [(588,p 0x109ac58d62863124c831468a41852082902),(588,p 0x6cc62c631444731458841842082102),(589,p 0xd98c58f1cc5162106)] ?_
  decide +kernel

theorem step153243 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,12,9,17,16,13,5,2] [] Required := by
  refine priced 10000 [(323,p 0x325a0e54931478e41872083902),(483,p 0x2e5a0e4c831478a41852082902),(162,p 0x8420318c)] ?_
  decide +kernel

theorem step125189 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,12,9,0,16,13,5,2] [] Required := by
  refine splitGap ?_ step153239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153240⟩, True.intro⟩, step153241⟩, True.intro⟩, step153242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99354 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,12,9,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step125184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125185⟩, True.intro⟩, step125186⟩, True.intro⟩, step125187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125188⟩, step125189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79184 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,12,9,0,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step99354
  decide +kernel

theorem step62401 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,12,9,0,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step79184
  decide +kernel

theorem step39887 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,12,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step62395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62396⟩, True.intro⟩, step62397⟩, True.intro⟩, step62398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62399⟩, step62400⟩, step62401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62402 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,12,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step62403 : Forces 17 181 14 [1,3,11,13,8,0,6,0,10,0,9,12,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step62404 : Forces 17 181 14 [1,3,11,0,8,13,6,0,10,0,9,12,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step62405 : Forces 17 181 14 [1,3,11,0,8,0,6,13,10,0,9,12,0,0,5,2] [] Required := by
  refine priced 10000 [(106,p 0x430a0d6106acd9aa48c520628e54931488e41872083902),(320,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(106,p 0x430a0d60e6acd98a48b5205a8e4c831478c41852082902),(213,p 0x430a0d60e6acc98a48b5205a8e4c831468a41852082902),(106,p 0x430a0d60e6acc98a48b520528e4c831468a41852082902),(638,p 0x739c)] ?_
  decide +kernel

theorem step62406 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,13,9,12,0,0,5,2] [] Required := by
  refine priced 10000 [(155,p 0x430a0d6106ac83543da936620e5ca31488e41872083902),(52,p 0x430a0d6106ac83543da936620e5ca31478e41872083902),(156,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(155,p 0x218506b0735635aa2e520e4c831478c41852082902),(259,p 0x10c2735835ab2e520e44731468a41852082902),(1088,p 0x739c)] ?_
  decide +kernel

theorem step62407 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,12,13,0,5,2] [] Required := by
  refine priced 10004 [(52,p 0x42839a41cc20e59d3549325a0e54931478e41862083102),(210,p 0x42839a41cc20e59b3549325a0e54931478c41862083102),(262,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(52,p 0x42839a41cc20e59b31492e520e4c931478c41862083102),(52,p 0x42839a41cc20e59b31492e520e4c831478c41852082902),(157,p 0x42839a41cc20e59b31492e520e4c831468a41852082902),(53,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step125190 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,0,9,12,0,13,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step125191 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,0,9,12,0,13,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835839ab3662925ca41c99062873103186),(1,p 0x84d6b0c96a495250722398a)] ?_
  decide +kernel

theorem step125192 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,0,9,12,0,13,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106acd98a4972d0714830941478e41872083902),(3,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step125193 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,0,9,12,0,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c5205a8e4c931478c41862083102)] ?_
  decide +kernel

theorem step153244 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,16,9,12,0,13,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step153245 : Forces 17 181 18 [1,3,11,17,8,0,6,0,10,16,9,12,0,13,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step153246 : Forces 17 181 18 [1,3,11,0,8,17,6,0,10,16,9,12,0,13,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step176835 : Forces 17 181 20 [1,3,11,0,8,0,6,17,10,16,9,12,0,13,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step176836 : Forces 17 181 20 [1,3,11,19,8,0,6,17,10,16,9,12,0,13,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step176837 : Forces 17 181 20 [1,3,11,0,8,19,6,17,10,16,9,12,0,13,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step176838 : Forces 17 181 20 [1,3,11,0,8,0,6,17,10,16,9,12,19,13,5,2] [] Required := by
  refine collision 9 12 12 15 37 ?_
  decide +kernel

theorem step171342 : Forces 17 181 19 [1,3,11,0,8,0,6,17,10,16,9,12,0,13,5,2] [] Required := by
  refine splitGap ?_ step176835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176836⟩, True.intro⟩, step176837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153247 : Forces 17 181 18 [1,3,11,0,8,0,6,17,10,16,9,12,0,13,5,2] [] Required := by
  refine advance 13 15 ?_ step171342
  decide +kernel

theorem step153248 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,16,9,12,17,13,5,2] [] Required := by
  refine collision 9 12 12 16 37 ?_
  decide +kernel

theorem step125194 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,16,9,12,0,13,5,2] [] Required := by
  refine splitGap ?_ step153244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153245⟩, True.intro⟩, step153246⟩, True.intro⟩, step153247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125195 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,0,9,12,16,13,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step99355 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,0,9,12,0,13,5,2] [] Required := by
  refine splitGap ?_ step125190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125191⟩, True.intro⟩, step125192⟩, True.intro⟩, step125193⟩, True.intro⟩, step125194⟩, True.intro⟩, True.intro⟩, step125195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79185 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,0,9,12,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step99355
  decide +kernel

theorem step62408 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,12,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step79185
  decide +kernel

theorem step39888 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,0,9,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step62402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62403⟩, True.intro⟩, step62404⟩, True.intro⟩, step62405⟩, True.intro⟩, step62406⟩, True.intro⟩, True.intro⟩, step62407⟩, step62408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62409 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step62410 : Forces 17 181 14 [1,3,11,13,8,0,6,0,10,0,9,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step62411 : Forces 17 181 14 [1,3,11,0,8,13,6,0,10,0,9,0,12,0,5,2] [] Required := by
  refine priced 10000 [(233,p 0x42839a85062cd9aa4992d0714830a41478e41872083902),(116,p 0x42839a85062cd9aa4972d0714830a41478e41872083902),(232,p 0x42839a85062cd98a4972d0714830941478c41862083102),(466,p 0x42839a6cc62cb96a4932507162106),(232,p 0xe7385294)] ?_
  decide +kernel

theorem step62412 : Forces 17 181 14 [1,3,11,0,8,0,6,13,10,0,9,0,12,0,5,2] [] Required := by
  refine priced 10001 [(126,p 0x42839a85062cd9aa48c5205a8e54931478c41862083102),(62,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(126,p 0x42839a85062cd98a48c5205a8e4c931478a41852082902),(188,p 0x42839a84e62cc96a48b5205a8e4c931478a41852082902),(126,p 0x42839a84e62cc96a48b5205a8e4c931468a41852082902),(355,p 0x42839a7cd62cc96a48b520528e4c831468a41852082902),(84,p 0x20e719318b2e52923c63142108)] ?_
  decide +kernel

theorem step125196 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,13,9,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125197 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,13,9,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step125198 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,13,9,0,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step125199 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,13,9,0,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step125200 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,13,9,16,12,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125201 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,13,9,0,12,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step99356 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,13,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step125196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125197⟩, True.intro⟩, step125198⟩, True.intro⟩, step125199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125200⟩, True.intro⟩, step125201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79186 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,13,9,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step99356
  decide +kernel

theorem step62413 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,13,9,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step79186
  decide +kernel

theorem step62414 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,13,12,0,5,2] [] Required := by
  refine priced 10004 [(52,p 0x42839a41cc20e59d3549325a0e54931478e41862083102),(210,p 0x42839a41cc20e59b3549325a0e54931478c41862083102),(262,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(52,p 0x42839a41cc20e59b31492e520e4c931478c41862083102),(52,p 0x42839a41cc20e59b31492e520e4c831478c41852082902),(157,p 0x42839a41cc20e59b31492e520e4c831468a41852082902),(53,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step62415 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,0,12,13,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0c59b31492e520e4c831478c41852082902),(384,p 0xd9ac5972d49264a0e3c731458a41842082102),(1154,p 0x3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step39889 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,0,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step62409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62410⟩, True.intro⟩, step62411⟩, True.intro⟩, step62412⟩, True.intro⟩, step62413⟩, True.intro⟩, step62414⟩, True.intro⟩, step62415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62416 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,0,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step62417 : Forces 17 181 14 [1,3,11,13,8,0,6,0,10,0,9,0,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step62418 : Forces 17 181 14 [1,3,11,0,8,13,6,0,10,0,9,0,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step62419 : Forces 17 181 14 [1,3,11,0,8,0,6,13,10,0,9,0,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step125202 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,13,9,0,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step125203 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,13,9,0,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c4992d072a498a1cc40c61863083182),(4,p 0x10c28316358a18c4972d072a418a1cc40c61863083182),(12,p 0x4309cc58d62863125ca41c99062873103186),(8,p 0x85b318b18c515250722398a),(4,p 0x36c98c59121071e318a),(2,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step125204 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,13,9,0,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step125205 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,13,9,0,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step171343 : Forces 17 181 19 [1,3,11,0,8,0,6,0,10,13,9,16,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step171344 : Forces 17 181 19 [1,3,11,18,8,0,6,0,10,13,9,16,0,12,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step171345 : Forces 17 181 19 [1,3,11,0,8,18,6,0,10,13,9,16,0,12,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step171346 : Forces 17 181 19 [1,3,11,0,8,0,6,18,10,13,9,16,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step177745 : Forces 17 181 21 [1,3,11,0,8,0,6,0,10,13,9,16,18,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step177746 : Forces 17 181 21 [1,3,11,20,8,0,6,0,10,13,9,16,18,12,5,2] [] Required := by
  refine collision 0 4 12 15 35 ?_
  decide +kernel

theorem step177747 : Forces 17 181 21 [1,3,11,0,8,20,6,0,10,13,9,16,18,12,5,2] [] Required := by
  refine collision 4 7 11 13 34 ?_
  decide +kernel

theorem step177748 : Forces 17 181 21 [1,3,11,0,8,0,6,20,10,13,9,16,18,12,5,2] [] Required := by
  refine collision 7 9 12 14 30 ?_
  decide +kernel

theorem step176839 : Forces 17 181 20 [1,3,11,0,8,0,6,0,10,13,9,16,18,12,5,2] [] Required := by
  refine splitGap ?_ step177745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177746⟩, True.intro⟩, step177747⟩, True.intro⟩, step177748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171347 : Forces 17 181 19 [1,3,11,0,8,0,6,0,10,13,9,16,18,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176839
  decide +kernel

theorem step153249 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,13,9,16,0,12,5,2] [] Required := by
  refine splitGap ?_ step171343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171344⟩, True.intro⟩, step171345⟩, True.intro⟩, step171346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125206 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,13,9,16,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step153249
  decide +kernel

theorem step171348 : Forces 17 181 19 [1,3,11,0,8,0,6,0,10,13,9,0,16,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step171349 : Forces 17 181 19 [1,3,11,18,8,0,6,0,10,13,9,0,16,12,5,2] [] Required := by
  refine collision 0 4 12 15 33 ?_
  decide +kernel

theorem step171350 : Forces 17 181 19 [1,3,11,0,8,18,6,0,10,13,9,0,16,12,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step171351 : Forces 17 181 19 [1,3,11,0,8,0,6,18,10,13,9,0,16,12,5,2] [] Required := by
  refine collision 7 9 12 14 28 ?_
  decide +kernel

theorem step177749 : Forces 17 181 21 [1,3,11,0,8,0,6,0,10,13,9,18,16,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step177750 : Forces 17 181 21 [1,3,11,20,8,0,6,0,10,13,9,18,16,12,5,2] [] Required := by
  refine collision 0 4 12 16 35 ?_
  decide +kernel

theorem step177751 : Forces 17 181 21 [1,3,11,0,8,20,6,0,10,13,9,18,16,12,5,2] [] Required := by
  refine collision 4 6 12 14 28 ?_
  decide +kernel

theorem step177752 : Forces 17 181 21 [1,3,11,0,8,0,6,20,10,13,9,18,16,12,5,2] [] Required := by
  refine collision 7 10 10 13 43 ?_
  decide +kernel

theorem step176840 : Forces 17 181 20 [1,3,11,0,8,0,6,0,10,13,9,18,16,12,5,2] [] Required := by
  refine splitGap ?_ step177749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177750⟩, True.intro⟩, step177751⟩, True.intro⟩, step177752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171352 : Forces 17 181 19 [1,3,11,0,8,0,6,0,10,13,9,18,16,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176840
  decide +kernel

theorem step153250 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,13,9,0,16,12,5,2] [] Required := by
  refine splitGap ?_ step171348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171349⟩, True.intro⟩, step171350⟩, True.intro⟩, step171351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125207 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,13,9,0,16,12,5,2] [] Required := by
  refine advance 13 15 ?_ step153250
  decide +kernel

theorem step99357 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,13,9,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step125202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125203⟩, True.intro⟩, step125204⟩, True.intro⟩, step125205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125206⟩, step125207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79187 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,13,9,0,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step99357
  decide +kernel

theorem step62420 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,13,9,0,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step79187
  decide +kernel

theorem step125208 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,0,9,13,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step125209 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,0,9,13,0,12,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835839ab3662925ca41c99062873103186),(1,p 0x84d6b0c96a495250722398a)] ?_
  decide +kernel

theorem step125210 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,0,9,13,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step125211 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,0,9,13,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step171353 : Forces 17 181 19 [1,3,11,0,8,0,6,0,10,16,9,13,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step171354 : Forces 17 181 19 [1,3,11,18,8,0,6,0,10,16,9,13,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step171355 : Forces 17 181 19 [1,3,11,0,8,18,6,0,10,16,9,13,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step177753 : Forces 17 181 21 [1,3,11,0,8,0,6,18,10,16,9,13,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step177754 : Forces 17 181 21 [1,3,11,20,8,0,6,18,10,16,9,13,0,12,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step177755 : Forces 17 181 21 [1,3,11,0,8,20,6,18,10,16,9,13,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step177756 : Forces 17 181 21 [1,3,11,0,8,0,6,18,10,16,9,13,20,12,5,2] [] Required := by
  refine collision 6 10 11 15 50 ?_
  decide +kernel

theorem step176841 : Forces 17 181 20 [1,3,11,0,8,0,6,18,10,16,9,13,0,12,5,2] [] Required := by
  refine splitGap ?_ step177753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177754⟩, True.intro⟩, step177755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171356 : Forces 17 181 19 [1,3,11,0,8,0,6,18,10,16,9,13,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176841
  decide +kernel

theorem step171357 : Forces 17 181 19 [1,3,11,0,8,0,6,0,10,16,9,13,18,12,5,2] [] Required := by
  refine collision 8 11 12 15 35 ?_
  decide +kernel

theorem step153251 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,16,9,13,0,12,5,2] [] Required := by
  refine splitGap ?_ step171353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171354⟩, True.intro⟩, step171355⟩, True.intro⟩, step171356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125212 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,16,9,13,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step153251
  decide +kernel

theorem step125213 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,0,9,13,16,12,5,2] [] Required := by
  refine priced 9997 [(278,p 0x1b31492e5a0e4c931478e41862083102),(555,p 0x1b31492e5a0e4c931478c41852082902)] ?_
  decide +kernel

theorem step99358 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,0,9,13,0,12,5,2] [] Required := by
  refine splitGap ?_ step125208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125209⟩, True.intro⟩, step125210⟩, True.intro⟩, step125211⟩, True.intro⟩, step125212⟩, True.intro⟩, True.intro⟩, step125213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79188 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,0,9,13,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step99358
  decide +kernel

theorem step62421 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,13,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step79188
  decide +kernel

theorem step62422 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,0,9,0,13,12,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0c59b31492e520e4c831478c41852082902),(384,p 0xd9ac5972d49264a0e3c731458a41842082102),(1154,p 0x3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step39890 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,0,9,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step62416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62417⟩, True.intro⟩, step62418⟩, True.intro⟩, step62419⟩, True.intro⟩, step62420⟩, True.intro⟩, step62421⟩, step62422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20465 : Forces 17 181 12 [1,3,11,0,8,0,6,0,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39884⟩, True.intro⟩, step39885⟩, True.intro⟩, step39886⟩, True.intro⟩, step39887⟩, True.intro⟩, step39888⟩, step39889⟩, step39890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20466 : Forces 17 181 12 [1,3,0,11,8,0,6,0,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x10c30a0c59b3149325a0e549314398834618830c2),(3,p 0x10c309cc59b31492e520e4c8314398834518828c2),(1,p 0x10c2d98c5992d492a520e44731439882c518828c2),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step20467 : Forces 17 181 12 [1,3,0,0,8,11,6,0,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(84,p 0x10c30a0c59b3549325a0e2d061482913c718838c2),(126,p 0x10c30a0c59b3149325a0e290612828f34618830c2),(84,p 0x10c30a0c59b31492e5a0e290612828f34618830c2),(419,p 0x10c30a0c59b31492e5a0e290610828f34618830c2),(42,p 0x42eb263165ca52489083891c318818c2),(209,p 0x10ba63185ca52489083891c318818c2),(42,p 0x10b663185ca52489083891c318818c2),(105,p 0x10b66318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20468 : Forces 17 181 12 [1,3,0,0,8,0,6,11,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x10c30a0c59b314918a40b51ca92628f34618830c2),(445,p 0x10c309ac5992d4916a40b51c990628d2c518828c2),(222,p 0x10b66318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step39891 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,11,9,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62423 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,11,9,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step62424 : Forces 17 181 14 [1,3,12,13,8,0,6,0,10,11,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step62425 : Forces 17 181 14 [1,3,12,0,8,13,6,0,10,11,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step62426 : Forces 17 181 14 [1,3,12,0,8,0,6,13,10,11,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step62427 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,11,9,13,0,0,5,2] [] Required := by
  refine priced 10000 [(155,p 0x430a0d6106ac83543da936620e5ca31488e41872083902),(52,p 0x430a0d6106ac83543da936620e5ca31478e41872083902),(156,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(155,p 0x218506b0735635aa2e520e4c831478c41852082902),(259,p 0x10c2735835ab2e520e44731468a41852082902),(1088,p 0x739c)] ?_
  decide +kernel

theorem step79189 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,11,9,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step79190 : Forces 17 181 15 [1,3,12,14,8,0,6,0,10,11,9,0,13,0,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step79191 : Forces 17 181 15 [1,3,12,0,8,14,6,0,10,11,9,0,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step79192 : Forces 17 181 15 [1,3,12,0,8,0,6,14,10,11,9,0,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step79193 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,11,9,14,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step79194 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,11,9,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step62428 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,11,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step79189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79190⟩, True.intro⟩, step79191⟩, True.intro⟩, step79192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79193⟩, True.intro⟩, step79194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62429 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,11,9,0,0,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step39892 : Forces 17 181 13 [1,3,12,0,8,0,6,0,10,11,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step62423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62424⟩, True.intro⟩, step62425⟩, True.intro⟩, step62426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62427⟩, step62428⟩, step62429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39893 : Forces 17 181 13 [1,3,0,12,8,0,6,0,10,11,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step39894 : Forces 17 181 13 [1,3,0,0,8,12,6,0,10,11,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step39895 : Forces 17 181 13 [1,3,0,0,8,0,6,12,10,11,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c48c620a92628f34618830c2),(4,p 0x21861418b1ac50c624a90628f34618830c2),(12,p 0x21861398b1ac50c624990628f34518828c2),(8,p 0x10c2d98c58c62888e628b24418820c2),(4,p 0x85b64c62c78c62891c318818c2),(2,p 0x85b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step39896 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,11,9,12,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step39897 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,11,9,0,12,0,5,2] [] Required := by
  refine priced 10001 [(253,p 0x8507350a0c590628731264b41cb9462913c718838c2),(253,p 0x85073509cc58d62863125cb41c990628f2c518828c2),(127,p 0x85073509ac58d62863125cb41c990628f2c518828c2),(380,p 0x2141cd3663164c941c78e628b24418820c2)] ?_
  decide +kernel

theorem step62430 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,11,9,0,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62431 : Forces 17 181 14 [1,3,13,0,8,0,6,0,10,11,9,0,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step62432 : Forces 17 181 14 [1,3,0,13,8,0,6,0,10,11,9,0,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step62433 : Forces 17 181 14 [1,3,0,0,8,13,6,0,10,11,9,0,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step62434 : Forces 17 181 14 [1,3,0,0,8,0,6,13,10,11,9,0,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step62435 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,11,9,13,0,12,5,2] [] Required := by
  refine priced 10000 [(270,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(135,p 0x10a0d60e6ac6b545ca41c990628f2c518828c2),(406,p 0x8506b06b565ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step62436 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,11,9,0,13,12,5,2] [] Required := by
  refine collision 8 11 12 15 30 ?_
  decide +kernel

theorem step39898 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,11,9,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step62430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62431⟩, step62432⟩, True.intro⟩, step62433⟩, True.intro⟩, step62434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62435⟩, step62436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20469 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,11,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39892⟩, step39893⟩, True.intro⟩, step39894⟩, True.intro⟩, step39895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39896⟩, step39897⟩, step39898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20470 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,0,9,11,0,0,5,2] [] Required := by
  refine priced 9999 [(289,p 0x10c2835841ab3a6a9264c41ca92628f3c718838c2),(108,p 0x10c2835841ab36629264b41ca92628f34618830c2),(36,p 0x10c2835841ab3662925cb41c990628f2c518828c2),(145,p 0x10c2835839ab3662925cb41c990628f2c518828c2),(36,p 0x10c2835839ab3662925ca41c990628f2c518828c2),(180,p 0x10c2835839ab3262925ca41c990628f2c518828c2),(794,p 0xe73818c6)] ?_
  decide +kernel

theorem step20471 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,0,9,0,11,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x10a0e6a1418b366a925cb41ca92628f3c618830c2),(357,p 0x10a0e6a1398b3662925cb41c990628f2c518828c2),(179,p 0x10a0e69b318b2e5a924c941c78e628b24418820c2),(178,p 0x10a0e69b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step39899 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,0,9,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step39900 : Forces 17 181 13 [1,3,12,0,8,0,6,0,10,0,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step39901 : Forces 17 181 13 [1,3,0,12,8,0,6,0,10,0,9,0,0,11,5,2] [] Required := by
  refine priced 10001 [(55,p 0x430a0c59d354932620e5c931449883c718838c2),(125,p 0x4309cc59b31492e5a0e4c8314398834518828c2),(555,p 0x4309cc59b31492e520e4c8314398834518828c2),(125,p 0x42f9ac59931492e520e4c831439882c518828c2),(139,p 0x42d98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step39902 : Forces 17 181 13 [1,3,0,0,8,12,6,0,10,0,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step39903 : Forces 17 181 13 [1,3,0,0,8,0,6,12,10,0,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step62437 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,12,9,0,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62438 : Forces 17 181 14 [1,3,13,0,8,0,6,0,10,12,9,0,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step62439 : Forces 17 181 14 [1,3,0,13,8,0,6,0,10,12,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62440 : Forces 17 181 14 [1,3,0,0,8,13,6,0,10,12,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62441 : Forces 17 181 14 [1,3,0,0,8,0,6,13,10,12,9,0,0,11,5,2] [] Required := by
  refine priced 10003 [(135,p 0x2185062c8314358918c40c61cb9262913c718838c2),(62,p 0x2185062c7b14358918c40c61ca92628f3c718838c2),(37,p 0x861418b1ac50c624992628f3c518828c2),(160,p 0x8613d8b1ac50c624990628f34518828c2),(258,p 0x861358b18c50c624990628f2c518828c2),(61,p 0x42d9ac58c62888e628b2c418820c2),(62,p 0x42d98c58c62888e628b2c418820c2),(172,p 0x42d98c58c62888e628b24418820c2),(62,p 0x216cc62c78e628b24418820c2),(24,p 0x6d9318b0e63091c318818c2),(123,p 0x6cc630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step62442 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,12,9,13,0,11,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step62443 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,12,9,0,13,11,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step39904 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,12,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step62437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62438⟩, step62439⟩, True.intro⟩, step62440⟩, True.intro⟩, step62441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62442⟩, step62443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62444 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,0,9,12,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step62445 : Forces 17 181 14 [1,3,13,0,8,0,6,0,10,0,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step62446 : Forces 17 181 14 [1,3,0,13,8,0,6,0,10,0,9,12,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step62447 : Forces 17 181 14 [1,3,0,0,8,13,6,0,10,0,9,12,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step62448 : Forces 17 181 14 [1,3,0,0,8,0,6,13,10,0,9,12,0,11,5,2] [] Required := by
  refine priced 10001 [(411,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(29,p 0x2141ac20d59b314918a40b51c990628f34518828c2),(117,p 0x2141ac1cd59b314918a40b51c990628f34518828c2),(30,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(58,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(29,p 0x2141ac1cd59b314916a40a51c990628f2c518828c2),(118,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(29,p 0x2141ac1ad599314916a40a51c990628b2c518828c2),(381,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step62449 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,13,9,12,0,11,5,2] [] Required := by
  refine priced 10004 [(385,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(384,p 0x84f6b06b565ca41c88e628d2c518828c2)] ?_
  decide +kernel

theorem step62450 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,0,9,12,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step39905 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,0,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step62444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62445⟩, step62446⟩, True.intro⟩, step62447⟩, True.intro⟩, step62448⟩, True.intro⟩, step62449⟩, True.intro⟩, True.intro⟩, step62450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39906 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,0,9,0,12,11,5,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(715,p 0x1b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step20472 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,0,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step39899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39900⟩, step39901⟩, True.intro⟩, step39902⟩, True.intro⟩, step39903⟩, True.intro⟩, step39904⟩, True.intro⟩, step39905⟩, step39906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8508 : Forces 17 181 11 [1,3,0,0,8,0,6,0,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20465⟩, step20466⟩, True.intro⟩, step20467⟩, True.intro⟩, step20468⟩, True.intro⟩, step20469⟩, True.intro⟩, step20470⟩, step20471⟩, step20472⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
