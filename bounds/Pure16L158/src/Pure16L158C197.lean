import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4947 : Forces 16 158 11 [1,6,9,0,0,0,4,0,8,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41caa678c41862083102),(4,p 0xfbefb662925ca41c9a278c41852082902),(4,p 0xfbecae5a9254941c89e58841842082102),(2,p 0xfb2b94a5084206962108)] ?_
  decide +kernel

theorem step4948 : Forces 16 158 11 [1,6,9,10,0,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(654,p 0x7df7d931492a520e4cf1ca40e51852882942),(32,p 0x1f7d964c524a9483933c62902946),(360,p 0xfbecae5a9254941c89e2948),(588,p 0xfb2cae5a924c941c7962948),(131,p 0x195ca528398c)] ?_
  decide +kernel

theorem step10322 : Forces 16 158 12 [1,6,9,0,10,0,4,0,8,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10323 : Forces 16 158 12 [1,6,9,11,10,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10324 : Forces 16 158 12 [1,6,9,0,10,11,4,0,8,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step10325 : Forces 16 158 12 [1,6,9,0,10,0,4,11,8,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16523 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16524 : Forces 16 158 13 [1,6,9,12,10,0,4,0,8,11,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step16525 : Forces 16 158 13 [1,6,9,0,10,12,4,0,8,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step16526 : Forces 16 158 13 [1,6,9,0,10,0,4,12,8,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step16527 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,11,12,0,0,3,2] [] Required := by
  refine priced 4999 [(11,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(67,p 0x1f7cf62c7b143d892e5a0e54931478e41872083902),(11,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(334,p 0x1f7cf62c631431892e520e4c831478a41852082902),(223,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16528 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,11,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16529 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,11,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10326 : Forces 16 158 12 [1,6,9,0,10,0,4,0,8,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16524⟩, True.intro⟩, step16525⟩, True.intro⟩, step16526⟩, True.intro⟩, True.intro⟩, step16527⟩, step16528⟩, step16529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16530 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,0,11,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16531 : Forces 16 158 13 [1,6,9,12,10,0,4,0,8,0,11,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16532 : Forces 16 158 13 [1,6,9,0,10,12,4,0,8,0,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step16533 : Forces 16 158 13 [1,6,9,0,10,0,4,12,8,0,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step16534 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,12,11,0,0,3,2] [] Required := by
  refine priced 4999 [(11,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(67,p 0x1f7cf62c7b143d892e5a0e54931478e41872083902),(11,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(334,p 0x1f7cf62c631431892e520e4c831478a41852082902),(223,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16535 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,0,11,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16536 : Forces 16 158 13 [1,6,9,0,10,0,4,0,8,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10327 : Forces 16 158 12 [1,6,9,0,10,0,4,0,8,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step16530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16531⟩, True.intro⟩, step16532⟩, True.intro⟩, step16533⟩, True.intro⟩, step16534⟩, True.intro⟩, step16535⟩, step16536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10328 : Forces 16 158 12 [1,6,9,0,10,0,4,0,8,0,0,11,0,3,2] [] Required := by
  refine priced 10004 [(159,p 0x3e7b587df3d4932620e5ca31488e41872083902),(198,p 0x3e7b587d931492a520e4c831478c41852082902),(437,p 0x3e7b587d931492a520e4c831468a41852082902),(79,p 0x3e7b586592d492a4a0e44731458a41842082102),(238,p 0xf9ed6195ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10329 : Forces 16 158 12 [1,6,9,0,10,0,4,0,8,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4949 : Forces 16 158 11 [1,6,9,0,10,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10323⟩, True.intro⟩, step10324⟩, True.intro⟩, step10325⟩, True.intro⟩, step10326⟩, step10327⟩, step10328⟩, step10329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4950 : Forces 16 158 11 [1,6,9,0,0,10,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(169,p 0x7df7df3d4932620e2d062a88e41872083902),(170,p 0x7df7df3949325a0e2d062688e41872083902),(847,p 0x7df6572d49264a0e21061e58841842082102),(170,p 0xb5ac294a)] ?_
  decide +kernel

theorem step4951 : Forces 16 158 11 [1,6,9,0,0,0,4,10,8,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(37,p 0x7df7db314918a40b51cbaa99041872083902),(299,p 0x7df7db314916a40b51caa678c41852082902),(75,p 0x7df7db314916a40a51c9a278c41852082902),(38,p 0x7df7d9314916a40a51c9a278c41852082902),(299,p 0x7df7d9314916a40a51c9a268a41852082902),(373,p 0x3efb2b96a48a52089e58841842082102),(206,p 0x7d95ca5286962108)] ?_
  decide +kernel

theorem step4952 : Forces 16 158 11 [1,6,9,0,0,0,4,0,8,10,0,0,0,3,2] [] Required := by
  refine priced 1000004 [(8889,p 0x7df7cf5a87ad264c41cbaa88e41872083902),(26667,p 0x7df7cf5a87ad25cb41caa678e41872083902),(57777,p 0x7df64c5a85ad254a41c89e58a41842082102),(8889,p 0x7df64b5a85ad254941c79e58a41842082102),(22222,p 0x3ecae5ad444841c7962108)] ?_
  decide +kernel

theorem step10330 : Forces 16 158 12 [1,6,9,0,0,0,4,0,8,0,10,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step10331 : Forces 16 158 12 [1,6,9,11,0,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine priced 10001 [(783,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(142,p 0x7df318b2e5a9254941c89e2948),(143,p 0x7db318b2e5a924c941c79a2948),(71,p 0x1f318c2e5a924c941c79a2948),(142,p 0x7cc630b96a49321071e294a),(36,p 0x7cc630529421081a294a)] ?_
  decide +kernel

theorem step16537 : Forces 16 158 13 [1,6,9,0,11,0,4,0,8,0,10,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16538 : Forces 16 158 13 [1,6,9,12,11,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16539 : Forces 16 158 13 [1,6,9,0,11,12,4,0,8,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step16540 : Forces 16 158 13 [1,6,9,0,11,0,4,12,8,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step16541 : Forces 16 158 13 [1,6,9,0,11,0,4,0,8,12,10,0,0,3,2] [] Required := by
  refine priced 4999 [(11,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(67,p 0x1f7cf62c7b143d892e5a0e54931478e41872083902),(11,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(334,p 0x1f7cf62c631431892e520e4c831478a41852082902),(223,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16542 : Forces 16 158 13 [1,6,9,0,11,0,4,0,8,0,10,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16543 : Forces 16 158 13 [1,6,9,0,11,0,4,0,8,0,10,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10332 : Forces 16 158 12 [1,6,9,0,11,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16538⟩, True.intro⟩, step16539⟩, True.intro⟩, step16540⟩, True.intro⟩, step16541⟩, True.intro⟩, step16542⟩, step16543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10333 : Forces 16 158 12 [1,6,9,0,0,11,4,0,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step10334 : Forces 16 158 12 [1,6,9,0,0,0,4,11,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step10335 : Forces 16 158 12 [1,6,9,0,0,0,4,0,8,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(78,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(155,p 0x3ef9ec58f6286b125cb41caa678e41872083902),(542,p 0x3ef9ec58d62863125cb41c9a278a41852082902),(155,p 0xf98c61121071e5922106),(155,p 0x3e631821081e5922106),(155,p 0xf98c6084207962108)] ?_
  decide +kernel

theorem step10336 : Forces 16 158 12 [1,6,9,0,0,0,4,0,8,0,10,11,0,3,2] [] Required := by
  refine priced 9999 [(40,p 0x3e7b583dab3e7a9264c41cbaa88e41872083902),(723,p 0x3e7b583dab3662925ca41c9a278c41852082902),(60,p 0x3e7b583dab36629254a41c9a258a41842082102),(101,p 0x3e7b583dab32629254a41c9a258a41842082102),(60,p 0x3e7b583dab32629254a41c99e58841842082102),(20,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step10337 : Forces 16 158 12 [1,6,9,0,0,0,4,0,8,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4953 : Forces 16 158 11 [1,6,9,0,0,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step10330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10331⟩, step10332⟩, step10333⟩, True.intro⟩, step10334⟩, True.intro⟩, step10335⟩, True.intro⟩, step10336⟩, step10337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4954 : Forces 16 158 11 [1,6,9,0,0,0,4,0,8,0,0,10,0,3,2] [] Required := by
  refine priced 10005 [(147,p 0x7cf6b0fbe7a9264c41cbaa88e41872083902),(14,p 0x7cf6b0fbe7a9264c41caa678a41852082902),(388,p 0x7cf6b0fb2629254a41c9a278a41852082902),(67,p 0x7cf6b0cb25a9254a41c89e58a41842082102),(107,p 0x7cf6b0cb25a9254941c89e58841842082102),(401,p 0x7cf6b0cb25a924c941c89e58841842082102),(108,p 0x7cf6b0cae5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step4955 : Forces 16 158 11 [1,6,9,0,0,0,4,0,8,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1890 : Forces 16 158 10 [1,6,9,0,0,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4948⟩, step4949⟩, step4950⟩, True.intro⟩, step4951⟩, True.intro⟩, step4952⟩, step4953⟩, step4954⟩, step4955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1891 : Forces 16 158 10 [1,6,0,9,0,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 1000005 [(8439,p 0xfbefbe7a9264b41cba641483c718838c2),(8439,p 0xfbefbe7a925cb41cba641483c718838c2),(25316,p 0xfbefb262925ca41c99e39482c518828c2),(29536,p 0xfbefb25a925ca41c99e39482c518828c2),(37975,p 0xfbecae5a9254941c89e314824418820c2),(4219,p 0xfb6cae5a924c941c79a294824418820c2),(8439,p 0xd6b45294)] ?_
  decide +kernel

theorem step4956 : Forces 16 158 11 [1,6,0,0,9,0,4,0,8,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10338 : Forces 16 158 12 [1,6,10,0,9,0,4,0,8,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10339 : Forces 16 158 12 [1,6,10,11,9,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10340 : Forces 16 158 12 [1,6,10,0,9,11,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 9995 [(506,p 0x3efbef9aa4972d0714830a41488e41872083902),(253,p 0x7df6572949264a0e2106162106),(507,p 0xfb2baa529244841c2108),(126,p 0xfb2b94a5084202108)] ?_
  decide +kernel

theorem step10341 : Forces 16 158 12 [1,6,10,0,9,0,4,11,8,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x3efbec98a48b520528e4c931468a41852082902),(278,p 0x3efb2b96a48a520528e44831468a41852082902),(278,p 0x7d95d529491a318a)] ?_
  decide +kernel

theorem step16544 : Forces 16 158 13 [1,6,10,0,9,0,4,0,8,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16545 : Forces 16 158 13 [1,6,10,12,9,0,4,0,8,11,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step16546 : Forces 16 158 13 [1,6,10,0,9,12,4,0,8,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step16547 : Forces 16 158 13 [1,6,10,0,9,0,4,12,8,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step16548 : Forces 16 158 13 [1,6,10,0,9,0,4,0,8,11,12,0,0,3,2] [] Required := by
  refine priced 4999 [(11,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(67,p 0x1f7cf62c7b143d892e5a0e54931478e41872083902),(11,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(334,p 0x1f7cf62c631431892e520e4c831478a41852082902),(223,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16549 : Forces 16 158 13 [1,6,10,0,9,0,4,0,8,11,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16550 : Forces 16 158 13 [1,6,10,0,9,0,4,0,8,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10342 : Forces 16 158 12 [1,6,10,0,9,0,4,0,8,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16545⟩, True.intro⟩, step16546⟩, True.intro⟩, step16547⟩, True.intro⟩, True.intro⟩, step16548⟩, step16549⟩, step16550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10343 : Forces 16 158 12 [1,6,10,0,9,0,4,0,8,0,11,0,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0x3ef9ec59f3d492e5a0e54931478e41872083902),(787,p 0x3ef9ec59931492e520e4c831478a41852082902),(337,p 0xf98c617294922420e3c63142108)] ?_
  decide +kernel

theorem step10344 : Forces 16 158 12 [1,6,10,0,9,0,4,0,8,0,0,11,0,3,2] [] Required := by
  refine priced 10004 [(159,p 0x3e7b587df3d4932620e5ca31488e41872083902),(198,p 0x3e7b587d931492a520e4c831478c41852082902),(437,p 0x3e7b587d931492a520e4c831468a41852082902),(79,p 0x3e7b586592d492a4a0e44731458a41842082102),(238,p 0xf9ed6195ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10345 : Forces 16 158 12 [1,6,10,0,9,0,4,0,8,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4957 : Forces 16 158 11 [1,6,10,0,9,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10339⟩, True.intro⟩, step10340⟩, True.intro⟩, step10341⟩, True.intro⟩, step10342⟩, step10343⟩, step10344⟩, step10345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4958 : Forces 16 158 11 [1,6,0,10,9,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(49,p 0x7df7db31492e5a0e54931441883c718838c2),(62,p 0x7df7db31492e5a0e4c8314398834518828c2),(673,p 0x7df7db31492e520e4c8314398834518828c2),(48,p 0x7df7d92d492e520e4c8314398834518828c2),(63,p 0x7df6572d492e520e4c8314398834518828c2),(7,p 0x7df6572d492a520e44731431882c518828c2),(117,p 0x3efb2b96a495250722398a24418820c2),(7,p 0x3ecaeb96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step4959 : Forces 16 158 11 [1,6,0,0,9,10,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(74,p 0x7df7df3d492e5a0e29061482933c718838c2),(519,p 0x7df7df31492e5a0e290612828f34618830c2),(74,p 0x7df7d92d492a520e250612828f34518828c2),(222,p 0x3efb2b94a493250710830d24318818c2),(222,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step4960 : Forces 16 158 11 [1,6,0,0,9,0,4,10,8,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(377,p 0x7df7db314916a40b51ca92628f34518828c2),(378,p 0x7df7d9314916a40a51c990628f2c518828c2),(377,p 0x3efb2b96a48a52088e628b24418820c2),(189,p 0x1f657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step10346 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,10,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step10347 : Forces 16 158 12 [1,6,11,0,9,0,4,0,8,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step10348 : Forces 16 158 12 [1,6,0,11,9,0,4,0,8,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(67,p 0x3efbe6ad431692e5a0e54931441883c718838c2),(48,p 0x3efbe6ad431692e5a0e4c8314398834518828c2),(697,p 0x3efbe6ad431692e520e4c8314398834518828c2),(48,p 0x3efb25ad42d692e520e4c831439882c518828c2),(28,p 0x3efb25ad42d692e520e44731439882c518828c2),(115,p 0x1f7d92d6a16b495250722398a24418820c2),(29,p 0x1f7592d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step10349 : Forces 16 158 12 [1,6,0,0,9,11,4,0,8,10,0,0,0,3,2] [] Required := by
  refine priced 10005 [(46,p 0x3efbe7ad43d692e5a0e29061482933c718838c2),(502,p 0x3efbe7ad431692e5a0e290612828f34618830c2),(183,p 0x3efbe62d431692a520e290612828f34518828c2),(91,p 0x7df5cb5a8992838b24318818c2),(365,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step10350 : Forces 16 158 12 [1,6,0,0,9,0,4,11,8,10,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad4316916b40b59ca92628f34618830c2),(4,p 0x1f7df356a18b48b5a0990628f34518828c2),(4,p 0xfbec96b50b5a488e628b24418820c2),(2,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step10351 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,10,11,0,0,3,2] [] Required := by
  refine priced 294 [(1,p 0x3ef9ec58f6287b1264c41cb9462933c718838c2),(4,p 0x3ef9ec58f6287b1264c41cb9462913c718838c2),(1,p 0x3ef9ec58f62863125cb41cb9462913c718838c2),(7,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(4,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(7,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10352 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,10,0,11,0,3,2] [] Required := by
  refine priced 9996 [(139,p 0x3e7b587cf5a87ad264c41ca9462913c718838c2),(76,p 0x3e7b587cf5a872d25cb41ca92628f34518828c2),(558,p 0x3e7b587cc5a862d254a41c990628f2c518828c2),(203,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(101,p 0x1f3dac325ad44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step16551 : Forces 16 158 13 [1,6,0,0,9,0,4,0,8,10,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16552 : Forces 16 158 13 [1,6,12,0,9,0,4,0,8,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step16553 : Forces 16 158 13 [1,6,0,12,9,0,4,0,8,10,0,0,11,3,2] [] Required := by
  refine priced 10005 [(51,p 0xfbe7ad431692e5a0e54a31441883c718838c2),(757,p 0xfbe6ad431692e520e4c8314398834518828c2),(152,p 0xfb25ad42d692e520e44831439882c518828c2),(50,p 0x7d92d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step16554 : Forces 16 158 13 [1,6,0,0,9,12,4,0,8,10,0,0,11,3,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step16555 : Forces 16 158 13 [1,6,0,0,9,0,4,12,8,10,0,0,11,3,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step16556 : Forces 16 158 13 [1,6,0,0,9,0,4,0,8,10,12,0,11,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16557 : Forces 16 158 13 [1,6,0,0,9,0,4,0,8,10,0,12,11,3,2] [] Required := by
  refine priced 10000 [(750,p 0x7cd5a862d25ca41c990628f34518828c2),(167,p 0x64b5a85ad254941c88e628b24418820c2),(83,p 0x325ad44c941c78e628b24318818c2),(250,p 0x325ad44c941c78e628b1c318818c2),(83,p 0x5ad644841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10353 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16552⟩, step16553⟩, True.intro⟩, step16554⟩, True.intro⟩, step16555⟩, True.intro⟩, True.intro⟩, step16556⟩, step16557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4961 : Forces 16 158 11 [1,6,0,0,9,0,4,0,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10347⟩, step10348⟩, True.intro⟩, step10349⟩, True.intro⟩, step10350⟩, True.intro⟩, True.intro⟩, step10351⟩, step10352⟩, step10353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4962 : Forces 16 158 11 [1,6,0,0,9,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine priced 9994 [(120,p 0x7df3d8b3e7a9264b41cb9462913c718838c2),(362,p 0x7df3d8b3662925cb41c992628f34518828c2),(361,p 0x7df3d8b3662925ca41c990628f34518828c2),(964,p 0xd6b418c6)] ?_
  decide +kernel

theorem step4963 : Forces 16 158 11 [1,6,0,0,9,0,4,0,8,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(21,p 0x7cf6b0fbe7a9264c41cb9462913c718838c2),(30,p 0x7cf6b0fbe6a925cb41ca9462913c718838c2),(165,p 0x7cf6b0fb662925ca41ca92628f34518828c2),(431,p 0x7cf6b0fb662925ca41c990628f34518828c2),(165,p 0x7cf6b0fb262925ca41c990628f2c518828c2),(308,p 0x7cf6b0cae52924c941c78e628b24318818c2),(545,p 0xa52818c6)] ?_
  decide +kernel

theorem step10354 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,0,0,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10355 : Forces 16 158 12 [1,6,11,0,9,0,4,0,8,0,0,0,10,3,2] [] Required := by
  refine priced 10001 [(698,p 0x1f7d92d492a520e4c831478a41852082902),(232,p 0x1f6572d492a4a0e44731458a41842082102),(465,p 0x7d95cb524992838f1cc5162106),(233,p 0x195d5294922420e3c63142108),(1395,p 0x2e5294)] ?_
  decide +kernel

theorem step10356 : Forces 16 158 12 [1,6,0,11,9,0,4,0,8,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1f7db31492e520e4c8314398834518828c2),(167,p 0x1f6572d492e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step10357 : Forces 16 158 12 [1,6,0,0,9,11,4,0,8,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 12 15 15 ?_
  decide +kernel

theorem step10358 : Forces 16 158 12 [1,6,0,0,9,0,4,11,8,0,0,0,10,3,2] [] Required := by
  refine collision 6 8 12 15 15 ?_
  decide +kernel

theorem step16558 : Forces 16 158 13 [1,6,0,0,9,0,4,0,8,11,0,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16559 : Forces 16 158 13 [1,6,12,0,9,0,4,0,8,11,0,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step16560 : Forces 16 158 13 [1,6,0,12,9,0,4,0,8,11,0,0,10,3,2] [] Required := by
  refine priced 10005 [(51,p 0xfbe7ad431692e5a0e54a31441883c718838c2),(757,p 0xfbe6ad431692e520e4c8314398834518828c2),(152,p 0xfb25ad42d692e520e44831439882c518828c2),(50,p 0x7d92d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step16561 : Forces 16 158 13 [1,6,0,0,9,12,4,0,8,11,0,0,10,3,2] [] Required := by
  refine priced 10001 [(323,p 0xfbe7ad435692e5a0e29061282913c618830c2),(322,p 0xfbe72d42d692a520e250610828f2c518828c2),(645,p 0x1b5cb5a8990838b1c318818c2),(323,p 0x1b5cb5a8890838b1c318818c2)] ?_
  decide +kernel

theorem step16562 : Forces 16 158 13 [1,6,0,0,9,0,4,12,8,11,0,0,10,3,2] [] Required := by
  refine priced 17 [(1,p 0xfbe72d4316916b40b59ca92628f34518828c2),(1,p 0x3ec96b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step16563 : Forces 16 158 13 [1,6,0,0,9,0,4,0,8,11,12,0,10,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16564 : Forces 16 158 13 [1,6,0,0,9,0,4,0,8,11,0,12,10,3,2] [] Required := by
  refine priced 10000 [(750,p 0x7cd5a862d25ca41c990628f34518828c2),(167,p 0x64b5a85ad254941c88e628b24418820c2),(83,p 0x325ad44c941c78e628b24318818c2),(250,p 0x325ad44c941c78e628b1c318818c2),(83,p 0x5ad644841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10359 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16559⟩, step16560⟩, True.intro⟩, step16561⟩, True.intro⟩, step16562⟩, True.intro⟩, True.intro⟩, step16563⟩, step16564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10360 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,0,11,0,10,3,2] [] Required := by
  refine priced 10007 [(100,p 0x1f3d8b3e7a925cb41ca9462913c718838c2),(621,p 0x1f3d8b3262925ca41c990628f2c518828c2),(150,p 0x1f3d8b325a9254a41c990628f2c518828c2),(124,p 0x1f318b2e5a924c941c78e628b24318818c2),(224,p 0x318c2e529244841c78c62891c318818c2),(398,p 0xa52818c6)] ?_
  decide +kernel

theorem step10361 : Forces 16 158 12 [1,6,0,0,9,0,4,0,8,0,0,11,10,3,2] [] Required := by
  refine priced 10000 [(727,p 0xfb662925ca41c990628f34518828c2),(364,p 0xcae5a9254941c88e628b24418820c2),(182,p 0xcae52924c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step4964 : Forces 16 158 11 [1,6,0,0,9,0,4,0,8,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step10354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10355⟩, step10356⟩, True.intro⟩, step10357⟩, True.intro⟩, step10358⟩, True.intro⟩, step10359⟩, step10360⟩, step10361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1892 : Forces 16 158 10 [1,6,0,0,9,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4957⟩, step4958⟩, True.intro⟩, step4959⟩, True.intro⟩, step4960⟩, True.intro⟩, step4961⟩, step4962⟩, step4963⟩, step4964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1893 : Forces 16 158 10 [1,6,0,0,0,9,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10006 [(132,p 0xfbefbe7a9264c41c5a0c5513c718838c2),(205,p 0xfbefbe72925cb41c5a0c4d13c718838c2),(84,p 0xfbefb262925ca41c4a0c44f34518828c2),(36,p 0xfbefb25a9254a41c4a0c3cf2c418820c2),(577,p 0xfbecae5a924c941c420c3cb24418820c2),(72,p 0xfbecae5a924c941c420c3c924318818c2),(36,p 0xfbacae5a924c941c420c3c91c318818c2)] ?_
  decide +kernel

theorem step1894 : Forces 16 158 10 [1,6,0,0,0,0,4,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xfbefb262922d4816a39344f2c518828c2),(666,p 0x7df6572d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step1895 : Forces 16 158 10 [1,6,0,0,0,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 9997 [(127,p 0xfbef9eb50f5a4c9683975513c718838c2),(189,p 0xfbef9eb50f5a4c9683955513c718838c2),(127,p 0xfbef9ab50c5a4b96839344f2c518828c2),(63,p 0xfbec96b50b5a4a9483913cb2c418820c2),(64,p 0xfbec96b50b5a4a92838f3cb2c418820c2),(506,p 0xfbec96b50b5a4a92838f3cb24418820c2),(63,p 0x7d95cb5a8890838f2c91c318818c2)] ?_
  decide +kernel

theorem step4965 : Forces 16 158 11 [1,6,0,0,0,0,4,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10362 : Forces 16 158 12 [1,6,10,0,0,0,4,0,8,0,9,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step10363 : Forces 16 158 12 [1,6,10,11,0,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x3ef9ec59931492e520e4cf1ca40c51852882942),(370,p 0x7df318b2e5a9254941c89e2948),(370,p 0x7d9318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step10364 : Forces 16 158 12 [1,6,10,0,11,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0x3ef9ec59f3d492e5a0e54931478e41872083902),(787,p 0x3ef9ec59931492e520e4c831478a41852082902),(337,p 0xf98c617294922420e3c63142108)] ?_
  decide +kernel

theorem step10365 : Forces 16 158 12 [1,6,10,0,0,11,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 9997 [(184,p 0x3ef9ec59f3d49325a0e2d062688e41872083902),(92,p 0x3ef9ec59f39492e5a0e2d062688e41872083902),(277,p 0x3ef9ec59931492e520e25062278a41852082902),(461,p 0x3ef98c5972d49264a0e21061e58841842082102),(184,p 0x1f64c62cb94a49321071a2108),(46,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step10366 : Forces 16 158 12 [1,6,10,0,0,0,4,11,8,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3ef9ec599314916a40b51c9a278c41852082902),(476,p 0x3ef9ec5992d4916a40a51c9a268a41852082902),(477,p 0xfb263165ca5247962108),(476,p 0x318c)] ?_
  decide +kernel

theorem step10367 : Forces 16 158 12 [1,6,10,0,0,0,4,0,8,11,9,0,0,3,2] [] Required := by
  refine priced 10003 [(78,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(155,p 0x3ef9ec58f6286b125cb41caa678e41872083902),(542,p 0x3ef9ec58d62863125cb41c9a278a41852082902),(155,p 0xf98c61121071e5922106),(155,p 0x3e631821081e5922106),(155,p 0xf98c6084207962108)] ?_
  decide +kernel

theorem step10368 : Forces 16 158 12 [1,6,10,0,0,0,4,0,8,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(40,p 0x3e7b583dab3e7a9264c41cbaa88e41872083902),(723,p 0x3e7b583dab3662925ca41c9a278c41852082902),(60,p 0x3e7b583dab36629254a41c9a258a41842082102),(101,p 0x3e7b583dab32629254a41c9a258a41842082102),(60,p 0x3e7b583dab32629254a41c99e58841842082102),(20,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step10369 : Forces 16 158 12 [1,6,10,0,0,0,4,0,8,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4966 : Forces 16 158 11 [1,6,10,0,0,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step10362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10363⟩, step10364⟩, step10365⟩, True.intro⟩, step10366⟩, True.intro⟩, step10367⟩, True.intro⟩, step10368⟩, step10369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4967 : Forces 16 158 11 [1,6,0,10,0,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x7df3d8b3e7a925cb41cba641483c718838c2),(71,p 0x7df3d8b3262925cb41c9a239482c518828c2),(143,p 0x7df3d8b3262925cb41c99e39482c518828c2),(71,p 0x7df3d8b325a925cb41c99e39482c518828c2),(260,p 0x7df3d8b325a9254a41c99e39482c518828c2),(285,p 0x7df318b2e5a9254941c89e294824418820c2),(47,p 0x7cc630b94a49121071e294a24318818c2)] ?_
  decide +kernel

theorem step4968 : Forces 16 158 11 [1,6,0,0,10,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 9994 [(120,p 0x7df3d8b3e7a9264b41cb9462913c718838c2),(362,p 0x7df3d8b3662925cb41c992628f34518828c2),(361,p 0x7df3d8b3662925ca41c990628f34518828c2),(964,p 0xd6b418c6)] ?_
  decide +kernel

theorem step4969 : Forces 16 158 11 [1,6,0,0,0,10,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(277,p 0x7df3d8b3e7a9264b41c5a0c4d13c718838c2),(138,p 0x7df3d8b3e6a925cb41c5a0c4d13c718838c2),(208,p 0x7df358b2e5a924c941c4a0c3cb24418820c2),(104,p 0x7df318b2e5a924c941c4a0c3cb24418820c2),(207,p 0x7df318b2e5a924c941c420c3cb24418820c2),(104,p 0x7df318b2e5a924c941c420c3cb24318818c2),(35,p 0x3e6318294a22420e2c91c318818c2)] ?_
  decide +kernel

theorem step4970 : Forces 16 158 11 [1,6,0,0,0,0,4,10,8,0,9,0,0,3,2] [] Required := by
  refine priced 164 [(1,p 0x7df3d8b3e6292314818a39755344718838c2),(4,p 0x7df3d8b3662922d4816a3954cf34518828c2),(3,p 0x7df3d8b3662922d4814a39344f34518828c2),(4,p 0x7df3d8b3262922d4814a39344d2c518828c2),(6,p 0x3ef98c5972d4914a4113cb24418820c2),(2,p 0x1f318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step4971 : Forces 16 158 11 [1,6,0,0,0,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x7df3d8b1ec50f624c9683974d13c718838c2),(1,p 0x7df3d8b1cc50c624b96839544f34518828c2),(1,p 0x7df3d8b18c50c624b9683933cf2c518828c2),(1,p 0x7cc630890838f2c924318818c2),(1,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4972 : Forces 16 158 11 [1,6,0,0,0,0,4,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 10003 [(52,p 0x7cf6b07b567cf524d9883995d33c718838c2),(729,p 0x7cf6b07b566cc524b94839344f34518828c2),(209,p 0x7cf6b07b5664c524a9283933cb24418820c2),(52,p 0x421034529418c6),(208,p 0x631818c6)] ?_
  decide +kernel

theorem step10370 : Forces 16 158 12 [1,6,0,0,0,0,4,0,8,0,9,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10371 : Forces 16 158 12 [1,6,11,0,0,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1f318b2e5a924c941c79e58841842082102),(833,p 0x318c2e529244841c7962108),(833,p 0xc630529444841c7962108)] ?_
  decide +kernel

theorem step10372 : Forces 16 158 12 [1,6,0,11,0,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x1f3d8b3662925cb41c9a2394834518828c2),(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0x14a50731818c6)] ?_
  decide +kernel

theorem step10373 : Forces 16 158 12 [1,6,0,0,11,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(112,p 0x1f3d8b3e7a925cb41ca92628f3c718838c2),(787,p 0x1f3d8b3262925ca41c990628f2c518828c2),(337,p 0x318c2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10374 : Forces 16 158 12 [1,6,0,0,0,11,4,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 12 15 15 ?_
  decide +kernel

theorem step10375 : Forces 16 158 12 [1,6,0,0,0,0,4,11,8,0,9,0,10,3,2] [] Required := by
  refine collision 6 8 12 15 15 ?_
  decide +kernel

theorem step10376 : Forces 16 158 12 [1,6,0,0,0,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine priced 9999 [(147,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(637,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(49,p 0xc630990838f2c91c318818c2),(442,p 0x318c10840f2c91c318818c2),(49,p 0x10840d2c91c318818c2),(441,p 0x1a59218c6)] ?_
  decide +kernel

theorem step10377 : Forces 16 158 12 [1,6,0,0,0,0,4,0,8,0,9,11,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4973 : Forces 16 158 11 [1,6,0,0,0,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step10370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10371⟩, step10372⟩, step10373⟩, step10374⟩, True.intro⟩, step10375⟩, True.intro⟩, step10376⟩, True.intro⟩, step10377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1896 : Forces 16 158 10 [1,6,0,0,0,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step4965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4966⟩, step4967⟩, step4968⟩, step4969⟩, True.intro⟩, step4970⟩, True.intro⟩, step4971⟩, True.intro⟩, step4972⟩, step4973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1897 : Forces 16 158 10 [1,6,0,0,0,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(138,p 0xf9ed61f7cf524c98839554f3c718838c2),(563,p 0xf9ed61f64c524a94839344f2c518828c2),(424,p 0xf9ed61964b524a9283913cb24418820c2),(43,p 0xf9ed6195ca524990838f3c91c318818c2),(53,p 0x35ad2e529421081e294a1c318818c2),(10,p 0x1ad697294a1e294a1c318818c2)] ?_
  decide +kernel

end Pure16L158
