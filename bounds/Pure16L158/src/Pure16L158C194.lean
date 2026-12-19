import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4884 : Forces 16 158 11 [1,6,8,0,9,0,4,0,0,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbecae5a0e54931478c41862083102),(4,p 0xfbefb6cae520e4c831478c41852082902),(4,p 0xfbecaebaa4a0e44731458841842082102),(2,p 0xfb2baa99084063182108)] ?_
  decide +kernel

theorem step4885 : Forces 16 158 11 [1,6,8,10,9,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x7df7df6572d072a498a1cc40c61863083182),(4,p 0x1f7df6d95ca41c99062873103186),(4,p 0x7df6575d5250722398a),(2,p 0x7d95d54c8420318c)] ?_
  decide +kernel

theorem step4886 : Forces 16 158 11 [1,6,8,0,9,10,4,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step4887 : Forces 16 158 11 [1,6,8,0,9,0,4,10,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step10194 : Forces 16 158 12 [1,6,8,0,9,0,4,0,10,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10195 : Forces 16 158 12 [1,6,8,11,9,0,4,0,10,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10196 : Forces 16 158 12 [1,6,8,0,9,11,4,0,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10197 : Forces 16 158 12 [1,6,8,0,9,0,4,11,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16383 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16384 : Forces 16 158 13 [1,6,8,12,9,0,4,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step16385 : Forces 16 158 13 [1,6,8,0,9,12,4,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step16386 : Forces 16 158 13 [1,6,8,0,9,0,4,12,10,11,0,0,0,3,2] [] Required := by
  refine priced 10004 [(267,p 0x1f7df3d6a18b48b5a05ace54931478e41862083102),(400,p 0xfbef9ab50c5a45ad04c831478a41852082902),(133,p 0x7df64b5a85ad244731458a41842082102),(267,p 0x7df64b5a85ad244731458841842082102),(133,p 0x3ecae5ad43c63142108)] ?_
  decide +kernel

theorem step19608 : Forces 16 158 14 [1,6,8,0,9,0,4,0,10,11,12,0,0,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step19609 : Forces 16 158 14 [1,6,8,13,9,0,4,0,10,11,12,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step19610 : Forces 16 158 14 [1,6,8,0,9,13,4,0,10,11,12,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0xfbe7b163d8a18c4972d0714830941478c41862083102),(370,p 0xf98c6084202108)] ?_
  decide +kernel

theorem step19611 : Forces 16 158 14 [1,6,8,0,9,0,4,13,10,11,12,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step19612 : Forces 16 158 14 [1,6,8,0,9,0,4,0,10,11,12,13,0,3,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step19613 : Forces 16 158 14 [1,6,8,0,9,0,4,0,10,11,12,0,13,3,2] [] Required := by
  refine priced 8 [(1,p 0x1f318b264a0e3c731458a41842082102),(2,p 0xc63089083873182108)] ?_
  decide +kernel

theorem step16387 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,11,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step19608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19609⟩, True.intro⟩, step19610⟩, True.intro⟩, step19611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19612⟩, step19613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16388 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,11,0,12,0,3,2] [] Required := by
  refine priced 10003 [(159,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(106,p 0x1f3dac3e7ad431692e5a0e54931478c41852082902),(423,p 0x1f3dac3e62d431692a520e4c831478a41852082902),(211,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(212,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16389 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10198 : Forces 16 158 12 [1,6,8,0,9,0,4,0,10,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16384⟩, True.intro⟩, step16385⟩, True.intro⟩, step16386⟩, True.intro⟩, True.intro⟩, step16387⟩, step16388⟩, step16389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16390 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,0,11,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16391 : Forces 16 158 13 [1,6,8,12,9,0,4,0,10,0,11,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16392 : Forces 16 158 13 [1,6,8,0,9,12,4,0,10,0,11,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x1f7cf62ce98a497290712830941478c41862083102),(715,p 0x7d9318b2e52924c841c2108)] ?_
  decide +kernel

theorem step16393 : Forces 16 158 13 [1,6,8,0,9,0,4,12,10,0,11,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7cf62cd98a48b5205a8e4c931478c41862083102),(488,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(244,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(244,p 0x7cc6305a943c63142108),(243,p 0xd6b4318c)] ?_
  decide +kernel

theorem step19614 : Forces 16 158 14 [1,6,8,0,9,0,4,0,10,12,11,0,0,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step19615 : Forces 16 158 14 [1,6,8,13,9,0,4,0,10,12,11,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step19616 : Forces 16 158 14 [1,6,8,0,9,13,4,0,10,12,11,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step19617 : Forces 16 158 14 [1,6,8,0,9,0,4,13,10,12,11,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step19618 : Forces 16 158 14 [1,6,8,0,9,0,4,0,10,12,11,13,0,3,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step19619 : Forces 16 158 14 [1,6,8,0,9,0,4,0,10,12,11,0,13,3,2] [] Required := by
  refine priced 9998 [(833,p 0x7cf62c6b1431892e520e4c831478c41852082902),(834,p 0xc63089083873182108)] ?_
  decide +kernel

theorem step16394 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step19614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19615⟩, True.intro⟩, step19616⟩, True.intro⟩, step19617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19618⟩, step19619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16395 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,0,11,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16396 : Forces 16 158 13 [1,6,8,0,9,0,4,0,10,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10199 : Forces 16 158 12 [1,6,8,0,9,0,4,0,10,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step16390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16391⟩, True.intro⟩, step16392⟩, True.intro⟩, step16393⟩, True.intro⟩, step16394⟩, True.intro⟩, step16395⟩, step16396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10200 : Forces 16 158 12 [1,6,8,0,9,0,4,0,10,0,0,11,0,3,2] [] Required := by
  refine priced 10002 [(143,p 0x3e7b587df31492e5a0e54a31478e41872083902),(857,p 0x3e7b587d931492a520e4c831468a41852082902),(286,p 0xe6b4b94a508420398c)] ?_
  decide +kernel

theorem step10201 : Forces 16 158 12 [1,6,8,0,9,0,4,0,10,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4888 : Forces 16 158 11 [1,6,8,0,9,0,4,0,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10195⟩, True.intro⟩, step10196⟩, True.intro⟩, step10197⟩, True.intro⟩, step10198⟩, step10199⟩, step10200⟩, step10201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10202 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,10,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10203 : Forces 16 158 12 [1,6,8,11,9,0,4,0,0,10,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10204 : Forces 16 158 12 [1,6,8,0,9,11,4,0,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10205 : Forces 16 158 12 [1,6,8,0,9,0,4,11,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16397 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,10,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16398 : Forces 16 158 13 [1,6,8,12,9,0,4,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step16399 : Forces 16 158 13 [1,6,8,0,9,12,4,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step16400 : Forces 16 158 13 [1,6,8,0,9,0,4,12,11,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(267,p 0x1f7df3d6a18b48b5a05ace54931478e41862083102),(400,p 0xfbef9ab50c5a45ad04c831478a41852082902),(133,p 0x7df64b5a85ad244731458a41842082102),(267,p 0x7df64b5a85ad244731458841842082102),(133,p 0x3ecae5ad43c63142108)] ?_
  decide +kernel

theorem step16401 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,10,12,0,0,3,2] [] Required := by
  refine priced 10002 [(296,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(445,p 0x1f7cf62c731431892e5a0e4c831478c41852082902),(74,p 0xfbe6316318a2a520e44731458a41852082902),(370,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16402 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,10,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16403 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,10,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10206 : Forces 16 158 12 [1,6,8,0,9,0,4,0,11,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16398⟩, True.intro⟩, step16399⟩, True.intro⟩, step16400⟩, True.intro⟩, True.intro⟩, step16401⟩, step16402⟩, step16403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10207 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,10,11,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10208 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,10,0,11,0,3,2] [] Required := by
  refine priced 9999 [(51,p 0x3e7b587cf5a8fb2620e54a31488e41872083902),(205,p 0x3e7b587cf5a8cae5a0e54931478e41852082902),(513,p 0x3e7b587cc5a8caa520e4c831478a41852082902),(103,p 0x3e7b587cc5a8caa520e4c831468a41852082902),(102,p 0xf9ed6192d6a2a99283911cc5162106),(103,p 0xf9ed6192d6a2a992838f1cc5162106)] ?_
  decide +kernel

theorem step10209 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4889 : Forces 16 158 11 [1,6,8,0,9,0,4,0,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10203⟩, True.intro⟩, step10204⟩, True.intro⟩, step10205⟩, step10206⟩, True.intro⟩, step10207⟩, step10208⟩, step10209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10210 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,0,10,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ecae5a0e54931478c41862083102),(4,p 0x7df3d8b36cae520e4c831478c41852082902),(4,p 0x7df318b2ebaa4a0e44731458841842082102),(2,p 0x1f318c2a99084063182108)] ?_
  decide +kernel

theorem step10211 : Forces 16 158 12 [1,6,8,11,9,0,4,0,0,0,10,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f6572d072a498a1cc40c61863083182),(4,p 0xfbe7b166d95ca41c99062873103186),(4,p 0x3ef98c5975d5250722398a),(2,p 0xf98c6154c8420318c)] ?_
  decide +kernel

theorem step10212 : Forces 16 158 12 [1,6,8,0,9,11,4,0,0,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10213 : Forces 16 158 12 [1,6,8,0,9,0,4,11,0,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16404 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,0,10,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16405 : Forces 16 158 13 [1,6,8,12,9,0,4,0,11,0,10,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16406 : Forces 16 158 13 [1,6,8,0,9,12,4,0,11,0,10,0,0,3,2] [] Required := by
  refine priced 99 [(1,p 0x1f7cf62cf9aa4972d0714830941478e41862083102),(2,p 0x1f7cf62cd98a4972d0712830941478c41862083102),(5,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0x7d9318b2e52924c841c2108),(4,p 0x6b5a)] ?_
  decide +kernel

theorem step16407 : Forces 16 158 13 [1,6,8,0,9,0,4,12,11,0,10,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7cf62cd98a48b5205a8e4c931478c41862083102),(488,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(244,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(244,p 0x7cc6305a943c63142108),(243,p 0xd6b4318c)] ?_
  decide +kernel

theorem step16408 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,12,10,0,0,3,2] [] Required := by
  refine priced 10002 [(296,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(445,p 0x1f7cf62c731431892e5a0e4c831478c41852082902),(74,p 0xfbe6316318a2a520e44731458a41852082902),(370,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16409 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,0,10,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16410 : Forces 16 158 13 [1,6,8,0,9,0,4,0,11,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10214 : Forces 16 158 12 [1,6,8,0,9,0,4,0,11,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16405⟩, True.intro⟩, step16406⟩, True.intro⟩, step16407⟩, True.intro⟩, step16408⟩, True.intro⟩, step16409⟩, step16410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10215 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10216 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,0,10,11,0,3,2] [] Required := by
  refine priced 10003 [(55,p 0x3e7b583dab3efb2620e5ca31488e41872083902),(792,p 0x3e7b583dab36cae520e4c831478c41852082902),(109,p 0xf9ed60d6accaea9283911cc5162106),(28,p 0x1f3dac2eaa64a0e3c73142108),(27,p 0xf9ad61755325071e398a),(109,p 0x735a55344841c398c)] ?_
  decide +kernel

theorem step10217 : Forces 16 158 12 [1,6,8,0,9,0,4,0,0,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4890 : Forces 16 158 11 [1,6,8,0,9,0,4,0,0,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step10210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10211⟩, True.intro⟩, step10212⟩, True.intro⟩, step10213⟩, step10214⟩, step10215⟩, True.intro⟩, step10216⟩, step10217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4891 : Forces 16 158 11 [1,6,8,0,9,0,4,0,0,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(95,p 0x7cf6b0fbefb2620e54a31488e41872083902),(70,p 0x7cf6b0fbecae5a0e54931478e41862083102),(592,p 0x7cf6b0fb2caa520e4c831478a41852082902),(141,p 0x7cf6b0fb2caa520e44831458a41842082102),(24,p 0x7cf6b0cb2baa520e44831458a41842082102),(165,p 0x1f3dac32baa99283911cc5162106)] ?_
  decide +kernel

theorem step4892 : Forces 16 158 11 [1,6,8,0,9,0,4,0,0,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step1871 : Forces 16 158 10 [1,6,8,0,9,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4885⟩, True.intro⟩, step4886⟩, True.intro⟩, step4887⟩, step4888⟩, step4889⟩, step4890⟩, step4891⟩, step4892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1872 : Forces 16 158 10 [1,6,8,0,0,9,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(92,p 0xfbefbeeb2620e2d062a88e41872083902),(160,p 0xfbefbedae5a0e2d062688e41872083902),(138,p 0xfbefbecae5a0e29062678e41872083902),(275,p 0xfbedb2baa4a0e21061e58841842082102),(92,p 0xfbedb2ba64a0e21061e58841842082102),(275,p 0xfbecaeba64a0e21061e58841842082102),(23,p 0xfbacaeba64a0e21061e58841842082102),(92,p 0xfb6caeaa64a0e21061e2108),(92,p 0x1f6575532108162108)] ?_
  decide +kernel

theorem step1873 : Forces 16 158 10 [1,6,8,0,0,0,4,9,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(70,p 0xfbefbec98940c49cba688e41872083902),(36,p 0xfbefb6c96940a49c9a278c41852082902),(581,p 0xfbefb2b96940a49c9a268a41852082902),(158,p 0xfbedb2b94940a49c9a268a41852082902),(264,p 0xfbecb2b94940949c89e58841842082102),(440,p 0x1d6575c94a47962108),(36,p 0x657294a1a294a),(158,p 0x6318294a1a294a),(35,p 0x5294)] ?_
  decide +kernel

theorem step4893 : Forces 16 158 11 [1,6,8,0,0,0,4,0,9,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41caa678c41862083102),(4,p 0xfbefb662925ca41c9a278c41852082902),(4,p 0xfbecae5a9254941c89e58841842082102),(2,p 0xfb2b94a5084206962108)] ?_
  decide +kernel

theorem step4894 : Forces 16 158 11 [1,6,8,10,0,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(32,p 0x7df7df3d4932620e5551ca40e51872883942),(168,p 0x7df7df31492e5a0e5531ca40e51862883142),(3,p 0x7df7df31492e5a0e4d11ca40c51852882942),(459,p 0x7df7db31492e520e4d11ca40c51852882942),(24,p 0x7df7d931492e520e4d118a40a51852882942),(22,p 0x7df6d92d492a520e44f14a40a51852882942),(307,p 0xfbecae5a9254941c89e2948),(125,p 0x3ecaeb94a49121071e294a),(97,p 0xfb2b94a51121071e294a)] ?_
  decide +kernel

theorem step10218 : Forces 16 158 12 [1,6,8,0,10,0,4,0,9,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10219 : Forces 16 158 12 [1,6,8,11,10,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10220 : Forces 16 158 12 [1,6,8,0,10,11,4,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10221 : Forces 16 158 12 [1,6,8,0,10,0,4,11,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step16411 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16412 : Forces 16 158 13 [1,6,8,12,10,0,4,0,9,11,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step16413 : Forces 16 158 13 [1,6,8,0,10,12,4,0,9,11,0,0,0,3,2] [] Required := by
  refine priced 10005 [(167,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(500,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(333,p 0xfb25ad644841c2108),(333,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step16414 : Forces 16 158 13 [1,6,8,0,10,0,4,12,9,11,0,0,0,3,2] [] Required := by
  refine priced 10004 [(267,p 0x1f7df3d6a18b48b5a05ace54931478e41862083102),(400,p 0xfbef9ab50c5a45ad04c831478a41852082902),(133,p 0x7df64b5a85ad244731458a41842082102),(267,p 0x7df64b5a85ad244731458841842082102),(133,p 0x3ecae5ad43c63142108)] ?_
  decide +kernel

theorem step19620 : Forces 16 158 14 [1,6,8,0,10,0,4,0,9,11,12,0,0,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step19621 : Forces 16 158 14 [1,6,8,13,10,0,4,0,9,11,12,0,0,3,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step19622 : Forces 16 158 14 [1,6,8,0,10,13,4,0,9,11,12,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step19623 : Forces 16 158 14 [1,6,8,0,10,0,4,13,9,11,12,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec58f628631254931478c41862083102),(4,p 0x3ef9ec58d62863124c831478c41852082902),(4,p 0xfbe631644731458841842082102),(2,p 0xf98c6063182108)] ?_
  decide +kernel

theorem step19624 : Forces 16 158 14 [1,6,8,0,10,0,4,0,9,11,12,13,0,3,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step19625 : Forces 16 158 14 [1,6,8,0,10,0,4,0,9,11,12,0,13,3,2] [] Required := by
  refine priced 9998 [(833,p 0x7cf62c6b1431892e520e4c831478c41852082902),(834,p 0xc63089083873182108)] ?_
  decide +kernel

theorem step16415 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,11,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step19620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19621⟩, True.intro⟩, step19622⟩, True.intro⟩, step19623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19624⟩, step19625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16416 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,11,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16417 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10222 : Forces 16 158 12 [1,6,8,0,10,0,4,0,9,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16412⟩, True.intro⟩, step16413⟩, True.intro⟩, step16414⟩, True.intro⟩, True.intro⟩, step16415⟩, step16416⟩, step16417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16418 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,0,11,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16419 : Forces 16 158 13 [1,6,8,12,10,0,4,0,9,0,11,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16420 : Forces 16 158 13 [1,6,8,0,10,12,4,0,9,0,11,0,0,3,2] [] Required := by
  refine priced 40 [(2,p 0x1f7cf62cf98a4972d0714830941478e41862083102),(1,p 0x1f7cf62cc98a497290712830941478c41852082902),(1,p 0x1f318c14a5084202108),(2,p 0xe98c60a5284210)] ?_
  decide +kernel

theorem step16421 : Forces 16 158 13 [1,6,8,0,10,0,4,12,9,0,11,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7cf62cd98a48b5205a8e4c931478c41862083102),(488,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(244,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(244,p 0x7cc6305a943c63142108),(243,p 0xd6b4318c)] ?_
  decide +kernel

theorem step19626 : Forces 16 158 14 [1,6,8,0,10,0,4,0,9,12,11,0,0,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step19627 : Forces 16 158 14 [1,6,8,13,10,0,4,0,9,12,11,0,0,3,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step19628 : Forces 16 158 14 [1,6,8,0,10,13,4,0,9,12,11,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step19629 : Forces 16 158 14 [1,6,8,0,10,0,4,13,9,12,11,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec58f628631254931478c41862083102),(4,p 0x3ef9ec58d62863124c831478c41852082902),(4,p 0xfbe631644731458841842082102),(2,p 0xf98c6063182108)] ?_
  decide +kernel

theorem step19630 : Forces 16 158 14 [1,6,8,0,10,0,4,0,9,12,11,13,0,3,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step19631 : Forces 16 158 14 [1,6,8,0,10,0,4,0,9,12,11,0,13,3,2] [] Required := by
  refine priced 9998 [(833,p 0x7cf62c6b1431892e520e4c831478c41852082902),(834,p 0xc63089083873182108)] ?_
  decide +kernel

theorem step16422 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step19626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19627⟩, True.intro⟩, step19628⟩, True.intro⟩, step19629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19630⟩, step19631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16423 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,0,11,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16424 : Forces 16 158 13 [1,6,8,0,10,0,4,0,9,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10223 : Forces 16 158 12 [1,6,8,0,10,0,4,0,9,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step16418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16419⟩, True.intro⟩, step16420⟩, True.intro⟩, step16421⟩, True.intro⟩, step16422⟩, True.intro⟩, step16423⟩, step16424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10224 : Forces 16 158 12 [1,6,8,0,10,0,4,0,9,0,0,11,0,3,2] [] Required := by
  refine priced 10004 [(159,p 0x3e7b587df3d4932620e5ca31488e41872083902),(198,p 0x3e7b587d931492a520e4c831478c41852082902),(437,p 0x3e7b587d931492a520e4c831468a41852082902),(79,p 0x3e7b586592d492a4a0e44731458a41842082102),(238,p 0xf9ed6195ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10225 : Forces 16 158 12 [1,6,8,0,10,0,4,0,9,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4895 : Forces 16 158 11 [1,6,8,0,10,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10219⟩, True.intro⟩, step10220⟩, True.intro⟩, step10221⟩, True.intro⟩, step10222⟩, step10223⟩, step10224⟩, step10225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4896 : Forces 16 158 11 [1,6,8,0,0,10,4,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step4897 : Forces 16 158 11 [1,6,8,0,0,0,4,10,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step4898 : Forces 16 158 11 [1,6,8,0,0,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 10001 [(126,p 0x7df7cf5a87ad264c41cbaa88e41872083902),(9,p 0x7df7cf5a87ad264b41caa678e41872083902),(136,p 0x7df7cf5a872d25cb41caa678e41872083902),(63,p 0x7df7cd5a862d25cb41c9a278c41852082902),(758,p 0x7df64c5a85ad254941c89e58a41842082102),(298,p 0x3ecae5ad444841c7962108)] ?_
  decide +kernel

theorem step10226 : Forces 16 158 12 [1,6,8,0,0,0,4,0,9,0,10,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step10227 : Forces 16 158 12 [1,6,8,11,0,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 10001 [(783,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(142,p 0x7df318b2e5a9254941c89e2948),(143,p 0x7db318b2e5a924c941c79a2948),(71,p 0x1f318c2e5a924c941c79a2948),(142,p 0x7cc630b96a49321071e294a),(36,p 0x7cc630529421081a294a)] ?_
  decide +kernel

theorem step16425 : Forces 16 158 13 [1,6,8,0,11,0,4,0,9,0,10,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16426 : Forces 16 158 13 [1,6,8,12,11,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16427 : Forces 16 158 13 [1,6,8,0,11,12,4,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 40 [(2,p 0x1f7cf62cf98a4972d0714830941478e41862083102),(1,p 0x1f7cf62cc98a497290712830941478c41852082902),(1,p 0x1f318c14a5084202108),(2,p 0xe98c60a5284210)] ?_
  decide +kernel

theorem step16428 : Forces 16 158 13 [1,6,8,0,11,0,4,12,9,0,10,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7cf62cd98a48b5205a8e4c931478c41862083102),(488,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(244,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(244,p 0x7cc6305a943c63142108),(243,p 0xd6b4318c)] ?_
  decide +kernel

theorem step16429 : Forces 16 158 13 [1,6,8,0,11,0,4,0,9,12,10,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(2,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(1,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(2,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16430 : Forces 16 158 13 [1,6,8,0,11,0,4,0,9,0,10,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16431 : Forces 16 158 13 [1,6,8,0,11,0,4,0,9,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step10228 : Forces 16 158 12 [1,6,8,0,11,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16426⟩, True.intro⟩, step16427⟩, True.intro⟩, step16428⟩, True.intro⟩, step16429⟩, True.intro⟩, step16430⟩, step16431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10229 : Forces 16 158 12 [1,6,8,0,0,11,4,0,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10230 : Forces 16 158 12 [1,6,8,0,0,0,4,11,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step10231 : Forces 16 158 12 [1,6,8,0,0,0,4,0,9,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(78,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(155,p 0x3ef9ec58f6286b125cb41caa678e41872083902),(542,p 0x3ef9ec58d62863125cb41c9a278a41852082902),(155,p 0xf98c61121071e5922106),(155,p 0x3e631821081e5922106),(155,p 0xf98c6084207962108)] ?_
  decide +kernel

theorem step10232 : Forces 16 158 12 [1,6,8,0,0,0,4,0,9,0,10,11,0,3,2] [] Required := by
  refine priced 9999 [(40,p 0x3e7b583dab3e7a9264c41cbaa88e41872083902),(723,p 0x3e7b583dab3662925ca41c9a278c41852082902),(60,p 0x3e7b583dab36629254a41c9a258a41842082102),(101,p 0x3e7b583dab32629254a41c9a258a41842082102),(60,p 0x3e7b583dab32629254a41c99e58841842082102),(20,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step10233 : Forces 16 158 12 [1,6,8,0,0,0,4,0,9,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4899 : Forces 16 158 11 [1,6,8,0,0,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step10226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10227⟩, step10228⟩, step10229⟩, True.intro⟩, step10230⟩, True.intro⟩, step10231⟩, True.intro⟩, step10232⟩, step10233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4900 : Forces 16 158 11 [1,6,8,0,0,0,4,0,9,0,0,10,0,3,2] [] Required := by
  refine priced 10005 [(147,p 0x7cf6b0fbe7a9264c41cbaa88e41872083902),(14,p 0x7cf6b0fbe7a9264c41caa678a41852082902),(388,p 0x7cf6b0fb2629254a41c9a278a41852082902),(67,p 0x7cf6b0cb25a9254a41c89e58a41842082102),(107,p 0x7cf6b0cb25a9254941c89e58841842082102),(401,p 0x7cf6b0cb25a924c941c89e58841842082102),(108,p 0x7cf6b0cae5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step4901 : Forces 16 158 11 [1,6,8,0,0,0,4,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step1874 : Forces 16 158 10 [1,6,8,0,0,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4894⟩, step4895⟩, step4896⟩, True.intro⟩, step4897⟩, True.intro⟩, step4898⟩, step4899⟩, step4900⟩, step4901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4902 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,9,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41caa678c41862083102),(4,p 0xfbef9ab5195ca41c9a278c41852082902),(4,p 0xfbec96b51754941c89e58841842082102),(2,p 0xfb25ad64c84206962108)] ?_
  decide +kernel

theorem step4903 : Forces 16 158 11 [1,6,8,10,0,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(32,p 0x7df7cf5a8fb2620e5551ca40e51872883942),(168,p 0x7df7cf5a8cae5a0e5531ca40e51862883142),(3,p 0x7df7cf5a8cae5a0e4d11ca40c51852882942),(459,p 0x7df7cd5a8cae520e4d11ca40c51852882942),(24,p 0x7df7cc5a8cae520e4d118a40a51852882942),(22,p 0x7df6cc5a8baa520e44f14a40a51852882942),(307,p 0xfbec96b51754941c89e2948),(125,p 0x3ecae5ad455121071e294a),(97,p 0xfb25ad64d121071e294a)] ?_
  decide +kernel

theorem step10234 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,9,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10235 : Forces 16 158 12 [1,6,8,11,10,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10236 : Forces 16 158 12 [1,6,8,0,10,11,4,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10237 : Forces 16 158 12 [1,6,8,0,10,0,4,11,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step10238 : Forces 16 158 12 [1,6,8,0,10,0,4,0,11,9,0,0,0,3,2] [] Required := by
  refine priced 9998 [(79,p 0x3efbe7ad43d6932620e54a31488e41872083902),(119,p 0x3efbe7ad435692e5a0e54931478e41862083102),(159,p 0x3efbe7ad431692e5a0e54931478e41862083102),(40,p 0x3efbe7ad431692e5a0e4c831478c41852082902),(674,p 0x3efb262d42d692a4a0e44731458a41842082102),(278,p 0x7d95cb5a889083873182108)] ?_
  decide +kernel

theorem step10239 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,9,11,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10240 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,9,0,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x3e7b587cf5a8cae5a0e54931478e41862083102),(1,p 0x3e7b587cd5a8caa520e4c831478a41852082902),(2,p 0x3e7b5864c5a8baa4a0e44731458841842082102)] ?_
  decide +kernel

theorem step10241 : Forces 16 158 12 [1,6,8,0,10,0,4,0,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4904 : Forces 16 158 11 [1,6,8,0,10,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10235⟩, True.intro⟩, step10236⟩, True.intro⟩, step10237⟩, step10238⟩, True.intro⟩, step10239⟩, step10240⟩, step10241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4905 : Forces 16 158 11 [1,6,8,0,0,10,4,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step4906 : Forces 16 158 11 [1,6,8,0,0,0,4,10,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step4907 : Forces 16 158 11 [1,6,8,0,0,0,4,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(126,p 0x7df7cf5a87ad264c41cbaa88e41872083902),(9,p 0x7df7cf5a87ad264b41caa678e41872083902),(136,p 0x7df7cf5a872d25cb41caa678e41872083902),(63,p 0x7df7cd5a862d25cb41c9a278c41852082902),(758,p 0x7df64c5a85ad254941c89e58a41842082102),(298,p 0x3ecae5ad444841c7962108)] ?_
  decide +kernel

theorem step4908 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,9,10,0,0,3,2] [] Required := by
  refine priced 9997 [(132,p 0x7df3d8b1ec5195cb41caa678e41862083102),(131,p 0x7df3d8b1ec5195cb41caa278e41862083102),(132,p 0x7df3d8b1ec5195cb41caa278c41862083102),(131,p 0x7df3d8b1cc5195cb41c9a278c41852082902),(132,p 0x7df3d8b1cc5195cb41c9a278a41852082902),(131,p 0x7df3d8b18c5195cb41c9a278a41852082902),(132,p 0x3e631855121071e5922106),(263,p 0xf98c61544841c7962108)] ?_
  decide +kernel

theorem step4909 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,9,0,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x7cf6b0f9eb5195cb41caa678e41862083102),(1,p 0x7cf6b0f9ab51954a41c9a278a41852082902),(2,p 0x7cf6b0c98b51754941c89e58841842082102)] ?_
  decide +kernel

theorem step4910 : Forces 16 158 11 [1,6,8,0,0,0,4,0,0,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step1875 : Forces 16 158 10 [1,6,8,0,0,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4903⟩, step4904⟩, step4905⟩, True.intro⟩, step4906⟩, step4907⟩, True.intro⟩, step4908⟩, step4909⟩, step4910⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
