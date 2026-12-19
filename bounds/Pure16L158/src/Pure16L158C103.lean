import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3678 : Forces 16 158 11 [1,3,8,0,0,0,9,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41caa678c41862083102),(4,p 0xfbefb662925ca41c9a278c41852082902),(4,p 0xfbecae5a9254941c89e58841842082102),(2,p 0xfb2b94a5084206962108)] ?_
  decide +kernel

theorem step3679 : Forces 16 158 11 [1,3,8,10,0,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(24,p 0x7df7db31492e5a0e55320a40e51872883942),(435,p 0x7df7db31492e520e4d11ca40c51852882942),(24,p 0x7df7d931492e520e4d11ca40c51852882942),(121,p 0x7df6d92d492a4a0e44f1ca40a51852882942),(459,p 0xfbecae5a9254941c89e2948),(531,p 0xfb2cae5a924c841c79a2948)] ?_
  decide +kernel

theorem step3680 : Forces 16 158 11 [1,3,8,0,10,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(227,p 0x7df7db31492e5a0e4c931478c41862083102),(455,p 0x7df6d92d492a4a0e44731468a41852082902),(227,p 0x7df6592d492a4a0e44731458a41852082902),(227,p 0x7db6572d49264a0e3c731458841842082102),(2273,p 0xdb2b94a508420318c),(227,p 0x2e5294)] ?_
  decide +kernel

theorem step18188 : Forces 16 158 14 [1,3,8,0,0,10,9,0,6,0,0,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e29062678c41862083102),(4,p 0x7df7db31492e520e25062278c41852082902),(4,p 0x7df6572d492a4a0e21061e58841842082102),(2,p 0x3ecae52942108162108)] ?_
  decide +kernel

theorem step18189 : Forces 16 158 14 [1,3,8,13,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x3efbef9aa4992d0714831320a40e51872883942),(28,p 0x3efbef98a4992d071483131ca40e51872883942),(15,p 0x3efbef98a4972d071483131ca40e51872883942),(36,p 0x3efbef98a4972d071483131ca40c51862883142),(12,p 0x3efbef98a4972d071483111ca40c51862883142),(43,p 0x3efbed98a4972d071483111ca40c51862883142),(130,p 0x3efbed98a49729071283111ca40c51862883142),(24,p 0x3efbed98a497290712831118a40c51862883142),(131,p 0x3efbed98a497290712831118a40c51852882942),(185,p 0x3efb6c96a495250710830f14a40a51852882942),(130,p 0x7df6592d492a4a0e21061e2948),(24,p 0x7db6592d492a4a0e21061e2948),(131,p 0x7db6572d492a4a0e21061e2948),(370,p 0xfb6cae52924c841c314a),(1103,p 0xdb2b94a508420294a)] ?_
  decide +kernel

theorem step18190 : Forces 16 158 14 [1,3,8,0,13,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x3efbed98a497290714830941478c41862083102),(555,p 0x1f7d95cb524a92838841858841842082102),(1111,p 0x36cae5294)] ?_
  decide +kernel

theorem step18191 : Forces 16 158 14 [1,3,8,0,0,10,9,13,6,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18192 : Forces 16 158 14 [1,3,8,0,0,10,9,0,6,13,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step20558 : Forces 16 158 15 [1,3,8,0,0,10,9,0,6,0,13,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step20559 : Forces 16 158 15 [1,3,8,14,0,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f6cc62cb96a49325071e2948)] ?_
  decide +kernel

theorem step20560 : Forces 16 158 15 [1,3,8,0,14,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1f7cf62cd98a497290714830941478c41862083102),(555,p 0xfbe63165cb524a92838841858841842082102),(1111,p 0x6cc6305294)] ?_
  decide +kernel

theorem step20561 : Forces 16 158 15 [1,3,8,0,0,10,9,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step20562 : Forces 16 158 15 [1,3,8,0,0,10,9,0,6,14,13,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step22546 : Forces 16 158 16 [1,3,8,0,0,10,9,0,6,0,13,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed59f31492e5a0e29062678c41862083102),(4,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(4,p 0xf9ed6172d492a4a0e21061e58841842082102),(2,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step22547 : Forces 16 158 16 [1,3,8,15,0,10,9,0,6,0,13,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step24375 : Forces 16 158 17 [1,3,8,0,15,10,9,0,6,0,13,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed60f6acf98a4972d0714830941478c41862083102),(4,p 0xf9ed60f6acd98a497290712830841478c41852082902),(4,p 0x3e7b585cb524a92838841858841842082102),(2,p 0x3dad14a5084202108)] ?_
  decide +kernel

theorem step24376 : Forces 16 158 17 [1,3,8,16,15,10,9,0,6,0,13,14,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step24377 : Forces 16 158 17 [1,3,8,0,15,10,9,16,6,0,13,14,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step25665 : Forces 16 158 18 [1,3,8,0,15,10,9,0,6,16,13,14,0,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5172d0714830941478c41862083102),(4,p 0x3e7b583dab1ad517290712830841478c41852082902),(4,p 0x7cf6b0a92838841858841842082102),(2,p 0x1ed6884202108)] ?_
  decide +kernel

theorem step25666 : Forces 16 158 18 [1,3,8,17,15,10,9,0,6,16,13,14,0,5,2] [] Required := by
  refine collision 1 5 9 12 43 ?_
  decide +kernel

theorem step25667 : Forces 16 158 18 [1,3,8,0,15,10,9,17,6,16,13,14,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3dac1ed58d6a878c41862083102),(2308,p 0x6b5a)] ?_
  decide +kernel

theorem step25668 : Forces 16 158 18 [1,3,8,0,15,10,9,0,6,16,13,14,17,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step24378 : Forces 16 158 17 [1,3,8,0,15,10,9,0,6,16,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step25665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24379 : Forces 16 158 17 [1,3,8,0,15,10,9,0,6,0,13,14,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x5cb524992838841858841842082102),(1,p 0x5294)] ?_
  decide +kernel

theorem step22548 : Forces 16 158 16 [1,3,8,0,15,10,9,0,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step24375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24377⟩, True.intro⟩, step24378⟩, True.intro⟩, True.intro⟩, step24379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22549 : Forces 16 158 16 [1,3,8,0,0,10,9,15,6,0,13,14,0,5,2] [] Required := by
  refine priced 9996 [(169,p 0xf9ed60f6acd98a48b5205a8e29462678c41862083102),(339,p 0xf9ed60f6acd98a48b520528e29462678c41862083102),(678,p 0x3e7b5835ab325a9229481e58841842082102),(170,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step24380 : Forces 16 158 17 [1,3,8,0,0,10,9,0,6,15,13,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step24381 : Forces 16 158 17 [1,3,8,16,0,10,9,0,6,15,13,14,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step25669 : Forces 16 158 18 [1,3,8,0,16,10,9,0,6,15,13,14,0,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5172d0714830941478c41862083102),(4,p 0x3e7b583dab1ad517290712830841478c41852082902),(4,p 0x7cf6b0a92838841858841842082102),(2,p 0x1ed6884202108)] ?_
  decide +kernel

theorem step25670 : Forces 16 158 18 [1,3,8,17,16,10,9,0,6,15,13,14,0,5,2] [] Required := by
  refine collision 1 4 9 11 28 ?_
  decide +kernel

theorem step25671 : Forces 16 158 18 [1,3,8,0,16,10,9,17,6,15,13,14,0,5,2] [] Required := by
  refine collision 5 9 9 12 42 ?_
  decide +kernel

theorem step26090 : Forces 16 158 19 [1,3,8,0,16,10,9,0,6,15,13,14,17,5,2] [18] Required := by
  refine priced 118 [(4,p 0x172d0714830941478c41862083102),(4,p 0x17290712830841478c41852082902),(4,p 0xa92838841858841842082102),(2,p 0x84202108)] ?_
  decide +kernel

theorem step26091 : Forces 16 158 19 [1,3,8,18,16,10,9,0,6,15,13,14,17,5,2] [] Required := by
  refine collision 3 6 10 13 44 ?_
  decide +kernel

theorem step26092 : Forces 16 158 19 [1,3,8,0,16,10,9,18,6,15,13,14,17,5,2] [] Required := by
  refine collision 7 9 12 15 24 ?_
  decide +kernel

theorem step25672 : Forces 16 158 18 [1,3,8,0,16,10,9,0,6,15,13,14,17,5,2] [] Required := by
  refine splitGap ?_ step26090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24382 : Forces 16 158 17 [1,3,8,0,16,10,9,0,6,15,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step25669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24383 : Forces 16 158 17 [1,3,8,0,0,10,9,16,6,15,13,14,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x3e7b583dab2678c41862083102),(4,p 0x1f3dac1e58841842082102)] ?_
  decide +kernel

theorem step24384 : Forces 16 158 17 [1,3,8,0,0,10,9,0,6,15,13,14,16,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step22550 : Forces 16 158 16 [1,3,8,0,0,10,9,0,6,15,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step24380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24381⟩, step24382⟩, True.intro⟩, True.intro⟩, step24383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22551 : Forces 16 158 16 [1,3,8,0,0,10,9,0,6,0,13,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step20563 : Forces 16 158 15 [1,3,8,0,0,10,9,0,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step22546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22547⟩, step22548⟩, True.intro⟩, True.intro⟩, step22549⟩, True.intro⟩, step22550⟩, True.intro⟩, True.intro⟩, step22551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20564 : Forces 16 158 15 [1,3,8,0,0,10,9,0,6,0,13,0,14,5,2] [] Required := by
  refine collision 5 7 12 14 19 ?_
  decide +kernel

theorem step18193 : Forces 16 158 14 [1,3,8,0,0,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step20558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20559⟩, step20560⟩, True.intro⟩, True.intro⟩, step20561⟩, True.intro⟩, step20562⟩, True.intro⟩, step20563⟩, step20564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18194 : Forces 16 158 14 [1,3,8,0,0,10,9,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 10006 [(299,p 0x3e7b587d931492e520e25062278c41862083102),(1044,p 0x3e7b586572d492a4a0e21061e58841842082102),(150,p 0x1f3dac32b96a49325071e58841842082102),(149,p 0xd6b4baa52922108162108),(1194,p 0x5ca528294a)] ?_
  decide +kernel

theorem step18195 : Forces 16 158 14 [1,3,8,0,0,10,9,0,6,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52942108162108)] ?_
  decide +kernel

theorem step13650 : Forces 16 158 13 [1,3,8,0,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step18188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18189⟩, step18190⟩, True.intro⟩, True.intro⟩, step18191⟩, True.intro⟩, step18192⟩, step18193⟩, step18194⟩, step18195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8060 : Forces 16 158 12 [1,3,8,0,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step13650
  decide +kernel

theorem step3681 : Forces 16 158 11 [1,3,8,0,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step8060
  decide +kernel

theorem step3682 : Forces 16 158 11 [1,3,8,0,0,0,9,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d95ca5286962108)] ?_
  decide +kernel

theorem step3683 : Forces 16 158 11 [1,3,8,0,0,0,9,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x7df64c5a85ad254941c89e58a41842082102),(1666,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step3684 : Forces 16 158 11 [1,3,8,0,0,0,9,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x7df3d8b3262925ca41c99e68a41852082902),(715,p 0x7db318b2e5a924c941c79e58841842082102),(714,p 0x6cc630529421081a294a),(714,p 0x1a294a),(714,p 0x318c)] ?_
  decide +kernel

theorem step3685 : Forces 16 158 11 [1,3,8,0,0,0,9,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(217,p 0x7cf6b0fb6629254a41c9a278c41852082902),(218,p 0x7cf6b0fb2629254a41c9a278c41852082902),(217,p 0x7cf6b0fb2629254a41c99e68a41852082902),(652,p 0x7cf6b0cb25a9254941c89e58841842082102),(435,p 0x2e529421081a294a),(218,p 0x17294a1a294a),(217,p 0x1a294a)] ?_
  decide +kernel

theorem step3686 : Forces 16 158 11 [1,3,8,0,0,0,9,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5084206962108)] ?_
  decide +kernel

theorem step1493 : Forces 16 158 10 [1,3,8,0,0,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3679⟩, step3680⟩, step3681⟩, True.intro⟩, step3682⟩, True.intro⟩, step3683⟩, step3684⟩, step3685⟩, step3686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1494 : Forces 16 158 10 [1,3,8,0,0,0,0,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(235,p 0xfbefb6629231482eaa678c41862083102),(79,p 0xfbefb2629231482eaa668c41862083102),(78,p 0xfbefb2629231482aaa668c41862083102),(157,p 0xfbefb2629231482a9a268c41852082902),(78,p 0xfbefb2629231482a9a268a41852082902),(79,p 0xfbefb262922d482a99e68a41852082902),(314,p 0xfbecae5a9229482689e58841842082102),(509,p 0x1f657294a1e6962108)] ?_
  decide +kernel

theorem step1495 : Forces 16 158 10 [1,3,8,0,0,0,0,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac89e6962108)] ?_
  decide +kernel

theorem step3687 : Forces 16 158 11 [1,3,8,0,0,0,0,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524baeaa678c41862083102),(4,p 0xfbe7b166cc524baa9a278c41852082902),(4,p 0xfbe63165cb524aa689e58841842082102),(2,p 0xf98c60a52889e6962108)] ?_
  decide +kernel

theorem step3688 : Forces 16 158 11 [1,3,8,10,0,0,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df3d8b3e6a9265755320a40e51872883942),(28,p 0x7df3d8b3e62926575531ca40e51872883942),(15,p 0x7df3d8b3e62925d75531ca40e51872883942),(36,p 0x7df3d8b3e62925d75531ca40c51862883142),(12,p 0x7df3d8b3e62925d75511ca40c51862883142),(43,p 0x7df3d8b3662925d75511ca40c51862883142),(130,p 0x7df3d8b3662925d54d11ca40c51862883142),(24,p 0x7df3d8b3662925d54d118a40c51862883142),(131,p 0x7df3d8b3662925d54d118a40c51852882942),(185,p 0x7df358b325a9255344f14a40a51852882942),(130,p 0xfbe631664b524aa689e2948),(24,p 0xfb6631664b524aa689e2948),(131,p 0xfb663165cb524aa689e2948),(370,p 0x3ed98c59729492689e314a),(1103,p 0x366318294a2279a294a)] ?_
  decide +kernel

theorem step3689 : Forces 16 158 11 [1,3,8,0,10,0,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x7df3d8b3262925d54c831468c41852082902),(1,p 0x6b5a294a1e318c)] ?_
  decide +kernel

theorem step3690 : Forces 16 158 11 [1,3,8,0,0,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7df3d8b3262925d524e62268c41852082902),(834,p 0x1f64c62cb94a4933c73986922106),(833,p 0x39ce)] ?_
  decide +kernel

theorem step3691 : Forces 16 158 11 [1,3,8,0,0,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x7df3d8b3262925ca41c99e68a41852082902),(715,p 0x7db318b2e5a924c941c79e58841842082102),(714,p 0x6cc630529421081a294a),(714,p 0x1a294a),(714,p 0x318c)] ?_
  decide +kernel

theorem step3692 : Forces 16 158 11 [1,3,8,0,0,0,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(235,p 0x7df3d8b3262922d482e9a268c41862083102),(471,p 0x7df3d8b3262922d482e9a268a41852082902),(235,p 0x7df3d8b3262922d482a9a268a41852082902),(79,p 0x7d9318b2e5a9229482679a58841842082102),(431,p 0x3e6318294a1e6962108),(78,p 0x79a294a),(79,p 0x1a294a)] ?_
  decide +kernel

theorem step3693 : Forces 16 158 11 [1,3,8,0,0,0,0,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df3d8b1ec50d624caeaa688e41872083902),(28,p 0x7df3d8b1ec50c624caeaa678e41872083902),(15,p 0x7df3d8b1ec50c624baeaa678e41872083902),(36,p 0x7df3d8b1ec50c624baeaa678c41862083102),(12,p 0x7df3d8b1ec50c624baeaa278c41862083102),(43,p 0x7df3d8b1ac50c624baeaa278c41862083102),(130,p 0x7df3d8b1ac50c624baa9a278c41862083102),(24,p 0x7df3d8b1ac50c624baa9a268c41862083102),(131,p 0x7df3d8b1ac50c624baa9a268c41852082902),(185,p 0x3ef9ac58c628aa689e58a41852082902),(130,p 0x3ef98c58c628aa689e58841842082102),(24,p 0x3ed98c58c628aa689e58841842082102),(131,p 0x1f6cc62caa689e58841842082102),(370,p 0x1f6cc62c9a279a48841842082102),(1103,p 0x1b318c2279a294a)] ?_
  decide +kernel

theorem step3694 : Forces 16 158 11 [1,3,8,0,0,0,0,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf6b07b5664c524baa99e68a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step3695 : Forces 16 158 11 [1,3,8,0,0,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x3e7b167cd524caeaa688e41872083902),(28,p 0x3e7b167cc524caeaa678e41872083902),(15,p 0x3e7b167cc524baeaa678e41872083902),(36,p 0x3e7b167cc524baeaa678c41862083102),(12,p 0x3e7b167cc524baeaa278c41862083102),(43,p 0x3e7b166cc524baeaa278c41862083102),(130,p 0x3e7b166cc524baa9a278c41862083102),(24,p 0x3e7b166cc524baa9a268c41862083102),(131,p 0x3e7b166cc524baa9a268c41852082902),(185,p 0x3e6b1664b524aa689e58a41852082902),(130,p 0x3e631664b524aa689e58841842082102),(24,p 0x36631664b524aa689e58841842082102),(131,p 0x3663165cb524aa689e58841842082102),(370,p 0x3663165ca5249a279a48841842082102),(1103,p 0x6318294a2279a294a)] ?_
  decide +kernel

theorem step1496 : Forces 16 158 10 [1,3,8,0,0,0,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step3687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3688⟩, step3689⟩, step3690⟩, step3691⟩, step3692⟩, True.intro⟩, step3693⟩, True.intro⟩, step3694⟩, step3695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1497 : Forces 16 158 10 [1,3,8,0,0,0,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(174,p 0xf9ed61f64c524baa99e68a41852082902),(291,p 0xf9ed61f64c524aaa99e68a41852082902),(291,p 0xf9ed61b64c524aaa99e68a41852082902),(291,p 0xf9ed61b64c524aa699e68a41852082902),(116,p 0xf9ed6195cb524aa689e58841842082102),(1046,p 0x1ad697294a2279a294a),(58,p 0x5ca52879a294a),(59,p 0xa52879a294a),(58,p 0x1e318c)] ?_
  decide +kernel

theorem step1498 : Forces 16 158 10 [1,3,8,0,0,0,0,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df7cd524caeaa688e41872083902),(28,p 0x7df7cc524caeaa678e41872083902),(15,p 0x7df7cc524baeaa678e41872083902),(36,p 0x7df7cc524baeaa678c41862083102),(12,p 0x7df7cc524baeaa278c41862083102),(43,p 0x7df6cc524baeaa278c41862083102),(130,p 0x7df6cc524baa9a278c41862083102),(24,p 0x7df6cc524baa9a268c41862083102),(131,p 0x7df6cc524baa9a268c41852082902),(185,p 0x7db64b524aa689e58a41852082902),(130,p 0x7d964b524aa689e58841842082102),(24,p 0x6d964b524aa689e58841842082102),(131,p 0x6d95cb524aa689e58841842082102),(370,p 0x6d95ca5249a279a48841842082102),(1103,p 0x657294a2279a294a)] ?_
  decide +kernel

theorem step1499 : Forces 16 158 10 [1,3,0,8,0,0,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524baeaa6394834618830c2),(4,p 0x1f7df6cc524baa9a2394834518828c2),(4,p 0x1f7d95cb524aa689e294824418820c2),(2,p 0x1f657294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step1500 : Forces 16 158 10 [1,3,9,8,0,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0xfbefbe6a9265755320a40e51872883942),(28,p 0xfbefbe62926575531ca40e51872883942),(15,p 0xfbefbe62925d75531ca40e51872883942),(36,p 0xfbefbe62925d75531ca40c51862883142),(12,p 0xfbefbe62925d75511ca40c51862883142),(43,p 0xfbefb662925d75511ca40c51862883142),(130,p 0xfbefb662925d54d11ca40c51862883142),(24,p 0xfbefb662925d54d118a40c51862883142),(131,p 0xfbefb662925d54d118a40c51852882942),(185,p 0xfbedb25a9255344f14a40a51852882942),(130,p 0x1f7d964b524aa689e2948),(24,p 0x1f6d964b524aa689e2948),(131,p 0x1f6d95cb524aa689e2948),(370,p 0x7db65729492689e314a),(1103,p 0x1b657294a2279a294a)] ?_
  decide +kernel

theorem step1501 : Forces 16 158 10 [1,3,0,8,9,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(60,p 0xfbefbe6a9265754a31449883c718838c2),(121,p 0xfbefbe62925d7549314398834618830c2),(602,p 0xfbefb662925d54c8314398834518828c2),(181,p 0xfbecae5a9255544731431882c518828c2),(120,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step1502 : Forces 16 158 10 [1,3,0,8,0,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0xfbefbe7a926572ce62649483c718838c2),(425,p 0xfbefb262925d524e61e394834518828c2),(426,p 0xfbecae5a9255320e61a314824418820c2)] ?_
  decide +kernel

theorem step1503 : Forces 16 158 10 [1,3,0,8,0,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 1000005 [(8439,p 0xfbefbe7a9264b41cba641483c718838c2),(8439,p 0xfbefbe7a925cb41cba641483c718838c2),(25316,p 0xfbefb262925ca41c99e39482c518828c2),(29536,p 0xfbefb25a925ca41c99e39482c518828c2),(37975,p 0xfbecae5a9254941c89e314824418820c2),(4219,p 0xfb6cae5a924c941c79a294824418820c2),(8439,p 0xd6b45294)] ?_
  decide +kernel

theorem step1504 : Forces 16 158 10 [1,3,0,8,0,0,0,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(97,p 0xfbefbe6a9231482eaa6414834618830c2),(49,p 0xfbefb662922d482eaa6414834618830c2),(49,p 0xfbefb662922d482eaa2394834518828c2),(48,p 0xfbefb662922d482aaa2394834518828c2),(268,p 0xfbefb662922d482a9a2394834518828c2),(49,p 0xfbefb662922d482a9a239482c518828c2),(48,p 0xfbefb25a922d482a9a239482c518828c2),(171,p 0xfbedb25a922d482a99e31482c518828c2),(365,p 0xfbecae5a9229482689a314824418820c2),(170,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step1505 : Forces 16 158 10 [1,3,0,8,0,0,0,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(130,p 0xfbef9eb50f5a4caebaa51483c718838c2),(138,p 0xfbef9eb50f5a4caeba641483c718838c2),(49,p 0xfbef98b50c5a4baa99e394834518828c2),(171,p 0xfbef98b50c5a4baa99e39482c518828c2),(49,p 0xfbed98b50c5a4baa99e39482c518828c2),(561,p 0xfbec96b50b5a4aa679a314824418820c2),(24,p 0xfb6b96b50b5a4aa279a294824418820c2),(49,p 0xd6b439ce)] ?_
  decide +kernel

theorem step1506 : Forces 16 158 10 [1,3,0,8,0,0,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(75,p 0xfbe7b167cf524caeba649483c718838c2),(151,p 0xfbe7b166cc524baeaa2394834618830c2),(300,p 0xfbe7b166cc524baa99e39482c518828c2),(351,p 0xfbe7b1664b524baa99e39482c518828c2),(151,p 0xfb663165cb524aa689a314824418820c2),(50,p 0xfb663165cb5249a279a294824418820c2),(401,p 0xd6b4318c)] ?_
  decide +kernel

theorem step1507 : Forces 16 158 10 [1,3,0,8,0,0,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0xf9ed61f6cc524baa9a2394834518828c2),(385,p 0xf9ed6195cb524aa689e294824418820c2)] ?_
  decide +kernel

theorem step3696 : Forces 16 158 11 [1,3,0,8,0,0,0,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524baeaa6394834618830c2),(4,p 0x7df6cc524baa9a2394834518828c2),(4,p 0x7d95cb524aa689e294824418820c2),(2,p 0x657294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step3697 : Forces 16 158 11 [1,3,10,8,0,0,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step3698 : Forces 16 158 11 [1,3,0,8,10,0,0,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(67,p 0x3efb662925d7549314418834618830c2),(738,p 0x3efb662925d54c8314398834518828c2),(67,p 0x3edb25a925d54c831439882c518828c2),(135,p 0x3ecae5a9255344731439882c518828c2),(67,p 0x1754a52499e318c)] ?_
  decide +kernel

theorem step8061 : Forces 16 158 12 [1,3,0,8,0,10,0,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925d728e626394834618830c2),(4,p 0x3efb662925d524e622394834518828c2),(4,p 0x3ecae5a9255320e61e294824418820c2),(2,p 0xcae529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8062 : Forces 16 158 12 [1,3,11,8,0,10,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8063 : Forces 16 158 12 [1,3,0,8,11,10,0,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7df39492eb94730939439c834618830c2),(488,p 0x1f7d931492ea92730839439c834518828c2),(244,p 0xfb2b96a4954c839839ca24418820c2),(244,p 0x65754a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step8064 : Forces 16 158 12 [1,3,0,8,0,10,11,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 9993 [(169,p 0x1f7df3d49325a0e2d062649483c718838c2),(339,p 0x1f7d931492e520e25061e394834518828c2),(339,p 0x1f6d72d492a4a0e21061e314824418820c2),(339,p 0x1f6572d492a4a0e21061e314824418820c2),(339,p 0x2e5294)] ?_
  decide +kernel

theorem step8065 : Forces 16 158 12 [1,3,0,8,0,10,0,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(214,p 0x1f7df354918a41728e626414834618830c2),(72,p 0x1f7db314916a41728e626414834618830c2),(95,p 0x1f7db314916a41528e622394834618830c2),(286,p 0x1f7d92d4916a41524e61e39482c518828c2),(476,p 0x1f6572d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step8066 : Forces 16 158 12 [1,3,0,8,0,10,0,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10000 [(71,p 0x1f7cf5a87ad26572ce62a49483c718838c2),(355,p 0x1f7cf5a86ad25d728e622394834618830c2),(70,p 0x1f7cd5a862d25d528e622394834618830c2),(497,p 0x1f64b5a85ad255320e61e314824418820c2),(142,p 0x1d64b5a85ad25531ce61a314824418820c2)] ?_
  decide +kernel

theorem step13651 : Forces 16 158 13 [1,3,0,8,0,10,0,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step13652 : Forces 16 158 13 [1,3,12,8,0,10,0,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13653 : Forces 16 158 13 [1,3,0,8,12,10,0,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(532,p 0xf9ec59f31492eb94730939439c834618830c2),(106,p 0xf9ec59b31492ea92730839439c834618830c2),(107,p 0xf9ec5992d492e992730839439c834618830c2),(106,p 0xf9ec5992d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step13654 : Forces 16 158 13 [1,3,0,8,0,10,12,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 10001 [(130,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(260,p 0xf9ec59931492e520e25061e394834518828c2),(259,p 0xf9ec59931492e520e25061e39482c518828c2),(520,p 0xf98c5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13655 : Forces 16 158 13 [1,3,0,8,0,10,0,12,6,0,11,0,9,5,2] [] Required := by
  refine priced 10002 [(233,p 0xf9ec59f354918a41728e626414834618830c2),(267,p 0xf9ec59b314916a41528e626394834618830c2),(100,p 0xf9ac5972d4914a41324e61e314824418820c2),(133,p 0xf9ac5972d4914a41320e61a314824418820c2),(434,p 0xf98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step18196 : Forces 16 158 14 [1,3,0,8,0,10,0,0,6,12,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125d728e626394834618830c2),(4,p 0xf9ec58d62863125d524e622394834518828c2),(4,p 0x3e631655320e61e294824418820c2),(2,p 0x631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step18197 : Forces 16 158 14 [1,3,13,8,0,10,0,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18198 : Forces 16 158 14 [1,3,0,8,13,10,0,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step18199 : Forces 16 158 14 [1,3,0,8,0,10,13,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step18200 : Forces 16 158 14 [1,3,0,8,0,10,0,13,6,12,11,0,9,5,2] [] Required := by
  refine priced 10003 [(385,p 0x3e7b163d8a1ac49728e626414834618830c2),(128,p 0x3e7b16358a18c49528e622394834618830c2),(641,p 0xf98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step18201 : Forces 16 158 14 [1,3,0,8,0,10,0,0,6,12,11,13,9,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step13656 : Forces 16 158 13 [1,3,0,8,0,10,0,0,6,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18197⟩, True.intro⟩, step18198⟩, True.intro⟩, step18199⟩, step18200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13657 : Forces 16 158 13 [1,3,0,8,0,10,0,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8067 : Forces 16 158 12 [1,3,0,8,0,10,0,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step13651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13652⟩, True.intro⟩, step13653⟩, True.intro⟩, step13654⟩, step13655⟩, True.intro⟩, step13656⟩, True.intro⟩, step13657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8068 : Forces 16 158 12 [1,3,0,8,0,10,0,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0xfbe62925d728e622394834618830c2),(232,p 0xfb662925d524e622394834518828c2),(233,p 0xfb65a925d524e61e39482c518828c2),(465,p 0xcae5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step3699 : Forces 16 158 11 [1,3,0,8,0,10,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step8061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8062⟩, True.intro⟩, step8063⟩, True.intro⟩, step8064⟩, step8065⟩, True.intro⟩, step8066⟩, step8067⟩, step8068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3700 : Forces 16 158 11 [1,3,0,8,0,0,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(128,p 0x3efbe7a925cb41cba641483c718838c2),(128,p 0x3efb662925ca41c99e39482c518828c2),(513,p 0x3efb25a925ca41c99e39482c518828c2),(385,p 0x3ecae5a9254941c89e314824418820c2),(128,p 0x5ca528318c)] ?_
  decide +kernel

theorem step3701 : Forces 16 158 11 [1,3,0,8,0,0,0,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 7 9 12 15 16 ?_
  decide +kernel

theorem step3702 : Forces 16 158 11 [1,3,0,8,0,0,0,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 8 10 12 15 16 ?_
  decide +kernel

theorem step3703 : Forces 16 158 11 [1,3,0,8,0,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 9996 [(123,p 0x3e7b167cf524caeba649483c718838c2),(247,p 0x3e7b166cc524baa99e39482c518828c2),(494,p 0x3e7b1664b524baa99e39482c518828c2),(247,p 0x3663165cb524aa679a314824418820c2)] ?_
  decide +kernel

theorem step3704 : Forces 16 158 11 [1,3,0,8,0,0,0,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0x1f7cc524baeaa2394834618830c2),(232,p 0x1f6cc524baa9a2394834518828c2),(233,p 0x1f6cb524baa99e39482c518828c2),(465,p 0x195cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step1508 : Forces 16 158 10 [1,3,0,8,0,0,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step3696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3697⟩, True.intro⟩, step3698⟩, step3699⟩, step3700⟩, step3701⟩, True.intro⟩, step3702⟩, step3703⟩, step3704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step791 : Forces 16 158 9 [1,3,0,8,0,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step1499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1500⟩, True.intro⟩, step1501⟩, step1502⟩, step1503⟩, step1504⟩, True.intro⟩, step1505⟩, step1506⟩, step1507⟩, step1508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1509 : Forces 16 158 10 [1,3,0,0,8,0,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524baea92628f34618830c2),(4,p 0x1f7df6cc524baa990628f34518828c2),(4,p 0x1f7d95cb524aa688e628b24418820c2),(2,p 0x1f657294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step3705 : Forces 16 158 11 [1,3,9,0,8,0,0,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925d754931478c41862083102),(4,p 0xfbefb662925d54c831478c41852082902),(4,p 0xfbecae5a9255344731458841842082102),(2,p 0xfb2b94a5113c63182108)] ?_
  decide +kernel

theorem step3706 : Forces 16 158 11 [1,3,9,10,8,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7df31492ebaa498a1cc40c61863083182),(4,p 0x1f7df6cc524baa99062873103186),(4,p 0x7df6572d492a9a2398a),(2,p 0x7d95ca52889e318c)] ?_
  decide +kernel

theorem step3707 : Forces 16 158 11 [1,3,9,0,8,10,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(242,p 0x7df7df35492ea94730939478c41862083102),(484,p 0x7df7db31492ea92730939478c41862083102),(80,p 0x3ecb2a94a4933c73982108),(484,p 0x3ecaea94a4933c73982108),(323,p 0x1b657294a2639ce),(322,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step8069 : Forces 16 158 12 [1,3,9,0,8,0,10,0,6,0,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step8070 : Forces 16 158 12 [1,3,9,11,8,0,10,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step8071 : Forces 16 158 12 [1,3,9,0,8,11,10,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(153,p 0x3efbef9ca4992d0714830a41478e41872083902),(534,p 0x3efbed98a497290712830941478c41862083102),(611,p 0xfb2baa52924c841c2108),(687,p 0x6cc6305294)] ?_
  decide +kernel

theorem step8072 : Forces 16 158 12 [1,3,9,0,8,0,10,11,6,0,0,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3efbec98a48b5205a8e4c931478c41862083102),(6,p 0x3efbec98a48b520528e4c931468a41852082902),(1,p 0x3efb2c96a48b520528e4c931468a41852082902),(2,p 0x3efb2c96a48b520528e4c731458a41852082902),(1,p 0x1f7d95cb524529044731458841842082102),(3,p 0xfb2b94a5063182108),(4,p 0x6d95ca528318c)] ?_
  decide +kernel

theorem step8073 : Forces 16 158 12 [1,3,9,0,8,0,10,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x3efbe7ad43d69325a0e54a31478e41872083902),(494,p 0x3efb262d42d692a520e44731468a41852082902),(247,p 0x3efb25ad42d692a4a0e3c731458a41842082102),(123,p 0x7d92d6b1084063182108),(1482,p 0x36c96b588420318c)] ?_
  decide +kernel

theorem step8074 : Forces 16 158 12 [1,3,9,0,8,0,10,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x3ef9ec59b31492e5a0e4c931478c41862083102),(162,p 0x3ef9ec59b31492e520e4c831478c41862083102),(645,p 0x3ef9ec59931492e520e4c831468a41852082902),(806,p 0x1ad68a528318c),(161,p 0x6b5a)] ?_
  decide +kernel

theorem step8075 : Forces 16 158 12 [1,3,9,0,8,0,10,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 10002 [(44,p 0x3e7b587df3d49325a0e54a31478e41872083902),(133,p 0x3e7b587db31492e520e54931478c41862083102),(841,p 0x3e7b587d931492a520e4c831468a41852082902),(177,p 0xd6b4b94a508420318c),(265,p 0x1ad68a528318c),(177,p 0xa528318c)] ?_
  decide +kernel

theorem step8076 : Forces 16 158 12 [1,3,9,0,8,0,10,0,6,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step3708 : Forces 16 158 11 [1,3,9,0,8,0,10,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8070⟩, True.intro⟩, step8071⟩, True.intro⟩, step8072⟩, True.intro⟩, step8073⟩, step8074⟩, step8075⟩, step8076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3709 : Forces 16 158 11 [1,3,9,0,8,0,0,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(29,p 0x7df7df354918a41754a31478c41862083102),(102,p 0x7df7db314916a41554931478c41862083102),(159,p 0x7df7db314916a4154c931478c41852082902),(102,p 0x7df7d9314916a4154c931478c41852082902),(189,p 0x7df7d9314916a4154c931468a41852082902),(261,p 0x7df7d9314916a4154c831468a41852082902),(116,p 0x7df6592d4916a41544731458a41852082902),(450,p 0x3ecaea94a48f3463142108)] ?_
  decide +kernel

theorem step3710 : Forces 16 158 11 [1,3,9,0,8,0,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5913c63182108)] ?_
  decide +kernel

theorem step3711 : Forces 16 158 11 [1,3,9,0,8,0,0,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x7df3d8b3262925d54c831468c41852082902),(1,p 0x6b5a294a1e318c)] ?_
  decide +kernel

theorem step3712 : Forces 16 158 11 [1,3,9,0,8,0,0,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 10003 [(96,p 0x7cf6b0fbe7a9265754931478c41862083102),(143,p 0x7cf6b0fb662925d54c931478c41862083102),(383,p 0x7cf6b0fb262925554c831468a41852082902),(383,p 0x7cf6b0cb25a9255344731468a41852082902),(48,p 0x1ad69754a52489e318c),(1291,p 0x6b5a5ca52889e318c),(48,p 0x6b5a294a1e318c),(48,p 0x294a1e318c)] ?_
  decide +kernel

theorem step3713 : Forces 16 158 11 [1,3,9,0,8,0,0,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5113c63182108)] ?_
  decide +kernel

theorem step1510 : Forces 16 158 10 [1,3,9,0,8,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3706⟩, True.intro⟩, step3707⟩, step3708⟩, step3709⟩, True.intro⟩, step3710⟩, step3711⟩, step3712⟩, step3713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1511 : Forces 16 158 10 [1,3,0,9,8,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(60,p 0xfbefbe6a9265754a31449883c718838c2),(121,p 0xfbefbe62925d7549314398834618830c2),(602,p 0xfbefb662925d54c8314398834518828c2),(181,p 0xfbecae5a9255544731431882c518828c2),(120,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step1512 : Forces 16 158 10 [1,3,0,0,8,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 196 [(5,p 0xfbefbe6a925d528e612728f34618830c2),(3,p 0xfbefb662925d528e612728f34618830c2),(4,p 0xfbefb662925d524e612728f34518828c2),(1,p 0xfbefb662925d524e610728f2c518828c2),(3,p 0xfbefb262925d524e610728f2c518828c2),(8,p 0x7d95d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step3714 : Forces 16 158 11 [1,3,0,0,8,0,9,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

end Pure16L158
