import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9522 : Forces 16 158 12 [1,3,0,0,0,8,10,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15289 : Forces 16 158 13 [1,3,11,0,0,8,10,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step15290 : Forces 16 158 13 [1,3,11,12,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x1f7cf62cd98a49729071283111ca40c51862883142),(371,p 0x1f7cf62cd98a497290712830f1ca40c51852882942),(370,p 0x3ed98c5972d49264a0e21061a2948),(370,p 0x7d9318b2e52924c841c294a)] ?_
  decide +kernel

theorem step15291 : Forces 16 158 13 [1,3,11,0,12,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a497290712830941478c41862082902),(1,p 0x1f64c62cb94a4894202108)] ?_
  decide +kernel

theorem step15292 : Forces 16 158 13 [1,3,11,0,0,8,10,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(392,p 0x1f7cf62cd98a48b5205a8e29462678c41862083102),(392,p 0xfbe7b1664c5245a9029472268a41852082902),(196,p 0x3ed98c59729491a48841842082102),(589,p 0xfb263162d4a162108)] ?_
  decide +kernel

theorem step15293 : Forces 16 158 13 [1,3,11,0,0,8,10,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step15294 : Forces 16 158 13 [1,3,11,0,0,8,10,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step15295 : Forces 16 158 13 [1,3,11,0,0,8,10,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step9523 : Forces 16 158 12 [1,3,11,0,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step15289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15290⟩, step15291⟩, True.intro⟩, True.intro⟩, step15292⟩, True.intro⟩, step15293⟩, True.intro⟩, step15294⟩, step15295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15296 : Forces 16 158 13 [1,3,0,11,0,8,10,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290626394834618830c2),(4,p 0x3ef9ec59b31492e520e250622394834518828c2),(4,p 0x3ef98c5972d492a4a0e21061e294824418820c2),(2,p 0x1f318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15297 : Forces 16 158 13 [1,3,12,11,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x1f7cf62cd98a49729071283111ca40c51862883142),(371,p 0x1f7cf62cd98a497290712830f1ca40c51852882942),(370,p 0x3ed98c5972d49264a0e21061a2948),(370,p 0x7d9318b2e52924c841c294a)] ?_
  decide +kernel

theorem step15298 : Forces 16 158 13 [1,3,0,11,12,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(272,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(125,p 0xfbe7b166cc524b968389418420a34518828c2),(239,p 0xfbe7b166cc524b948389418420a34518828c2),(14,p 0xfbe7b1664c524b948389418420a34518828c2),(110,p 0xfbe7b1664b524b948389418420a2c518828c2),(15,p 0x7df3d8b325a925c941c4a0c2c418820c2),(90,p 0x7df398b2e5a924c941c4a0c24418820c2),(49,p 0x7d9318b2e5a924c841c420c24418820c2),(11,p 0x3ec98c5972d4926420e24418820c2),(136,p 0x3ec98c5972d4926420e24318818c2),(37,p 0xfb263162d4a22420e24318818c2),(12,p 0x3ec98c58b528421024318818c2),(73,p 0xf98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step15299 : Forces 16 158 13 [1,3,0,11,0,8,10,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(231,p 0x1f7cf62cf9aa48c5205a8e2d462641483c618830c2),(448,p 0xfbe7b1664b5245a9029472239482c518828c2),(170,p 0x7df3d8b325a922d481e314824418820c2),(324,p 0x3ed98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step15300 : Forces 16 158 13 [1,3,0,11,0,8,10,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step15301 : Forces 16 158 13 [1,3,0,11,0,8,10,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step19059 : Forces 16 158 14 [1,3,0,11,0,8,10,0,9,0,6,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19060 : Forces 16 158 14 [1,3,13,11,0,8,10,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 12 14 17 ?_
  decide +kernel

theorem step19061 : Forces 16 158 14 [1,3,0,11,13,8,10,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19062 : Forces 16 158 14 [1,3,0,11,0,8,10,13,9,0,6,0,12,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19063 : Forces 16 158 14 [1,3,0,11,0,8,10,0,9,13,6,0,12,5,2] [] Required := by
  refine collision 9 11 12 15 19 ?_
  decide +kernel

theorem step19064 : Forces 16 158 14 [1,3,0,11,0,8,10,0,9,0,6,13,12,5,2] [] Required := by
  refine collision 10 12 12 15 19 ?_
  decide +kernel

theorem step15302 : Forces 16 158 13 [1,3,0,11,0,8,10,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step19059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19060⟩, True.intro⟩, step19061⟩, True.intro⟩, True.intro⟩, step19062⟩, True.intro⟩, step19063⟩, True.intro⟩, step19064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9524 : Forces 16 158 12 [1,3,0,11,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step15296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15297⟩, True.intro⟩, step15298⟩, True.intro⟩, True.intro⟩, step15299⟩, True.intro⟩, step15300⟩, True.intro⟩, step15301⟩, step15302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9525 : Forces 16 158 12 [1,3,0,0,11,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(511,p 0x3ef9ec59f31492e5a0e290612828f34618830c2),(171,p 0x3ef9ec59b31492e520e250612828f34618830c2),(113,p 0x3ef9ec5992d492a4a0e250610828d2c418820c2),(114,p 0x3ec98c58b52899083891c318818c2),(227,p 0x3e6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step9526 : Forces 16 158 12 [1,3,0,0,0,8,10,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(427,p 0x3ef9ec59b314916a40b51c528c4cf34618830c2),(86,p 0x3ef9ec59b314916a40b51c528c4cf2c518828c2),(256,p 0xfbe7b1664b5245a903cd24418820c2),(257,p 0xfbe6b165cb52452903cd24418820c2),(256,p 0x7d9318b2e529234924318818c2)] ?_
  decide +kernel

theorem step9527 : Forces 16 158 12 [1,3,0,0,0,8,10,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ef9ec58f6287b1264c41c5a0c4d13c718838c2),(128,p 0xfb2631654941c420c34924418820c2),(513,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step9528 : Forces 16 158 12 [1,3,0,0,0,8,10,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 122 [(1,p 0x3e7b583dab3e62925cb41c520c4cf34618830c2),(9,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(2,p 0x3e7b583dab3662925c941c4a0c3cb24418820c2)] ?_
  decide +kernel

theorem step9529 : Forces 16 158 12 [1,3,0,0,0,8,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step4402 : Forces 16 158 11 [1,3,0,0,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9523⟩, step9524⟩, step9525⟩, True.intro⟩, True.intro⟩, step9526⟩, True.intro⟩, step9527⟩, True.intro⟩, step9528⟩, step9529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9530 : Forces 16 158 12 [1,3,0,0,0,8,0,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9531 : Forces 16 158 12 [1,3,11,0,0,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ec599314916a41524e62268c41852082902),(834,p 0x7d9318b2e52924473986922106)] ?_
  decide +kernel

theorem step9532 : Forces 16 158 12 [1,3,0,11,0,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(21,p 0x3ef9ec59f354918a4172ce626414834618830c2),(533,p 0x3ef9ec59b314916a41728e622394834618830c2),(391,p 0x3ef9ec5992d4916a41324e61e31482c418820c2),(102,p 0x3ed98c5972d4914a41320e61a314824418820c2),(41,p 0xd6b439ce)] ?_
  decide +kernel

theorem step9533 : Forces 16 158 12 [1,3,0,0,11,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step9534 : Forces 16 158 12 [1,3,0,0,0,8,11,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step9535 : Forces 16 158 12 [1,3,0,0,0,8,0,10,9,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(57,p 0x3ef9ec58f6287b1235882e59cc4cf34618830c2),(510,p 0x1f7cf62c7b1431892e51cc4cf34618830c2),(56,p 0x1f7cf62c7b1431892e51cc44f34618830c2),(284,p 0x7df318b2641cc3cb24418820c2),(198,p 0x7cc63039ce2c91c318818c2),(226,p 0x1218c6)] ?_
  decide +kernel

theorem step9536 : Forces 16 158 12 [1,3,0,0,0,8,0,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3e7b583dab3e62922d482e51cc4cf34618830c2),(7,p 0x3e7b583dab3662922d482a49cc44f34518828c2),(2,p 0x3e7b583dab3262922d482649cc3cb24418820c2),(3,p 0x739c18c6)] ?_
  decide +kernel

theorem step15303 : Forces 16 158 13 [1,3,0,0,0,8,0,10,9,0,6,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15304 : Forces 16 158 13 [1,3,12,0,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step19065 : Forces 16 158 14 [1,3,0,12,0,8,0,10,9,0,6,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19066 : Forces 16 158 14 [1,3,13,12,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step19067 : Forces 16 158 14 [1,3,0,12,13,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step19068 : Forces 16 158 14 [1,3,0,12,0,8,13,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19069 : Forces 16 158 14 [1,3,0,12,0,8,0,10,9,13,6,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step19070 : Forces 16 158 14 [1,3,0,12,0,8,0,10,9,0,6,13,11,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step15305 : Forces 16 158 13 [1,3,0,12,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step19065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19066⟩, True.intro⟩, step19067⟩, True.intro⟩, step19068⟩, True.intro⟩, True.intro⟩, step19069⟩, True.intro⟩, step19070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15306 : Forces 16 158 13 [1,3,0,0,12,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(250,p 0xf9ec59f354918a41728e612728f34618830c2),(250,p 0xf9ec59b314916a41728e612728f34618830c2),(167,p 0xf9ec599314916a41524e612728f2c518828c2),(166,p 0xf9ec5992d4916a41324e610728d2c518828c2),(334,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step15307 : Forces 16 158 13 [1,3,0,0,0,8,12,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(272,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(136,p 0x7cf62cc96a48b520528e44f2c518828c2),(136,p 0x7cf62cc96a48b520528e44d24418820c2),(612,p 0x3e6b165cb52452903cd24418820c2),(341,p 0xc6305a943491c318818c2)] ?_
  decide +kernel

theorem step15308 : Forces 16 158 13 [1,3,0,0,0,8,0,10,9,12,6,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step15309 : Forces 16 158 13 [1,3,0,0,0,8,0,10,9,0,6,12,11,5,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step9537 : Forces 16 158 12 [1,3,0,0,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step15303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15304⟩, step15305⟩, step15306⟩, True.intro⟩, step15307⟩, True.intro⟩, True.intro⟩, step15308⟩, True.intro⟩, step15309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4403 : Forces 16 158 11 [1,3,0,0,0,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9531⟩, step9532⟩, step9533⟩, True.intro⟩, step9534⟩, True.intro⟩, True.intro⟩, step9535⟩, True.intro⟩, step9536⟩, step9537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4404 : Forces 16 158 11 [1,3,0,0,0,8,0,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(114,p 0x7df3d8b1ec50f624cae59cc4d13c718838c2),(190,p 0x7df3d8b1ec50f624cae59cc4cf3c618830c2),(114,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(190,p 0x7df3d8b1ec50c624bae51cc44f34618830c2),(38,p 0x3ef98c58c628baa49cc3cd24418820c2),(191,p 0x1f64c62caa639cc34b24418820c2),(266,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4405 : Forces 16 158 11 [1,3,0,0,0,8,0,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(34,p 0x7cf6b07b567cf524cb259cc4cf3c618830c2),(11,p 0x7cf6b07b566cc524baa49cc4cf34518828c2),(762,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(11,p 0x7cf6b07b5664c524baa49cc44d24418820c2),(159,p 0x7cf6b07b5664c524baa49cc3cd24418820c2),(57,p 0x1f35ac14a513447398314a1c318818c2),(171,p 0x739c18c6)] ?_
  decide +kernel

theorem step9538 : Forces 16 158 12 [1,3,0,0,0,8,0,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step9539 : Forces 16 158 12 [1,3,11,0,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step15310 : Forces 16 158 13 [1,3,0,11,0,8,0,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15311 : Forces 16 158 13 [1,3,12,11,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step15312 : Forces 16 158 13 [1,3,0,11,12,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19071 : Forces 16 158 14 [1,3,0,11,0,8,12,0,9,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19072 : Forces 16 158 14 [1,3,13,11,0,8,12,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19073 : Forces 16 158 14 [1,3,0,11,13,8,12,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step21110 : Forces 16 158 15 [1,3,0,11,0,8,12,13,9,0,6,0,10,5,2] [14] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step21111 : Forces 16 158 15 [1,3,14,11,0,8,12,13,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step21112 : Forces 16 158 15 [1,3,0,11,14,8,12,13,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step21113 : Forces 16 158 15 [1,3,0,11,0,8,12,13,9,14,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step21114 : Forces 16 158 15 [1,3,0,11,0,8,12,13,9,0,6,14,10,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step19074 : Forces 16 158 14 [1,3,0,11,0,8,12,13,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step21110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21111⟩, True.intro⟩, step21112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21113⟩, True.intro⟩, step21114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19075 : Forces 16 158 14 [1,3,0,11,0,8,12,0,9,13,6,0,10,5,2] [] Required := by
  refine priced 10001 [(250,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(250,p 0x7cf62c7b143d89325a0e2d062641483c618830c2),(167,p 0x1b318b2a4a0e21061a294824418820c2),(333,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step19076 : Forces 16 158 14 [1,3,0,11,0,8,12,0,9,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15313 : Forces 16 158 13 [1,3,0,11,0,8,12,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19072⟩, True.intro⟩, step19073⟩, True.intro⟩, True.intro⟩, step19074⟩, True.intro⟩, step19075⟩, True.intro⟩, step19076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19077 : Forces 16 158 14 [1,3,0,11,0,8,0,12,9,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19078 : Forces 16 158 14 [1,3,13,11,0,8,0,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19079 : Forces 16 158 14 [1,3,0,11,13,8,0,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19080 : Forces 16 158 14 [1,3,0,11,0,8,13,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19081 : Forces 16 158 14 [1,3,0,11,0,8,0,12,9,13,6,0,10,5,2] [] Required := by
  refine priced 10005 [(230,p 0x7cf62c7b14358918c4172ce626414834618830c2),(345,p 0x3e7b163d8a18c49728e626394834618830c2),(345,p 0xf9ac59320e61a314824418820c2),(344,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step19082 : Forces 16 158 14 [1,3,0,11,0,8,0,12,9,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15314 : Forces 16 158 13 [1,3,0,11,0,8,0,12,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19078⟩, True.intro⟩, step19079⟩, True.intro⟩, step19080⟩, True.intro⟩, True.intro⟩, step19081⟩, True.intro⟩, step19082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15315 : Forces 16 158 13 [1,3,0,11,0,8,0,0,9,12,6,0,10,5,2] [] Required := by
  refine priced 10003 [(333,p 0xf9ec58f6286b125d728e626394834618830c2),(334,p 0xf9ec58f62863125d728e622394834618830c2),(333,p 0x3663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step15316 : Forces 16 158 13 [1,3,0,11,0,8,0,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9540 : Forces 16 158 12 [1,3,0,11,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15311⟩, True.intro⟩, step15312⟩, True.intro⟩, step15313⟩, step15314⟩, True.intro⟩, step15315⟩, True.intro⟩, step15316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9541 : Forces 16 158 12 [1,3,0,0,11,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10004 [(435,p 0x1f3d8b3e62925d728e612728f34618830c2),(261,p 0x1f3d8b3662925d524e612728f34618830c2),(87,p 0x1f3d8b325a925d324e610728d2c418820c2),(347,p 0x3263162d4a2678e73091c318818c2)] ?_
  decide +kernel

theorem step15317 : Forces 16 158 13 [1,3,0,0,0,8,11,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15318 : Forces 16 158 13 [1,3,12,0,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step19083 : Forces 16 158 14 [1,3,0,12,0,8,11,0,9,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19084 : Forces 16 158 14 [1,3,13,12,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19085 : Forces 16 158 14 [1,3,0,12,13,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19086 : Forces 16 158 14 [1,3,0,12,0,8,11,13,9,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step19087 : Forces 16 158 14 [1,3,0,12,0,8,11,0,9,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step19088 : Forces 16 158 14 [1,3,0,12,0,8,11,0,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step15319 : Forces 16 158 13 [1,3,0,12,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19084⟩, True.intro⟩, step19085⟩, True.intro⟩, True.intro⟩, step19086⟩, True.intro⟩, step19087⟩, True.intro⟩, step19088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19089 : Forces 16 158 14 [1,3,0,0,12,8,11,0,9,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19090 : Forces 16 158 14 [1,3,13,0,12,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19091 : Forces 16 158 14 [1,3,0,13,12,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19092 : Forces 16 158 14 [1,3,0,0,12,8,11,13,9,0,6,0,10,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f34518828c2),(217,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step19093 : Forces 16 158 14 [1,3,0,0,12,8,11,0,9,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step19094 : Forces 16 158 14 [1,3,0,0,12,8,11,0,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step15320 : Forces 16 158 13 [1,3,0,0,12,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19090⟩, step19091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19092⟩, True.intro⟩, step19093⟩, True.intro⟩, step19094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15321 : Forces 16 158 13 [1,3,0,0,0,8,11,12,9,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(272,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(136,p 0x7cf62cc96a48b520528e44f2c518828c2),(136,p 0x7cf62cc96a48b520528e44d24418820c2),(612,p 0x3e6b165cb52452903cd24418820c2),(341,p 0xc6305a943491c318818c2)] ?_
  decide +kernel

theorem step15322 : Forces 16 158 13 [1,3,0,0,0,8,11,0,9,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(215,p 0xf9ec58f6287b1264b41c5a0c4d134618830c2),(430,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(108,p 0x318c26420e2c91c318818c2),(645,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step15323 : Forces 16 158 13 [1,3,0,0,0,8,11,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step9542 : Forces 16 158 12 [1,3,0,0,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15318⟩, step15319⟩, step15320⟩, True.intro⟩, True.intro⟩, step15321⟩, True.intro⟩, step15322⟩, True.intro⟩, step15323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15324 : Forces 16 158 13 [1,3,0,0,0,8,0,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15325 : Forces 16 158 13 [1,3,12,0,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step19095 : Forces 16 158 14 [1,3,0,12,0,8,0,11,9,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19096 : Forces 16 158 14 [1,3,13,12,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19097 : Forces 16 158 14 [1,3,0,12,13,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step19098 : Forces 16 158 14 [1,3,0,12,0,8,13,11,9,0,6,0,10,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19099 : Forces 16 158 14 [1,3,0,12,0,8,0,11,9,13,6,0,10,5,2] [] Required := by
  refine priced 10005 [(230,p 0x7cf62c7b14358918c4172ce626414834618830c2),(345,p 0x3e7b163d8a18c49728e626394834618830c2),(345,p 0xf9ac59320e61a314824418820c2),(344,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step19100 : Forces 16 158 14 [1,3,0,12,0,8,0,11,9,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15326 : Forces 16 158 13 [1,3,0,12,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19096⟩, True.intro⟩, step19097⟩, True.intro⟩, step19098⟩, True.intro⟩, True.intro⟩, step19099⟩, True.intro⟩, step19100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15327 : Forces 16 158 13 [1,3,0,0,12,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step15328 : Forces 16 158 13 [1,3,0,0,0,8,12,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step15329 : Forces 16 158 13 [1,3,0,0,0,8,0,11,9,12,6,0,10,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15330 : Forces 16 158 13 [1,3,0,0,0,8,0,11,9,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9543 : Forces 16 158 12 [1,3,0,0,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15325⟩, step15326⟩, step15327⟩, True.intro⟩, step15328⟩, True.intro⟩, True.intro⟩, step15329⟩, True.intro⟩, step15330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9544 : Forces 16 158 12 [1,3,0,0,0,8,0,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step9545 : Forces 16 158 12 [1,3,0,0,0,8,0,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 10 12 12 15 17 ?_
  decide +kernel

theorem step4406 : Forces 16 158 11 [1,3,0,0,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step9538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9539⟩, step9540⟩, step9541⟩, True.intro⟩, step9542⟩, step9543⟩, True.intro⟩, step9544⟩, True.intro⟩, step9545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1686 : Forces 16 158 10 [1,3,0,0,0,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(127,p 0xfbe7b163d8a3ecae59cc4d13c718838c2),(28,p 0xfbe7b163d8a3acae59cc44f34618830c2),(534,p 0xfbe7b163d8a32bae51cc44f34618830c2),(28,p 0x7d9318b2e9a239cc34924418820c2),(42,p 0x1f318c2a8a239cc2c91c318818c2),(310,p 0x1f318c2a89e39cc2c91c318818c2),(42,p 0x7cc6309a278e73091c318818c2),(28,p 0x6b5a44739c2108)] ?_
  decide +kernel

theorem step1687 : Forces 16 158 10 [1,3,0,0,0,8,0,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 9999 [(71,p 0xf9ed60f6acfb6cae51cc4cf34618830c2),(24,p 0xf9ed60f6acfb2cae51cc4cf34618830c2),(72,p 0xf9ed60f6acfb2bae51cc4cf34618830c2),(23,p 0xf9ed60f6acfb2bae51cc44f34618830c2),(572,p 0xf9ed60f6acdb2baa49cc44f34518828c2),(71,p 0xf9ed60f6accb2aa649cc44d24418820c2),(72,p 0xf9ed60f6accaeaa649cc44b24418820c2),(71,p 0xf9ed60f6accaeaa649cc3cb24418820c2),(95,p 0x2a9a278e73091c318818c2)] ?_
  decide +kernel

theorem step4407 : Forces 16 158 11 [1,3,0,0,0,8,0,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cfb2bae51cc4cf34618830c2),(4,p 0x7cf62cdb2baa49cc44f34518828c2),(4,p 0x7cc62cbaeaa641cc3cb24418820c2),(2,p 0x318c2a9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4408 : Forces 16 158 11 [1,3,10,0,0,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

end Pure16L158
