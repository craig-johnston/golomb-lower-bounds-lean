import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88090 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,0,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step88091 : Forces 17 181 15 [1,3,14,0,0,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step108828 : Forces 17 181 16 [1,3,0,14,0,10,8,0,9,0,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108829 : Forces 17 181 16 [1,3,15,14,0,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step108830 : Forces 17 181 16 [1,3,0,14,15,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10c283166cc524b96838a4184a0a3c618830c2)] ?_
  decide +kernel

theorem step108831 : Forces 17 181 16 [1,3,0,14,0,10,8,15,9,0,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(286,p 0x2185062cd98a48c5205a8e294626414834618830c2),(95,p 0x2185062cc98a48b5205a8e294626394834618830c2),(857,p 0x85d318b325a9229481e314824418820c2),(95,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step137195 : Forces 17 181 17 [1,3,0,14,0,10,8,0,9,15,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137196 : Forces 17 181 17 [1,3,16,14,0,10,8,0,9,15,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step161280 : Forces 17 181 18 [1,3,0,14,16,10,8,0,9,15,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161281 : Forces 17 181 18 [1,3,17,14,16,10,8,0,9,15,12,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 34 ?_
  decide +kernel

theorem step161282 : Forces 17 181 18 [1,3,0,14,16,10,8,17,9,15,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step177123 : Forces 17 181 20 [1,3,0,14,16,10,8,0,9,15,12,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177124 : Forces 17 181 20 [1,3,19,14,16,10,8,0,9,15,12,17,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 53 ?_
  decide +kernel

theorem step177125 : Forces 17 181 20 [1,3,0,14,16,10,8,19,9,15,12,17,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step177126 : Forces 17 181 20 [1,3,0,14,16,10,8,0,9,15,12,17,19,6,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step173603 : Forces 17 181 19 [1,3,0,14,16,10,8,0,9,15,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161283 : Forces 17 181 18 [1,3,0,14,16,10,8,0,9,15,12,17,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step173603
  decide +kernel

theorem step161284 : Forces 17 181 18 [1,3,0,14,16,10,8,0,9,15,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137197 : Forces 17 181 17 [1,3,0,14,16,10,8,0,9,15,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161283⟩, step161284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137198 : Forces 17 181 17 [1,3,0,14,0,10,8,16,9,15,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step161285 : Forces 17 181 18 [1,3,0,14,0,10,8,0,9,15,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161286 : Forces 17 181 18 [1,3,17,14,0,10,8,0,9,15,12,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step161287 : Forces 17 181 18 [1,3,0,14,17,10,8,0,9,15,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step161288 : Forces 17 181 18 [1,3,0,14,0,10,8,17,9,15,12,16,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42835839ab2239482c518828c2),(666,p 0x2135ac1e314824418820c2)] ?_
  decide +kernel

theorem step161289 : Forces 17 181 18 [1,3,0,14,0,10,8,0,9,15,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137199 : Forces 17 181 17 [1,3,0,14,0,10,8,0,9,15,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161286⟩, True.intro⟩, step161287⟩, True.intro⟩, True.intro⟩, step161288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137200 : Forces 17 181 17 [1,3,0,14,0,10,8,0,9,15,12,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step108832 : Forces 17 181 16 [1,3,0,14,0,10,8,0,9,15,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137196⟩, True.intro⟩, step137197⟩, True.intro⟩, True.intro⟩, step137198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137199⟩, step137200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137201 : Forces 17 181 17 [1,3,0,14,0,10,8,0,9,0,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step137202 : Forces 17 181 17 [1,3,16,14,0,10,8,0,9,0,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step137203 : Forces 17 181 17 [1,3,0,14,16,10,8,0,9,0,12,15,0,6,5,2] [] Required := by
  refine priced 10005 [(217,p 0x10a0d6106acd98a4972d0714830941442083c718838c2),(218,p 0x10a0d6106acd98a4972d0714830941442083c618830c2),(435,p 0x8506b0735664c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step137204 : Forces 17 181 17 [1,3,0,14,0,10,8,16,9,0,12,15,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48b5205a8e294626414834618830c2),(967,p 0x2139ac325a9229481e314824418820c2),(323,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step161290 : Forces 17 181 18 [1,3,0,14,0,10,8,0,9,16,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161291 : Forces 17 181 18 [1,3,17,14,0,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step161292 : Forces 17 181 18 [1,3,0,14,17,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161293 : Forces 17 181 18 [1,3,0,14,0,10,8,17,9,16,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step161294 : Forces 17 181 18 [1,3,0,14,0,10,8,0,9,16,12,15,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step137205 : Forces 17 181 17 [1,3,0,14,0,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161291⟩, True.intro⟩, step161292⟩, True.intro⟩, True.intro⟩, step161293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137206 : Forces 17 181 17 [1,3,0,14,0,10,8,0,9,0,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step108833 : Forces 17 181 16 [1,3,0,14,0,10,8,0,9,0,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137202⟩, True.intro⟩, step137203⟩, True.intro⟩, True.intro⟩, step137204⟩, True.intro⟩, step137205⟩, True.intro⟩, True.intro⟩, step137206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108834 : Forces 17 181 16 [1,3,0,14,0,10,8,0,9,0,12,0,15,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x109cc5992d492a4a0e25061e314824418820c2),(834,p 0xd98c5972d49264a0e21061e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step88092 : Forces 17 181 15 [1,3,0,14,0,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108829⟩, True.intro⟩, step108830⟩, True.intro⟩, True.intro⟩, step108831⟩, True.intro⟩, step108832⟩, True.intro⟩, step108833⟩, step108834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108835 : Forces 17 181 16 [1,3,0,0,14,10,8,0,9,0,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step108836 : Forces 17 181 16 [1,3,15,0,14,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step108837 : Forces 17 181 16 [1,3,0,15,14,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine priced 10005 [(217,p 0x2185062cd98a4972d0714830941442083c718838c2),(218,p 0x2185062cd98a4972d0714830941442083c618830c2),(435,p 0x10c2731664c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108838 : Forces 17 181 16 [1,3,0,0,14,10,8,15,9,0,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step108839 : Forces 17 181 16 [1,3,0,0,14,10,8,0,9,15,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step137207 : Forces 17 181 17 [1,3,0,0,14,10,8,0,9,0,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step137208 : Forces 17 181 17 [1,3,16,0,14,10,8,0,9,0,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step137209 : Forces 17 181 17 [1,3,0,16,14,10,8,0,9,0,12,15,0,6,5,2] [] Required := by
  refine priced 10005 [(217,p 0x10a0d6106acd98a4972d0714830941442083c718838c2),(218,p 0x10a0d6106acd98a4972d0714830941442083c618830c2),(435,p 0x8506b0735664c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step137210 : Forces 17 181 17 [1,3,0,0,14,10,8,16,9,0,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step161295 : Forces 17 181 18 [1,3,0,0,14,10,8,0,9,16,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161296 : Forces 17 181 18 [1,3,17,0,14,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177127 : Forces 17 181 20 [1,3,0,17,14,10,8,0,9,16,12,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177891 : Forces 17 181 21 [1,3,19,17,14,10,8,0,9,16,12,15,0,6,5,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a),(4,p 0x2141ac20d58d6a8b96838a418420a),(12,p 0x2141ac1cd58d6a8b948389418420a),(8,p 0x426b5854941c420c),(4,p 0x35ad22420e),(2,p 0xd6b44210)] ?_
  decide +kernel

theorem step177892 : Forces 17 181 21 [1,3,19,17,14,10,8,20,9,16,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 28 ?_
  decide +kernel

theorem step177893 : Forces 17 181 21 [1,3,19,17,14,10,8,0,9,16,12,15,20,6,5,2] [] Required := by
  refine collision 3 5 12 15 31 ?_
  decide +kernel

theorem step177128 : Forces 17 181 20 [1,3,19,17,14,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177129 : Forces 17 181 20 [1,3,0,17,14,10,8,19,9,16,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step177130 : Forces 17 181 20 [1,3,0,17,14,10,8,0,9,16,12,15,19,6,5,2] [] Required := by
  refine collision 4 7 12 16 32 ?_
  decide +kernel

theorem step173604 : Forces 17 181 19 [1,3,0,17,14,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161297 : Forces 17 181 18 [1,3,0,17,14,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step173604
  decide +kernel

theorem step161298 : Forces 17 181 18 [1,3,0,0,14,10,8,17,9,16,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step161299 : Forces 17 181 18 [1,3,0,0,14,10,8,0,9,16,12,15,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step137211 : Forces 17 181 17 [1,3,0,0,14,10,8,0,9,16,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161296⟩, step161297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137212 : Forces 17 181 17 [1,3,0,0,14,10,8,0,9,0,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step108840 : Forces 17 181 16 [1,3,0,0,14,10,8,0,9,0,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137208⟩, step137209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137210⟩, True.intro⟩, step137211⟩, True.intro⟩, True.intro⟩, step137212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108841 : Forces 17 181 16 [1,3,0,0,14,10,8,0,9,0,12,0,15,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0c59931492a520e250610828f34518828c2),(1,p 0x3663165ca524992838b24318818c2),(2,p 0x3263165ca524992838b1c318818c2),(1,p 0x3263165ca524990838b1c318818c2),(2,p 0xa5282108)] ?_
  decide +kernel

theorem step88093 : Forces 17 181 15 [1,3,0,0,14,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108836⟩, step108837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108838⟩, True.intro⟩, step108839⟩, True.intro⟩, step108840⟩, step108841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88094 : Forces 17 181 15 [1,3,0,0,0,10,8,14,9,0,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x430a0c59b314918a40b51c528c4d134618830c2),(741,p 0x10ba631664b52452903cd24418820c2),(370,p 0x1d64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step108842 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,14,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step108843 : Forces 17 181 16 [1,3,15,0,0,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step137213 : Forces 17 181 17 [1,3,0,15,0,10,8,0,9,14,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137214 : Forces 17 181 17 [1,3,16,15,0,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step137215 : Forces 17 181 17 [1,3,0,15,16,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step137216 : Forces 17 181 17 [1,3,0,15,0,10,8,16,9,14,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(334,p 0x10ba6316318a1e314824418820c2),(666,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step161300 : Forces 17 181 18 [1,3,0,15,0,10,8,0,9,14,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161301 : Forces 17 181 18 [1,3,17,15,0,10,8,0,9,14,12,16,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step161302 : Forces 17 181 18 [1,3,0,15,17,10,8,0,9,14,12,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step161303 : Forces 17 181 18 [1,3,0,15,0,10,8,17,9,14,12,16,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step161304 : Forces 17 181 18 [1,3,0,15,0,10,8,0,9,14,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137217 : Forces 17 181 17 [1,3,0,15,0,10,8,0,9,14,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161301⟩, True.intro⟩, step161302⟩, True.intro⟩, True.intro⟩, step161303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137218 : Forces 17 181 17 [1,3,0,15,0,10,8,0,9,14,12,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x84f62c631431892e520e25062239482c518828c2),(385,p 0x1b318b264a0e21061e314824418820c2),(128,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step108844 : Forces 17 181 16 [1,3,0,15,0,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137214⟩, True.intro⟩, step137215⟩, True.intro⟩, True.intro⟩, step137216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137217⟩, step137218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137219 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,14,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step137220 : Forces 17 181 17 [1,3,16,0,15,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step161305 : Forces 17 181 18 [1,3,0,16,15,10,8,0,9,14,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161306 : Forces 17 181 18 [1,3,17,16,15,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 33 ?_
  decide +kernel

theorem step161307 : Forces 17 181 18 [1,3,0,16,15,10,8,17,9,14,12,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step177131 : Forces 17 181 20 [1,3,0,16,15,10,8,0,9,14,12,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177132 : Forces 17 181 20 [1,3,19,16,15,10,8,0,9,14,12,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step177133 : Forces 17 181 20 [1,3,0,16,15,10,8,19,9,14,12,17,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step177134 : Forces 17 181 20 [1,3,0,16,15,10,8,0,9,14,12,17,19,6,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step173605 : Forces 17 181 19 [1,3,0,16,15,10,8,0,9,14,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161308 : Forces 17 181 18 [1,3,0,16,15,10,8,0,9,14,12,17,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step173605
  decide +kernel

theorem step161309 : Forces 17 181 18 [1,3,0,16,15,10,8,0,9,14,12,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137221 : Forces 17 181 17 [1,3,0,16,15,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161308⟩, step161309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137222 : Forces 17 181 17 [1,3,0,0,15,10,8,16,9,14,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step161310 : Forces 17 181 18 [1,3,0,0,15,10,8,0,9,14,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161311 : Forces 17 181 18 [1,3,17,0,15,10,8,0,9,14,12,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step161312 : Forces 17 181 18 [1,3,0,17,15,10,8,0,9,14,12,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step161313 : Forces 17 181 18 [1,3,0,0,15,10,8,17,9,14,12,16,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step161314 : Forces 17 181 18 [1,3,0,0,15,10,8,0,9,14,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137223 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,14,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161311⟩, step161312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137224 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,14,12,0,16,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x84f62c6b1431892e520e250610828f34518828c2),(2,p 0x64c62c990838b1c318818c2)] ?_
  decide +kernel

theorem step108845 : Forces 17 181 16 [1,3,0,0,15,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137220⟩, step137221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137223⟩, step137224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108846 : Forces 17 181 16 [1,3,0,0,0,10,8,15,9,14,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step137225 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,14,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step137226 : Forces 17 181 17 [1,3,16,0,0,10,8,0,9,14,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step161315 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,14,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161316 : Forces 17 181 18 [1,3,17,16,0,10,8,0,9,14,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step161317 : Forces 17 181 18 [1,3,0,16,17,10,8,0,9,14,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161318 : Forces 17 181 18 [1,3,0,16,0,10,8,17,9,14,12,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step161319 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,14,12,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137227 : Forces 17 181 17 [1,3,0,16,0,10,8,0,9,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161316⟩, True.intro⟩, step161317⟩, True.intro⟩, True.intro⟩, step161318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137228 : Forces 17 181 17 [1,3,0,0,16,10,8,0,9,14,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step137229 : Forces 17 181 17 [1,3,0,0,0,10,8,16,9,14,12,15,0,6,5,2] [] Required := by
  refine priced 10000 [(452,p 0x2141ac20d5906a873525513c718838c2),(113,p 0x8506b06b563cd24418820c2),(847,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step137230 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,14,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step108847 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137226⟩, step137227⟩, step137228⟩, True.intro⟩, True.intro⟩, step137229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108848 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,14,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step88095 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108843⟩, step108844⟩, step108845⟩, True.intro⟩, True.intro⟩, step108846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108847⟩, step108848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108849 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,0,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step108850 : Forces 17 181 16 [1,3,15,0,0,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step137231 : Forces 17 181 17 [1,3,0,15,0,10,8,0,9,0,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step137232 : Forces 17 181 17 [1,3,16,15,0,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step137233 : Forces 17 181 17 [1,3,0,15,16,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step137234 : Forces 17 181 17 [1,3,0,15,0,10,8,16,9,0,12,14,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48b5205a8e294626414834618830c2),(967,p 0x2139ac325a9229481e314824418820c2),(323,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step161320 : Forces 17 181 18 [1,3,0,15,0,10,8,0,9,16,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161321 : Forces 17 181 18 [1,3,17,15,0,10,8,0,9,16,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step161322 : Forces 17 181 18 [1,3,0,15,17,10,8,0,9,16,12,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step161323 : Forces 17 181 18 [1,3,0,15,0,10,8,17,9,16,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161324 : Forces 17 181 18 [1,3,0,15,0,10,8,0,9,16,12,14,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step137235 : Forces 17 181 17 [1,3,0,15,0,10,8,0,9,16,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161321⟩, True.intro⟩, step161322⟩, True.intro⟩, True.intro⟩, step161323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137236 : Forces 17 181 17 [1,3,0,15,0,10,8,0,9,0,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108851 : Forces 17 181 16 [1,3,0,15,0,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137232⟩, True.intro⟩, step137233⟩, True.intro⟩, True.intro⟩, step137234⟩, True.intro⟩, step137235⟩, True.intro⟩, True.intro⟩, step137236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137237 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,0,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step137238 : Forces 17 181 17 [1,3,16,0,15,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step161325 : Forces 17 181 18 [1,3,0,16,15,10,8,0,9,0,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step161326 : Forces 17 181 18 [1,3,17,16,15,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 33 ?_
  decide +kernel

theorem step161327 : Forces 17 181 18 [1,3,0,16,15,10,8,17,9,0,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161328 : Forces 17 181 18 [1,3,0,16,15,10,8,0,9,17,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161329 : Forces 17 181 18 [1,3,0,16,15,10,8,0,9,0,12,14,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step137239 : Forces 17 181 17 [1,3,0,16,15,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161327⟩, True.intro⟩, step161328⟩, True.intro⟩, True.intro⟩, step161329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137240 : Forces 17 181 17 [1,3,0,0,15,10,8,16,9,0,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step137241 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,16,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step137242 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,0,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step108852 : Forces 17 181 16 [1,3,0,0,15,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137238⟩, step137239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137240⟩, True.intro⟩, step137241⟩, True.intro⟩, True.intro⟩, step137242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108853 : Forces 17 181 16 [1,3,0,0,0,10,8,15,9,0,12,14,0,6,5,2] [] Required := by
  refine priced 10003 [(154,p 0x2141ac20d59b314916a40b51c528c4d134618830c2),(308,p 0x2141ac20d59b314916a40b51c528c4cf34518828c2),(461,p 0x84f6b06b5664b52452903cd24418820c2),(308,p 0xd6b452942c91c318818c2),(1384,p 0xa52859218c6)] ?_
  decide +kernel

theorem step137243 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,15,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step137244 : Forces 17 181 17 [1,3,16,0,0,10,8,0,9,15,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step161330 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,15,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161331 : Forces 17 181 18 [1,3,17,16,0,10,8,0,9,15,12,14,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 36 ?_
  decide +kernel

theorem step161332 : Forces 17 181 18 [1,3,0,16,17,10,8,0,9,15,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step161333 : Forces 17 181 18 [1,3,0,16,0,10,8,17,9,15,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161334 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,15,12,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step137245 : Forces 17 181 17 [1,3,0,16,0,10,8,0,9,15,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161331⟩, True.intro⟩, step161332⟩, True.intro⟩, True.intro⟩, step161333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137246 : Forces 17 181 17 [1,3,0,0,16,10,8,0,9,15,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step137247 : Forces 17 181 17 [1,3,0,0,0,10,8,16,9,15,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step137248 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,15,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step108854 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,15,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137244⟩, step137245⟩, step137246⟩, True.intro⟩, True.intro⟩, step137247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108855 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,0,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88096 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108850⟩, step108851⟩, step108852⟩, True.intro⟩, True.intro⟩, step108853⟩, True.intro⟩, step108854⟩, True.intro⟩, True.intro⟩, step108855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88097 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,0,12,0,14,6,5,2] [] Required := by
  refine priced 10001 [(526,p 0x21398b325a9254941c4a0c3cd24418820c2),(527,p 0x1b318b2e52924c941c420c3cb24318818c2),(1579,p 0xc98c597294922420e3491c318818c2),(526,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step71390 : Forces 17 181 14 [1,3,0,0,0,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88091⟩, step88092⟩, step88093⟩, True.intro⟩, True.intro⟩, step88094⟩, True.intro⟩, step88095⟩, True.intro⟩, step88096⟩, step88097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52655 : Forces 17 181 13 [1,3,0,0,0,10,8,0,9,0,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71390
  decide +kernel

theorem step88098 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,0,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step88099 : Forces 17 181 15 [1,3,14,0,0,10,8,0,9,0,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step88100 : Forces 17 181 15 [1,3,0,14,0,10,8,0,9,0,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(702,p 0x42835875931492a520e25062239482c518828c2),(351,p 0x4283586592d492a4a0e25061e314824418820c2),(175,p 0xd6b4b94a508420294a1c318818c2),(1053,p 0x17294a10840529418c6),(1052,p 0x2e5294)] ?_
  decide +kernel

theorem step88101 : Forces 17 181 15 [1,3,0,0,14,10,8,0,9,0,0,12,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835875931492e520e250610828f2c518828c2),(477,p 0x6b5a5d529491084091c318818c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step88102 : Forces 17 181 15 [1,3,0,0,0,10,8,14,9,0,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(370,p 0x42835885b314918a40b51c528c4d134618830c2),(124,p 0x10a0d61b64b52452903cd24418820c2),(617,p 0x109cd61964b52452903cd24418820c2),(370,p 0xd6b4caa52923491c318818c2)] ?_
  decide +kernel

theorem step108856 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,14,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step108857 : Forces 17 181 16 [1,3,15,0,0,10,8,0,9,14,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step108858 : Forces 17 181 16 [1,3,0,15,0,10,8,0,9,14,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(755,p 0x2141ac3662d431692a520e25062239482c518828c2),(377,p 0x2141ac3262d42d692a4a0e25061e314824418820c2),(189,p 0x35ad16b588420294a1c318818c2),(377,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step108859 : Forces 17 181 16 [1,3,0,0,15,10,8,0,9,14,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x2141ac3662d431692a520e250610828f2c518828c2),(527,p 0x2141ac3662d431692a520e250610828f2c418820c2),(526,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step108860 : Forces 17 181 16 [1,3,0,0,0,10,8,15,9,14,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step137249 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,14,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step137250 : Forces 17 181 17 [1,3,16,0,0,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step161335 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,14,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161336 : Forces 17 181 18 [1,3,17,16,0,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x2141ac1cd595290712830f1ca40a51852882942),(527,p 0x8506b06b5654941c4a0c3c62902946),(2105,p 0x8420294a)] ?_
  decide +kernel

theorem step161337 : Forces 17 181 18 [1,3,0,16,17,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161338 : Forces 17 181 18 [1,3,0,16,0,10,8,17,9,14,15,12,0,6,5,2] [] Required := by
  refine priced 10000 [(345,p 0x8506b0835635aa26394834618830c2),(689,p 0x2141ac1e314824418820c2),(1725,p 0x529418c6)] ?_
  decide +kernel

theorem step161339 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,14,15,12,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137251 : Forces 17 181 17 [1,3,0,16,0,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161336⟩, True.intro⟩, step161337⟩, True.intro⟩, True.intro⟩, step161338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161340 : Forces 17 181 18 [1,3,0,0,16,10,8,0,9,14,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161341 : Forces 17 181 18 [1,3,17,0,16,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177135 : Forces 17 181 20 [1,3,0,17,16,10,8,0,9,14,15,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177136 : Forces 17 181 20 [1,3,19,17,16,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step177137 : Forces 17 181 20 [1,3,0,17,16,10,8,19,9,14,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step177138 : Forces 17 181 20 [1,3,0,17,16,10,8,0,9,14,15,12,19,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc96838a4184a0a34618830c2),(4,p 0xb96838a418420a34618830c2),(12,p 0xb948389418420a34518828c2),(8,p 0x54941c420c24418820c2),(4,p 0x22420e1c318818c2),(2,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step173606 : Forces 17 181 19 [1,3,0,17,16,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161342 : Forces 17 181 18 [1,3,0,17,16,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step173606
  decide +kernel

theorem step161343 : Forces 17 181 18 [1,3,0,0,16,10,8,17,9,14,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step161344 : Forces 17 181 18 [1,3,0,0,16,10,8,0,9,14,15,12,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137252 : Forces 17 181 17 [1,3,0,0,16,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161341⟩, step161342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137253 : Forces 17 181 17 [1,3,0,0,0,10,8,16,9,14,15,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5644f24418820c2),(370,p 0x427b583cd24418820c2),(370,p 0x735a3491c318818c2),(2223,p 0x59218c6)] ?_
  decide +kernel

theorem step137254 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,14,15,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step108861 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137250⟩, step137251⟩, step137252⟩, True.intro⟩, True.intro⟩, step137253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108862 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,14,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step88103 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,14,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108857⟩, step108858⟩, step108859⟩, True.intro⟩, True.intro⟩, step108860⟩, True.intro⟩, True.intro⟩, step108861⟩, True.intro⟩, step108862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108863 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,0,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step108864 : Forces 17 181 16 [1,3,15,0,0,10,8,0,9,0,14,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step108865 : Forces 17 181 16 [1,3,0,15,0,10,8,0,9,0,14,12,0,6,5,2] [] Required := by
  refine priced 10000 [(678,p 0x2141ac1cd59931492a520e25062239482c518828c2),(339,p 0x2141ac1ad5992d492a4a0e25061e314824418820c2),(169,p 0x35ad14a508420294a1c318818c2),(1356,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step137255 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,0,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step137256 : Forces 17 181 17 [1,3,16,0,15,10,8,0,9,0,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step137257 : Forces 17 181 17 [1,3,0,16,15,10,8,0,9,0,14,12,0,6,5,2] [] Required := by
  refine priced 10005 [(217,p 0x10a0d6106acd98a4972d0714830941442083c718838c2),(218,p 0x10a0d6106acd98a4972d0714830941442083c618830c2),(435,p 0x8506b0735664c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step137258 : Forces 17 181 17 [1,3,0,0,15,10,8,16,9,0,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step137259 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,16,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step137260 : Forces 17 181 17 [1,3,0,0,15,10,8,0,9,0,14,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step108866 : Forces 17 181 16 [1,3,0,0,15,10,8,0,9,0,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137256⟩, step137257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137258⟩, True.intro⟩, step137259⟩, True.intro⟩, True.intro⟩, step137260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108867 : Forces 17 181 16 [1,3,0,0,0,10,8,15,9,0,14,12,0,6,5,2] [] Required := by
  refine priced 10003 [(154,p 0x2141ac20d59b314916a40b51c528c4d134618830c2),(308,p 0x2141ac20d59b314916a40b51c528c4cf34518828c2),(461,p 0x84f6b06b5664b52452903cd24418820c2),(308,p 0xd6b452942c91c318818c2),(1384,p 0xa52859218c6)] ?_
  decide +kernel

theorem step137261 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,15,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step137262 : Forces 17 181 17 [1,3,16,0,0,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step161345 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,15,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161346 : Forces 17 181 18 [1,3,17,16,0,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x2141ac1cd595290712830f1ca40a51852882942),(527,p 0x8506b06b5654941c4a0c3c62902946),(2105,p 0x8420294a)] ?_
  decide +kernel

theorem step177139 : Forces 17 181 20 [1,3,0,16,17,10,8,0,9,15,14,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177140 : Forces 17 181 20 [1,3,19,16,17,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 38 ?_
  decide +kernel

theorem step177141 : Forces 17 181 20 [1,3,0,16,17,10,8,19,9,15,14,12,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 43 ?_
  decide +kernel

theorem step177142 : Forces 17 181 20 [1,3,0,16,17,10,8,0,9,15,14,12,19,6,5,2] [] Required := by
  refine collision 3 7 10 14 51 ?_
  decide +kernel

theorem step173607 : Forces 17 181 19 [1,3,0,16,17,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161347 : Forces 17 181 18 [1,3,0,16,17,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step173607
  decide +kernel

theorem step161348 : Forces 17 181 18 [1,3,0,16,0,10,8,17,9,15,14,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161349 : Forces 17 181 18 [1,3,0,16,0,10,8,0,9,15,14,12,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 29 ?_
  decide +kernel

theorem step137263 : Forces 17 181 17 [1,3,0,16,0,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161346⟩, True.intro⟩, step161347⟩, True.intro⟩, True.intro⟩, step161348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137264 : Forces 17 181 17 [1,3,0,0,16,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step137265 : Forces 17 181 17 [1,3,0,0,0,10,8,16,9,15,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step137266 : Forces 17 181 17 [1,3,0,0,0,10,8,0,9,15,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step108868 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137262⟩, step137263⟩, step137264⟩, True.intro⟩, True.intro⟩, step137265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108869 : Forces 17 181 16 [1,3,0,0,0,10,8,0,9,0,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88104 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,0,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108864⟩, step108865⟩, step108866⟩, True.intro⟩, True.intro⟩, step108867⟩, True.intro⟩, step108868⟩, True.intro⟩, True.intro⟩, step108869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88105 : Forces 17 181 15 [1,3,0,0,0,10,8,0,9,0,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step71391 : Forces 17 181 14 [1,3,0,0,0,10,8,0,9,0,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88099⟩, step88100⟩, step88101⟩, True.intro⟩, True.intro⟩, step88102⟩, True.intro⟩, step88103⟩, step88104⟩, True.intro⟩, step88105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52656 : Forces 17 181 13 [1,3,0,0,0,10,8,0,9,0,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71391
  decide +kernel

theorem step52657 : Forces 17 181 13 [1,3,0,0,0,10,8,0,9,0,0,0,12,6,5,2] [] Required := by
  refine collision 5 7 12 14 18 ?_
  decide +kernel

theorem step11748 : Forces 17 181 11 [1,3,0,0,0,0,8,10,9,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(69,p 0x10c30b66292314816a3954d12c518828c2),(429,p 0x10c30b262922d4816a3954d12c518828c2),(69,p 0x10c30b262922d4816a3934cf2c518828c2),(17,p 0x10c2db25a922d4814a39344f2c518828c2),(120,p 0x10c2cb25a922d4814a39344f2c518828c2),(18,p 0x10c2cb25a922d4814a39344d24418820c2),(154,p 0x10bacb25a922d4814a3913cb24418820c2),(17,p 0x10bacb25a92294814a3913cb24418820c2),(842,p 0xdb2b94a50d2c91c318818c2),(258,p 0x195ca5286962108)] ?_
  decide +kernel

theorem step52658 : Forces 17 181 13 [1,3,0,0,0,0,8,0,9,10,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
