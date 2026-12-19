import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90170 : Forces 17 181 15 [1,3,0,9,0,0,10,0,12,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step90171 : Forces 17 181 15 [1,3,14,9,0,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c5a1314932620e5d524a41051872883942),(46,p 0x430a0c5a1314932620e55320a40e51862883142),(2,p 0x430a0c59f3149325a0e55320a40e51862883142),(78,p 0x430a0c59b31492e5a0e5511ca40c51862883142),(321,p 0x430a0c59931492e520e4d11ca40c51852882942),(379,p 0x10be631664b524a9283913c62902946),(81,p 0x85b318b325a9254941c89e2948),(308,p 0x859318b2e5a9254841c79e2948),(14,p 0x1b318c14a51121071e314a),(29,p 0x6cc630529421081a294a),(754,p 0xc630529421081a294a),(224,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step90172 : Forces 17 181 15 [1,3,0,9,14,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc59931492e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step113266 : Forces 17 181 16 [1,3,0,9,0,14,10,0,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113267 : Forces 17 181 16 [1,3,15,9,0,14,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step113268 : Forces 17 181 16 [1,3,0,9,15,14,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step143495 : Forces 17 181 17 [1,3,0,9,0,14,10,15,12,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143496 : Forces 17 181 17 [1,3,16,9,0,14,10,15,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step143497 : Forces 17 181 17 [1,3,0,9,16,14,10,15,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step143498 : Forces 17 181 17 [1,3,0,9,0,14,10,15,12,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143499 : Forces 17 181 17 [1,3,0,9,0,14,10,15,12,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step143500 : Forces 17 181 17 [1,3,0,9,0,14,10,15,12,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113269 : Forces 17 181 16 [1,3,0,9,0,14,10,15,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143496⟩, True.intro⟩, step143497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143498⟩, True.intro⟩, step143499⟩, step143500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143501 : Forces 17 181 17 [1,3,0,9,0,14,10,0,12,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143502 : Forces 17 181 17 [1,3,16,9,0,14,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ec98c59321071a2948)] ?_
  decide +kernel

theorem step166349 : Forces 17 181 18 [1,3,0,9,16,14,10,0,12,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166350 : Forces 17 181 18 [1,3,17,9,16,14,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 6 30 ?_
  decide +kernel

theorem step166351 : Forces 17 181 18 [1,3,0,9,16,14,10,17,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step166352 : Forces 17 181 18 [1,3,0,9,16,14,10,0,12,15,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step166353 : Forces 17 181 18 [1,3,0,9,16,14,10,0,12,15,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step143503 : Forces 17 181 17 [1,3,0,9,16,14,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166352⟩, step166353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166354 : Forces 17 181 18 [1,3,0,9,0,14,10,16,12,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166355 : Forces 17 181 18 [1,3,17,9,0,14,10,16,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step166356 : Forces 17 181 18 [1,3,0,9,17,14,10,16,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step166357 : Forces 17 181 18 [1,3,0,9,0,14,10,16,12,15,8,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step166358 : Forces 17 181 18 [1,3,0,9,0,14,10,16,12,15,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step143504 : Forces 17 181 17 [1,3,0,9,0,14,10,16,12,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166355⟩, True.intro⟩, step166356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166357⟩, step166358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143505 : Forces 17 181 17 [1,3,0,9,0,14,10,0,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step143506 : Forces 17 181 17 [1,3,0,9,0,14,10,0,12,15,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113270 : Forces 17 181 16 [1,3,0,9,0,14,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143502⟩, True.intro⟩, step143503⟩, True.intro⟩, True.intro⟩, step143504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143505⟩, step143506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143507 : Forces 17 181 17 [1,3,0,9,0,14,10,0,12,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step143508 : Forces 17 181 17 [1,3,16,9,0,14,10,0,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x10a0d60e6acc98a497290712830f1ca40c51852882942),(370,p 0x109ad6192d492a4a0e21061e2948),(370,p 0xe6b4b94a49321071a2948)] ?_
  decide +kernel

theorem step143509 : Forces 17 181 17 [1,3,0,9,16,14,10,0,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b968389418420a34618830c2)] ?_
  decide +kernel

theorem step166359 : Forces 17 181 18 [1,3,0,9,0,14,10,16,12,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166360 : Forces 17 181 18 [1,3,17,9,0,14,10,16,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step166361 : Forces 17 181 18 [1,3,0,9,17,14,10,16,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step166362 : Forces 17 181 18 [1,3,0,9,0,14,10,16,12,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step166363 : Forces 17 181 18 [1,3,0,9,0,14,10,16,12,0,8,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step143510 : Forces 17 181 17 [1,3,0,9,0,14,10,16,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166360⟩, True.intro⟩, step166361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166362⟩, True.intro⟩, True.intro⟩, step166363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143511 : Forces 17 181 17 [1,3,0,9,0,14,10,0,12,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143512 : Forces 17 181 17 [1,3,0,9,0,14,10,0,12,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113271 : Forces 17 181 16 [1,3,0,9,0,14,10,0,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143508⟩, True.intro⟩, step143509⟩, True.intro⟩, True.intro⟩, step143510⟩, True.intro⟩, step143511⟩, True.intro⟩, True.intro⟩, step143512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113272 : Forces 17 181 16 [1,3,0,9,0,14,10,0,12,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b31492e520e25061e39482c518828c2),(666,p 0x64c62cb96a49321071a294824418820c2)] ?_
  decide +kernel

theorem step90173 : Forces 17 181 15 [1,3,0,9,0,14,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113267⟩, True.intro⟩, step113268⟩, True.intro⟩, True.intro⟩, step113269⟩, True.intro⟩, step113270⟩, True.intro⟩, step113271⟩, step113272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90174 : Forces 17 181 15 [1,3,0,9,0,0,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(805,p 0x4309cc599314916a40a51c9a239482c518828c2),(287,p 0x216cc62cc96a48a52089e314824418820c2),(57,p 0x216cc62cc96a48a52089a294824418820c2),(115,p 0xeb263165ca52479a294824418820c2),(345,p 0x18c60a528318c)] ?_
  decide +kernel

theorem step113273 : Forces 17 181 16 [1,3,0,9,0,0,10,0,12,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step113274 : Forces 17 181 16 [1,3,15,9,0,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step143513 : Forces 17 181 17 [1,3,0,9,15,0,10,0,12,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143514 : Forces 17 181 17 [1,3,16,9,15,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x10c28316418a18c49931072e518a24c41061873083982),(46,p 0x10c28316418a18c49931072a498a20c40e61863083182),(2,p 0x10c283163d8a18c4992d072a498a20c40e61863083182),(78,p 0x10c28316358a18c4972d072a418a1cc40c61863083182),(321,p 0x430a0c58c62863125ca41c99062873103186),(379,p 0x10be6316318a2a4a0e4473143188),(81,p 0x85b318b18c515250722398a),(308,p 0x42c98c59521071e398a),(14,p 0xd98c61121071e318a),(29,p 0xd98c608420318c),(978,p 0x18c608420318c)] ?_
  decide +kernel

theorem step143515 : Forces 17 181 17 [1,3,0,9,15,16,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step143516 : Forces 17 181 17 [1,3,0,9,15,0,10,16,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step143517 : Forces 17 181 17 [1,3,0,9,15,0,10,0,12,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step143518 : Forces 17 181 17 [1,3,0,9,15,0,10,0,12,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113275 : Forces 17 181 16 [1,3,0,9,15,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143514⟩, True.intro⟩, True.intro⟩, step143515⟩, True.intro⟩, step143516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143517⟩, step143518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143519 : Forces 17 181 17 [1,3,0,9,0,15,10,0,12,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143520 : Forces 17 181 17 [1,3,16,9,0,15,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step143521 : Forces 17 181 17 [1,3,0,9,16,15,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step143522 : Forces 17 181 17 [1,3,0,9,0,15,10,16,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step143523 : Forces 17 181 17 [1,3,0,9,0,15,10,0,12,14,8,16,0,6,5,2] [] Required := by
  refine priced 9997 [(952,p 0x42835839ab2e520e25061e39482c518828c2),(238,p 0x1cd69321071a294824418820c2),(715,p 0x8420294a)] ?_
  decide +kernel

theorem step143524 : Forces 17 181 17 [1,3,0,9,0,15,10,0,12,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113276 : Forces 17 181 16 [1,3,0,9,0,15,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143520⟩, True.intro⟩, step143521⟩, True.intro⟩, True.intro⟩, step143522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143523⟩, step143524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113277 : Forces 17 181 16 [1,3,0,9,0,0,10,15,12,14,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x861398b18c50c62499e39482c518828c2),(666,p 0x42d98c58c62889e314824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step113278 : Forces 17 181 16 [1,3,0,9,0,0,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine priced 9997 [(952,p 0x8506b073565ca41c99e39482c518828c2),(238,p 0x735a4c841c79a294824418820c2),(715,p 0x8420318c)] ?_
  decide +kernel

theorem step113279 : Forces 17 181 16 [1,3,0,9,0,0,10,0,12,14,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90175 : Forces 17 181 15 [1,3,0,9,0,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113274⟩, True.intro⟩, step113275⟩, step113276⟩, True.intro⟩, step113277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113278⟩, step113279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90176 : Forces 17 181 15 [1,3,0,9,0,0,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283583dab3262925ca41c99e39482c518828c2),(2,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step90177 : Forces 17 181 15 [1,3,0,9,0,0,10,0,12,0,8,0,14,6,5,2] [] Required := by
  refine priced 10002 [(183,p 0x21418b3a62925cb41c9a239482c518828c2),(776,p 0x21398b325a9254941c89e39482c518828c2),(228,p 0x19318b2e5a924c841c79a294824418820c2),(2238,p 0x14a508420318c)] ?_
  decide +kernel

theorem step71650 : Forces 17 181 14 [1,3,0,9,0,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90171⟩, True.intro⟩, step90172⟩, step90173⟩, True.intro⟩, step90174⟩, True.intro⟩, step90175⟩, True.intro⟩, step90176⟩, step90177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53500 : Forces 17 181 13 [1,3,0,9,0,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71650
  decide +kernel

theorem step90178 : Forces 17 181 15 [1,3,0,9,0,0,10,0,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step90179 : Forces 17 181 15 [1,3,14,9,0,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c590628cb2620e5d524a41051872883942),(46,p 0x430a0c590628cb2620e55320a40e51862883142),(2,p 0x430a0c58f628cb25a0e55320a40e51862883142),(78,p 0x430a0c58d628cae5a0e5511ca40c51862883142),(321,p 0x430a0c58c628cae520e4d11ca40c51852882942),(379,p 0x10be6316318a2ea9283913c62902946),(81,p 0x85b318b18c51754941c89e2948),(308,p 0x42c98c59754841c79e2948),(14,p 0x3663184d121071e314a),(29,p 0xd98c61321081a294a),(754,p 0x18c61321081a294a),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step113280 : Forces 17 181 16 [1,3,0,9,14,0,10,0,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step113281 : Forces 17 181 16 [1,3,15,9,14,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x2185062c6b146592d072a498a1cc40c61863083182),(137,p 0x2185062c6b146572d072a418a1cc40c61863083182),(409,p 0x861398b1ac5195ca41c99062873103186),(273,p 0x216cc62c63145d5250722398a),(136,p 0xdb2631655121071e318a),(454,p 0x3663184c8420318c)] ?_
  decide +kernel

theorem step113282 : Forces 17 181 16 [1,3,0,9,14,15,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(702,p 0x2185062c6b146572d07128308414420834618830c2),(175,p 0x85b318b18c51754941c420c2c518828c2),(176,p 0x318c264210)] ?_
  decide +kernel

theorem step143525 : Forces 17 181 17 [1,3,0,9,14,0,10,15,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step143526 : Forces 17 181 17 [1,3,16,9,14,0,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143527 : Forces 17 181 17 [1,3,0,9,14,16,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x430a0c58d628c96940b49c4a4c34618830c2),(143,p 0x216cc62c63145ca4a04a4e2c518828c2),(143,p 0x18c6094a418c6)] ?_
  decide +kernel

theorem step166364 : Forces 17 181 18 [1,3,0,9,14,0,10,15,16,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166365 : Forces 17 181 18 [1,3,17,9,14,0,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166366 : Forces 17 181 18 [1,3,0,9,14,17,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step166367 : Forces 17 181 18 [1,3,0,9,14,0,10,15,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step166368 : Forces 17 181 18 [1,3,0,9,14,0,10,15,16,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step143528 : Forces 17 181 17 [1,3,0,9,14,0,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166365⟩, True.intro⟩, True.intro⟩, step166366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166367⟩, step166368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143529 : Forces 17 181 17 [1,3,0,9,14,0,10,15,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0d6106ac6b5464b4a05a4e4c8314418834618830c2),(222,p 0x4273585ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step143530 : Forces 17 181 17 [1,3,0,9,14,0,10,15,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(303,p 0x85062c731464b4a05a4e4c8314418834618830c2),(606,p 0x84e62c63145cb4a0524e44731439882c518828c2),(152,p 0xc98c59525281e318a24418820c2),(1363,p 0x94a4318c)] ?_
  decide +kernel

theorem step113283 : Forces 17 181 16 [1,3,0,9,14,0,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143526⟩, True.intro⟩, True.intro⟩, step143527⟩, True.intro⟩, True.intro⟩, step143528⟩, True.intro⟩, True.intro⟩, step143529⟩, step143530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143531 : Forces 17 181 17 [1,3,0,9,14,0,10,0,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143532 : Forces 17 181 17 [1,3,16,9,14,0,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166369 : Forces 17 181 18 [1,3,0,9,14,16,10,0,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166370 : Forces 17 181 18 [1,3,17,9,14,16,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166371 : Forces 17 181 18 [1,3,0,9,14,16,10,17,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step166372 : Forces 17 181 18 [1,3,0,9,14,16,10,0,15,12,8,17,0,6,5,2] [] Required := by
  refine priced 10001 [(702,p 0x2141ac20d58d6a8b968389418420a34618830c2),(175,p 0x426b5854941c420c2c518828c2)] ?_
  decide +kernel

theorem step166373 : Forces 17 181 18 [1,3,0,9,14,16,10,0,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step143533 : Forces 17 181 17 [1,3,0,9,14,16,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166372⟩, step166373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166374 : Forces 17 181 18 [1,3,0,9,14,0,10,16,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166375 : Forces 17 181 18 [1,3,17,9,14,0,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166376 : Forces 17 181 18 [1,3,0,9,14,17,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step166377 : Forces 17 181 18 [1,3,0,9,14,0,10,16,15,12,8,17,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644731439882c518828c2)] ?_
  decide +kernel

theorem step166378 : Forces 17 181 18 [1,3,0,9,14,0,10,16,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 14 23 ?_
  decide +kernel

theorem step143534 : Forces 17 181 17 [1,3,0,9,14,0,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166375⟩, True.intro⟩, True.intro⟩, step166376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166377⟩, step166378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143535 : Forces 17 181 17 [1,3,0,9,14,0,10,0,15,12,8,16,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b0835635aa2e5a0e4c8314398834618830c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step143536 : Forces 17 181 17 [1,3,0,9,14,0,10,0,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113284 : Forces 17 181 16 [1,3,0,9,14,0,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143532⟩, True.intro⟩, True.intro⟩, step143533⟩, True.intro⟩, step143534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143535⟩, step143536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113285 : Forces 17 181 16 [1,3,0,9,14,0,10,0,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step113286 : Forces 17 181 16 [1,3,0,9,14,0,10,0,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x10a0c58d628cae5a0e4c8314398834518828c2),(517,p 0x3263165d321071e318a24418820c2),(345,p 0x264210)] ?_
  decide +kernel

theorem step90180 : Forces 17 181 15 [1,3,0,9,14,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113281⟩, True.intro⟩, True.intro⟩, step113282⟩, True.intro⟩, step113283⟩, step113284⟩, True.intro⟩, True.intro⟩, step113285⟩, step113286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113287 : Forces 17 181 16 [1,3,0,9,0,14,10,0,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113288 : Forces 17 181 16 [1,3,15,9,0,14,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step113289 : Forces 17 181 16 [1,3,0,9,15,14,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step143537 : Forces 17 181 17 [1,3,0,9,0,14,10,15,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step143538 : Forces 17 181 17 [1,3,16,9,0,14,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143539 : Forces 17 181 17 [1,3,0,9,16,14,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step166379 : Forces 17 181 18 [1,3,0,9,0,14,10,15,16,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166380 : Forces 17 181 18 [1,3,17,9,0,14,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166381 : Forces 17 181 18 [1,3,0,9,17,14,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step166382 : Forces 17 181 18 [1,3,0,9,0,14,10,15,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step166383 : Forces 17 181 18 [1,3,0,9,0,14,10,15,16,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step143540 : Forces 17 181 17 [1,3,0,9,0,14,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166380⟩, True.intro⟩, step166381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166382⟩, step166383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143541 : Forces 17 181 17 [1,3,0,9,0,14,10,15,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step143542 : Forces 17 181 17 [1,3,0,9,0,14,10,15,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x85062c731464b4a05a4e252622414834618830c2),(1,p 0x85062c6b145cb4a0524e252622394834518828c2),(1,p 0xc98c59525281a294824418820c2)] ?_
  decide +kernel

theorem step113290 : Forces 17 181 16 [1,3,0,9,0,14,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143538⟩, True.intro⟩, step143539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143540⟩, True.intro⟩, True.intro⟩, step143541⟩, step143542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143543 : Forces 17 181 17 [1,3,0,9,0,14,10,0,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143544 : Forces 17 181 17 [1,3,16,9,0,14,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166384 : Forces 17 181 18 [1,3,0,9,16,14,10,0,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166385 : Forces 17 181 18 [1,3,17,9,16,14,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166386 : Forces 17 181 18 [1,3,0,9,16,14,10,17,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step166387 : Forces 17 181 18 [1,3,0,9,16,14,10,0,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step166388 : Forces 17 181 18 [1,3,0,9,16,14,10,0,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step143545 : Forces 17 181 17 [1,3,0,9,16,14,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166387⟩, step166388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166389 : Forces 17 181 18 [1,3,0,9,0,14,10,16,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166390 : Forces 17 181 18 [1,3,17,9,0,14,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166391 : Forces 17 181 18 [1,3,0,9,17,14,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step175517 : Forces 17 181 19 [1,3,0,9,0,14,10,16,15,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175518 : Forces 17 181 19 [1,3,18,9,0,14,10,16,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step175519 : Forces 17 181 19 [1,3,0,9,18,14,10,16,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step175520 : Forces 17 181 19 [1,3,0,9,0,14,10,16,15,12,8,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166392 : Forces 17 181 18 [1,3,0,9,0,14,10,16,15,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175518⟩, True.intro⟩, step175519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166393 : Forces 17 181 18 [1,3,0,9,0,14,10,16,15,12,8,0,17,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x85062c6b1431892239482c518828c2),(4,p 0x3a6316318a1e314824418820c2)] ?_
  decide +kernel

theorem step143546 : Forces 17 181 17 [1,3,0,9,0,14,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166390⟩, True.intro⟩, step166391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166392⟩, step166393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143547 : Forces 17 181 17 [1,3,0,9,0,14,10,0,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step143548 : Forces 17 181 17 [1,3,0,9,0,14,10,0,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113291 : Forces 17 181 16 [1,3,0,9,0,14,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143544⟩, True.intro⟩, step143545⟩, True.intro⟩, True.intro⟩, step143546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143547⟩, step143548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143549 : Forces 17 181 17 [1,3,0,9,0,14,10,0,0,12,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step143550 : Forces 17 181 17 [1,3,16,9,0,14,10,0,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143551 : Forces 17 181 17 [1,3,0,9,16,14,10,0,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step166394 : Forces 17 181 18 [1,3,0,9,0,14,10,16,0,12,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step166395 : Forces 17 181 18 [1,3,17,9,0,14,10,16,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166396 : Forces 17 181 18 [1,3,0,9,17,14,10,16,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step175521 : Forces 17 181 19 [1,3,0,9,0,14,10,16,17,12,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175522 : Forces 17 181 19 [1,3,18,9,0,14,10,16,17,12,8,15,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac1a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step177485 : Forces 17 181 20 [1,3,0,9,18,14,10,16,17,12,8,15,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177486 : Forces 17 181 20 [1,3,19,9,18,14,10,16,17,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 23 ?_
  decide +kernel

theorem step177487 : Forces 17 181 20 [1,3,0,9,18,14,10,16,17,12,8,15,19,6,5,2] [] Required := by
  refine collision 4 6 12 16 32 ?_
  decide +kernel

theorem step175523 : Forces 17 181 19 [1,3,0,9,18,14,10,16,17,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175524 : Forces 17 181 19 [1,3,0,9,0,14,10,16,17,12,8,15,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step166397 : Forces 17 181 18 [1,3,0,9,0,14,10,16,17,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175522⟩, True.intro⟩, step175523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166398 : Forces 17 181 18 [1,3,0,9,0,14,10,16,0,12,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143552 : Forces 17 181 17 [1,3,0,9,0,14,10,16,0,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166395⟩, True.intro⟩, step166396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166399 : Forces 17 181 18 [1,3,0,9,0,14,10,0,16,12,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166400 : Forces 17 181 18 [1,3,17,9,0,14,10,0,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166401 : Forces 17 181 18 [1,3,0,9,17,14,10,0,16,12,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d58d6a8b968389418420a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step175525 : Forces 17 181 19 [1,3,0,9,0,14,10,17,16,12,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175526 : Forces 17 181 19 [1,3,18,9,0,14,10,17,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 27 ?_
  decide +kernel

theorem step175527 : Forces 17 181 19 [1,3,0,9,18,14,10,17,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step175528 : Forces 17 181 19 [1,3,0,9,0,14,10,17,16,12,8,15,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step166402 : Forces 17 181 18 [1,3,0,9,0,14,10,17,16,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175526⟩, True.intro⟩, step175527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166403 : Forces 17 181 18 [1,3,0,9,0,14,10,0,16,12,8,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step143553 : Forces 17 181 17 [1,3,0,9,0,14,10,0,16,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166400⟩, True.intro⟩, step166401⟩, True.intro⟩, True.intro⟩, step166402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143554 : Forces 17 181 17 [1,3,0,9,0,14,10,0,0,12,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113292 : Forces 17 181 16 [1,3,0,9,0,14,10,0,0,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143550⟩, True.intro⟩, step143551⟩, True.intro⟩, True.intro⟩, step143552⟩, step143553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113293 : Forces 17 181 16 [1,3,0,9,0,14,10,0,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(469,p 0x10a0c58e628cae5a0e25062239482c518828c2),(625,p 0x3263165d321071a294824318818c2),(1094,p 0x32631655121071a29481c318818c2),(156,p 0x4c8420294a)] ?_
  decide +kernel

theorem step90181 : Forces 17 181 15 [1,3,0,9,0,14,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113288⟩, True.intro⟩, step113289⟩, True.intro⟩, True.intro⟩, step113290⟩, step113291⟩, True.intro⟩, True.intro⟩, step113292⟩, step113293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113294 : Forces 17 181 16 [1,3,0,9,0,0,10,14,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step113295 : Forces 17 181 16 [1,3,15,9,0,0,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step113296 : Forces 17 181 16 [1,3,0,9,15,0,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step143555 : Forces 17 181 17 [1,3,0,9,0,15,10,14,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step143556 : Forces 17 181 17 [1,3,16,9,0,15,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143557 : Forces 17 181 17 [1,3,0,9,16,15,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step166404 : Forces 17 181 18 [1,3,0,9,0,15,10,14,16,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166405 : Forces 17 181 18 [1,3,17,9,0,15,10,14,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166406 : Forces 17 181 18 [1,3,0,9,17,15,10,14,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 42 ?_
  decide +kernel

theorem step166407 : Forces 17 181 18 [1,3,0,9,0,15,10,14,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step166408 : Forces 17 181 18 [1,3,0,9,0,15,10,14,16,12,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step143558 : Forces 17 181 17 [1,3,0,9,0,15,10,14,16,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166405⟩, True.intro⟩, step166406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166407⟩, step166408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143559 : Forces 17 181 17 [1,3,0,9,0,15,10,14,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step143560 : Forces 17 181 17 [1,3,0,9,0,15,10,14,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x85062c731464b4a05a4e252622414834618830c2),(1,p 0x85062c6b145cb4a0524e252622394834518828c2),(1,p 0xc98c59525281a294824418820c2)] ?_
  decide +kernel

theorem step113297 : Forces 17 181 16 [1,3,0,9,0,15,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143556⟩, True.intro⟩, step143557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143558⟩, True.intro⟩, True.intro⟩, step143559⟩, step143560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143561 : Forces 17 181 17 [1,3,0,9,0,0,10,14,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620aa6394834618830c2),(4,p 0x861418b1ac50c624aa2394834618830c2),(12,p 0x861398b1ac50c6249a2394834518828c2),(8,p 0x42d98c58c62889e294824418820c2),(4,p 0x6d9318b1e314a1c318818c2),(2,p 0x1b318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step143562 : Forces 17 181 17 [1,3,16,9,0,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166409 : Forces 17 181 18 [1,3,0,9,16,0,10,14,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166410 : Forces 17 181 18 [1,3,17,9,16,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166411 : Forces 17 181 18 [1,3,0,9,16,17,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step166412 : Forces 17 181 18 [1,3,0,9,16,0,10,14,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step166413 : Forces 17 181 18 [1,3,0,9,16,0,10,14,15,12,8,0,17,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x10a0c58d62863124c831439882c518828c2),(1177,p 0x19318b1e318a24318818c2)] ?_
  decide +kernel

theorem step143563 : Forces 17 181 17 [1,3,0,9,16,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166410⟩, True.intro⟩, True.intro⟩, step166411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166412⟩, step166413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166414 : Forces 17 181 18 [1,3,0,9,0,16,10,14,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166415 : Forces 17 181 18 [1,3,17,9,0,16,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166416 : Forces 17 181 18 [1,3,0,9,17,16,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step175529 : Forces 17 181 19 [1,3,0,9,0,16,10,14,15,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175530 : Forces 17 181 19 [1,3,18,9,0,16,10,14,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step175531 : Forces 17 181 19 [1,3,0,9,18,16,10,14,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step175532 : Forces 17 181 19 [1,3,0,9,0,16,10,14,15,12,8,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166417 : Forces 17 181 18 [1,3,0,9,0,16,10,14,15,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175530⟩, True.intro⟩, step175531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166418 : Forces 17 181 18 [1,3,0,9,0,16,10,14,15,12,8,0,17,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x85062c6b1431892239482c518828c2),(4,p 0x3a6316318a1e314824418820c2)] ?_
  decide +kernel

theorem step143564 : Forces 17 181 17 [1,3,0,9,0,16,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166415⟩, True.intro⟩, step166416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166417⟩, step166418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143565 : Forces 17 181 17 [1,3,0,9,0,0,10,14,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step143566 : Forces 17 181 17 [1,3,0,9,0,0,10,14,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113298 : Forces 17 181 16 [1,3,0,9,0,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143562⟩, True.intro⟩, step143563⟩, step143564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143565⟩, step143566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143567 : Forces 17 181 17 [1,3,0,9,0,0,10,14,0,12,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step143568 : Forces 17 181 17 [1,3,16,9,0,0,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143569 : Forces 17 181 17 [1,3,0,9,16,0,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0d6106ac735464c4a05a4e4c8314418834618830c2),(263,p 0x8506b0735664b4a0524e44731439882c518828c2),(1316,p 0x12948631818c6)] ?_
  decide +kernel

theorem step166419 : Forces 17 181 18 [1,3,0,9,0,16,10,14,0,12,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step166420 : Forces 17 181 18 [1,3,17,9,0,16,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166421 : Forces 17 181 18 [1,3,0,9,17,16,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step175533 : Forces 17 181 19 [1,3,0,9,0,16,10,14,17,12,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175534 : Forces 17 181 19 [1,3,18,9,0,16,10,14,17,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step175535 : Forces 17 181 19 [1,3,0,9,18,16,10,14,17,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 43 ?_
  decide +kernel

theorem step175536 : Forces 17 181 19 [1,3,0,9,0,16,10,14,17,12,8,15,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166422 : Forces 17 181 18 [1,3,0,9,0,16,10,14,17,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175534⟩, True.intro⟩, step175535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166423 : Forces 17 181 18 [1,3,0,9,0,16,10,14,0,12,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143570 : Forces 17 181 17 [1,3,0,9,0,16,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166420⟩, True.intro⟩, step166421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166424 : Forces 17 181 18 [1,3,0,9,0,0,10,14,16,12,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8aa6394834618830c2),(4,p 0x2141ac20d58d6a8aa2394834618830c2),(12,p 0x2141ac1cd58d6a89a2394834518828c2),(8,p 0x84d6b089e294824418820c2),(4,p 0x35ad1e314a1c318818c2),(2,p 0x35ad1a294a1c318818c2)] ?_
  decide +kernel

theorem step166425 : Forces 17 181 18 [1,3,17,9,0,0,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166426 : Forces 17 181 18 [1,3,0,9,17,0,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step175537 : Forces 17 181 19 [1,3,0,9,0,17,10,14,16,12,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175538 : Forces 17 181 19 [1,3,18,9,0,17,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 30 ?_
  decide +kernel

theorem step175539 : Forces 17 181 19 [1,3,0,9,18,17,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 35 ?_
  decide +kernel

theorem step175540 : Forces 17 181 19 [1,3,0,9,0,17,10,14,16,12,8,15,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step166427 : Forces 17 181 18 [1,3,0,9,0,17,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175538⟩, True.intro⟩, step175539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166428 : Forces 17 181 18 [1,3,0,9,0,0,10,14,16,12,8,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step143571 : Forces 17 181 17 [1,3,0,9,0,0,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166425⟩, True.intro⟩, step166426⟩, step166427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143572 : Forces 17 181 17 [1,3,0,9,0,0,10,14,0,12,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step113299 : Forces 17 181 16 [1,3,0,9,0,0,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143568⟩, True.intro⟩, step143569⟩, step143570⟩, True.intro⟩, True.intro⟩, step143571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113300 : Forces 17 181 16 [1,3,0,9,0,0,10,14,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x10a0c58e628c96940b49c9a2414834618830c2),(1,p 0x10a0c58d628b96940a49c9a2394834518828c2),(1,p 0x3263165494a079a294824418820c2)] ?_
  decide +kernel

theorem step90182 : Forces 17 181 15 [1,3,0,9,0,0,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113295⟩, True.intro⟩, step113296⟩, step113297⟩, True.intro⟩, True.intro⟩, step113298⟩, True.intro⟩, True.intro⟩, step113299⟩, step113300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113301 : Forces 17 181 16 [1,3,0,9,0,0,10,0,14,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step113302 : Forces 17 181 16 [1,3,15,9,0,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step143573 : Forces 17 181 17 [1,3,0,9,15,0,10,0,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143574 : Forces 17 181 17 [1,3,16,9,15,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143575 : Forces 17 181 17 [1,3,0,9,15,16,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step143576 : Forces 17 181 17 [1,3,0,9,15,0,10,16,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step143577 : Forces 17 181 17 [1,3,0,9,15,0,10,0,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step143578 : Forces 17 181 17 [1,3,0,9,15,0,10,0,14,12,8,0,16,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x85062c6b1431892e520e4c8314398834518828c2),(517,p 0xc98c59321071e318a24418820c2)] ?_
  decide +kernel

theorem step113303 : Forces 17 181 16 [1,3,0,9,15,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143574⟩, True.intro⟩, True.intro⟩, step143575⟩, True.intro⟩, step143576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143577⟩, step143578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143579 : Forces 17 181 17 [1,3,0,9,0,15,10,0,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143580 : Forces 17 181 17 [1,3,16,9,0,15,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143581 : Forces 17 181 17 [1,3,0,9,16,15,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step143582 : Forces 17 181 17 [1,3,0,9,0,15,10,16,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step166429 : Forces 17 181 18 [1,3,0,9,0,15,10,0,14,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166430 : Forces 17 181 18 [1,3,17,9,0,15,10,0,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166431 : Forces 17 181 18 [1,3,0,9,17,15,10,0,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step175541 : Forces 17 181 19 [1,3,0,9,0,15,10,17,14,12,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175542 : Forces 17 181 19 [1,3,18,9,0,15,10,17,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step175543 : Forces 17 181 19 [1,3,0,9,18,15,10,17,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 43 ?_
  decide +kernel

theorem step175544 : Forces 17 181 19 [1,3,0,9,0,15,10,17,14,12,8,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166432 : Forces 17 181 18 [1,3,0,9,0,15,10,17,14,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175542⟩, True.intro⟩, step175543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166433 : Forces 17 181 18 [1,3,0,9,0,15,10,0,14,12,8,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step143583 : Forces 17 181 17 [1,3,0,9,0,15,10,0,14,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166430⟩, True.intro⟩, step166431⟩, True.intro⟩, True.intro⟩, step166432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143584 : Forces 17 181 17 [1,3,0,9,0,15,10,0,14,12,8,0,16,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x85062c731431892e5a0e250622394834618830c2),(333,p 0xc98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step113304 : Forces 17 181 16 [1,3,0,9,0,15,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143580⟩, True.intro⟩, step143581⟩, True.intro⟩, True.intro⟩, step143582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143583⟩, step143584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143585 : Forces 17 181 17 [1,3,0,9,0,0,10,15,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620aa6394834618830c2),(4,p 0x861418b1ac50c624aa2394834618830c2),(12,p 0x861398b1ac50c6249a2394834518828c2),(8,p 0x42d98c58c62889e294824418820c2),(4,p 0x6d9318b1e314a1c318818c2),(2,p 0x1b318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step143586 : Forces 17 181 17 [1,3,16,9,0,0,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143587 : Forces 17 181 17 [1,3,0,9,16,0,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step143588 : Forces 17 181 17 [1,3,0,9,0,16,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step143589 : Forces 17 181 17 [1,3,0,9,0,0,10,15,14,12,8,16,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x10a0d60e6ac99e39482c518828c2),(666,p 0x84d6b089a294824418820c2),(2000,p 0x1a294a)] ?_
  decide +kernel

theorem step143590 : Forces 17 181 17 [1,3,0,9,0,0,10,15,14,12,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113305 : Forces 17 181 16 [1,3,0,9,0,0,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143586⟩, True.intro⟩, step143587⟩, step143588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143589⟩, step143590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113306 : Forces 17 181 16 [1,3,0,9,0,0,10,0,14,12,8,15,0,6,5,2] [] Required := by
  refine priced 10002 [(357,p 0x10a0d6106ac6b545cb41c9a2394834518828c2),(1072,p 0x426b584c841c79a294824418820c2),(2857,p 0x21081a294a)] ?_
  decide +kernel

theorem step113307 : Forces 17 181 16 [1,3,0,9,0,0,10,0,14,12,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90183 : Forces 17 181 15 [1,3,0,9,0,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113302⟩, True.intro⟩, step113303⟩, step113304⟩, True.intro⟩, step113305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113306⟩, step113307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90184 : Forces 17 181 15 [1,3,0,9,0,0,10,0,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51964b41c9a2394834618830c2),(222,p 0x1ed6954c841c79a294824418820c2),(667,p 0x26421034529418c6),(666,p 0x4c8420318c)] ?_
  decide +kernel

theorem step90185 : Forces 17 181 15 [1,3,0,9,0,0,10,0,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71651 : Forces 17 181 14 [1,3,0,9,0,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90179⟩, True.intro⟩, step90180⟩, step90181⟩, True.intro⟩, step90182⟩, step90183⟩, True.intro⟩, True.intro⟩, step90184⟩, step90185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53501 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71651
  decide +kernel

theorem step53502 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b083566d964b41c9a2394834618830c2),(1,p 0x2a990840631818c6)] ?_
  decide +kernel

end Pure17L181
