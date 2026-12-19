import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27160 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step27161 : Forces 17 181 12 [1,3,11,0,0,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step49635 : Forces 17 181 13 [1,3,0,11,0,0,9,0,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step49636 : Forces 17 181 13 [1,3,12,11,0,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step85149 : Forces 17 181 15 [1,3,0,11,12,0,9,0,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step85150 : Forces 17 181 15 [1,3,14,11,12,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(323,p 0x2185062cd98a4972d0726418a1cc40c61863083182),(645,p 0x216cd62cc96a495250722398a),(484,p 0x6d9318b16a51121071e318a),(161,p 0x1b64c62c5a9444841c318c),(1290,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step85151 : Forces 17 181 15 [1,3,0,11,12,14,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step85152 : Forces 17 181 15 [1,3,0,11,12,0,9,14,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step133304 : Forces 17 181 17 [1,3,0,11,12,0,9,0,10,14,6,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step133305 : Forces 17 181 17 [1,3,16,11,12,0,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step133306 : Forces 17 181 17 [1,3,0,11,12,16,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(152,p 0x10c28316418a1ac4992d071683094144a083c718838c2),(303,p 0x10c28316398a1ac4992d0716830941442083c718838c2),(151,p 0x861418b1ac50c624b968389418420a34618830c2),(227,p 0x859318b264a0e24418820c2)] ?_
  decide +kernel

theorem step133307 : Forces 17 181 17 [1,3,0,11,12,0,9,16,10,14,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(44,p 0x10c28316418a1ac48c620630e5ca31449883c718838c2),(617,p 0x4309cc58d62863124c8314398834518828c2),(88,p 0x42e9ac58c62863124c831439882c518828c2),(176,p 0x42e9ac58c628631244831439882c518828c2),(88,p 0x2174d62c631444831439882c518828c2)] ?_
  decide +kernel

theorem step133308 : Forces 17 181 17 [1,3,0,11,12,0,9,0,10,14,6,16,0,8,5,2] [] Required := by
  refine priced 9996 [(175,p 0x10a0d6106ac835435a932620e5c931441883c718838c2),(351,p 0x8506b0835635aa325a0e4c8314398834618830c2),(351,p 0x42735835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step133309 : Forces 17 181 17 [1,3,0,11,12,0,9,0,10,14,6,0,16,8,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step105396 : Forces 17 181 16 [1,3,0,11,12,0,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step133304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133305⟩, True.intro⟩, True.intro⟩, step133306⟩, True.intro⟩, step133307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133308⟩, step133309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85153 : Forces 17 181 15 [1,3,0,11,12,0,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105396
  decide +kernel

theorem step85154 : Forces 17 181 15 [1,3,0,11,12,0,9,0,10,0,6,14,0,8,5,2] [] Required := by
  refine priced 10001 [(117,p 0x2141ac20d59d354932620e54931441883c718838c2),(470,p 0x2141ac20d59b3149325a0e4c8314398834618830c2),(146,p 0x2141ac1cd59931492e5a0e4c8314398834518828c2),(88,p 0x2139ac1ad59931492e520e44731439882c518828c2),(59,p 0xd6b4b96a49321071e318a24418820c2)] ?_
  decide +kernel

theorem step85155 : Forces 17 181 15 [1,3,0,11,12,0,9,0,10,0,6,0,14,8,5,2] [] Required := by
  refine priced 9999 [(81,p 0x10a0c59b31492e5a0e4c831439883c618830c2),(564,p 0x10a0c59b31492e5a0e4c831439882c518828c2),(323,p 0xd98c5972d492a4a0e447314318824418820c2),(322,p 0x64c62cb96a49321071e318a24418820c2)] ?_
  decide +kernel

theorem step68999 : Forces 17 181 14 [1,3,0,11,12,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85150⟩, True.intro⟩, True.intro⟩, step85151⟩, True.intro⟩, step85152⟩, True.intro⟩, step85153⟩, True.intro⟩, step85154⟩, step85155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49637 : Forces 17 181 13 [1,3,0,11,12,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step68999
  decide +kernel

theorem step85156 : Forces 17 181 15 [1,3,0,11,0,12,9,0,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step85157 : Forces 17 181 15 [1,3,14,11,0,12,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x42d98c5972d49264a0e21061e2948),(1428,p 0x6d9318b16a508420294a),(1429,p 0x6d9318b14a508420294a)] ?_
  decide +kernel

theorem step85158 : Forces 17 181 15 [1,3,0,11,14,12,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10005 [(152,p 0x2185062ce98a4992d071683094144a083c718838c2),(555,p 0x10c283166cc524b96838a418420a34618830c2),(51,p 0x85b318b325a924c941c420c2c518828c2),(101,p 0x859318b325a924c941c420c24418820c2),(303,p 0x5294)] ?_
  decide +kernel

theorem step133310 : Forces 17 181 17 [1,3,0,11,0,12,9,14,10,0,6,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step133311 : Forces 17 181 17 [1,3,16,11,0,12,9,14,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x42d98c5972d491e3148),(1,p 0x42c98c59729491a2948),(1,p 0xdb263165ca524314a)] ?_
  decide +kernel

theorem step133312 : Forces 17 181 17 [1,3,0,11,16,12,9,14,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10007 [(50,p 0x430a0c5a1354918a40b51c5a8c3c718838c2),(214,p 0x430a0c59b314918a40b51c528c3c618830c2),(66,p 0x430a0c59b314918a40b51c528c34618830c2),(124,p 0x2185062cd98a48b5205a8e34618830c2),(157,p 0x2185062cd98a48b5205a8e34518828c2),(33,p 0x10b66b1664b5245a902c518828c2),(297,p 0x10b6631664b524529024418820c2),(181,p 0x6cc6305a941c318818c2)] ?_
  decide +kernel

theorem step133313 : Forces 17 181 17 [1,3,0,11,0,12,9,14,10,16,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(359,p 0x861418b20c50e624631031872649483c718838c2),(154,p 0x10b66316318a1e314824418820c2),(410,p 0x10b66316318a1a314824418820c2),(154,p 0x10b26316318a1a314824418820c2),(51,p 0x759318b1a294824418820c2)] ?_
  decide +kernel

theorem step158472 : Forces 17 181 18 [1,3,0,11,0,12,9,14,10,0,6,16,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step158473 : Forces 17 181 18 [1,3,17,11,0,12,9,14,10,0,6,16,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step158474 : Forces 17 181 18 [1,3,0,11,17,12,9,14,10,0,6,16,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step158475 : Forces 17 181 18 [1,3,0,11,0,12,9,14,10,17,6,16,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step158476 : Forces 17 181 18 [1,3,0,11,0,12,9,14,10,0,6,16,17,8,5,2] [] Required := by
  refine collision 6 9 11 13 33 ?_
  decide +kernel

theorem step133314 : Forces 17 181 17 [1,3,0,11,0,12,9,14,10,0,6,16,0,8,5,2] [] Required := by
  refine splitGap ?_ step158472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158473⟩, True.intro⟩, step158474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158475⟩, True.intro⟩, True.intro⟩, step158476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133315 : Forces 17 181 17 [1,3,0,11,0,12,9,14,10,0,6,0,16,8,5,2] [] Required := by
  refine collision 7 9 12 14 24 ?_
  decide +kernel

theorem step105397 : Forces 17 181 16 [1,3,0,11,0,12,9,14,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step133310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133311⟩, True.intro⟩, step133312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133313⟩, True.intro⟩, step133314⟩, step133315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85159 : Forces 17 181 15 [1,3,0,11,0,12,9,14,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105397
  decide +kernel

theorem step85160 : Forces 17 181 15 [1,3,0,11,0,12,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(185,p 0x2185062c8314398932620e2d062641483c718838c2),(185,p 0x2185062c8314358932620e2d062641483c718838c2),(371,p 0x10b66316318a2a4a0e21061e314824418820c2),(185,p 0x10b66316318a264a0e21061e314824418820c2),(185,p 0x859318b18c51321071a294824418820c2)] ?_
  decide +kernel

theorem step133316 : Forces 17 181 17 [1,3,0,11,0,12,9,0,10,0,6,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step133317 : Forces 17 181 17 [1,3,16,11,0,12,9,0,10,0,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 20 ?_
  decide +kernel

theorem step133318 : Forces 17 181 17 [1,3,0,11,16,12,9,0,10,0,6,14,0,8,5,2] [] Required := by
  refine priced 10004 [(215,p 0x10a0d6106ace98a4992d0716830941442083c718838c2),(538,p 0x8506b083566cc524b96838a418420a34618830c2),(107,p 0xb52842101c318818c2)] ?_
  decide +kernel

theorem step158477 : Forces 17 181 18 [1,3,0,11,0,12,9,16,10,0,6,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step158478 : Forces 17 181 18 [1,3,17,11,0,12,9,16,10,0,6,14,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 20 ?_
  decide +kernel

theorem step158479 : Forces 17 181 18 [1,3,0,11,17,12,9,16,10,0,6,14,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step158480 : Forces 17 181 18 [1,3,0,11,0,12,9,16,10,17,6,14,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step158481 : Forces 17 181 18 [1,3,0,11,0,12,9,16,10,0,6,14,17,8,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step133319 : Forces 17 181 17 [1,3,0,11,0,12,9,16,10,0,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step158477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158478⟩, True.intro⟩, step158479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158480⟩, True.intro⟩, True.intro⟩, step158481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133320 : Forces 17 181 17 [1,3,0,11,0,12,9,0,10,16,6,14,0,8,5,2] [] Required := by
  refine priced 10003 [(494,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(247,p 0x2135ac264a0e21061a294824418820c2),(370,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step133321 : Forces 17 181 17 [1,3,0,11,0,12,9,0,10,0,6,14,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step105398 : Forces 17 181 16 [1,3,0,11,0,12,9,0,10,0,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step133316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133317⟩, True.intro⟩, step133318⟩, True.intro⟩, True.intro⟩, step133319⟩, True.intro⟩, step133320⟩, True.intro⟩, True.intro⟩, step133321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85161 : Forces 17 181 15 [1,3,0,11,0,12,9,0,10,0,6,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105398
  decide +kernel

theorem step85162 : Forces 17 181 15 [1,3,0,11,0,12,9,0,10,0,6,0,14,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0c59b31492e5a0e290622394834618830c2),(370,p 0xe9ac5992d492a4a0e21061e314824418820c2),(185,p 0xd98c5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step69000 : Forces 17 181 14 [1,3,0,11,0,12,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85157⟩, True.intro⟩, step85158⟩, True.intro⟩, True.intro⟩, step85159⟩, True.intro⟩, step85160⟩, True.intro⟩, step85161⟩, step85162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49638 : Forces 17 181 13 [1,3,0,11,0,12,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69000
  decide +kernel

theorem step49639 : Forces 17 181 13 [1,3,0,11,0,0,9,12,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(75,p 0x430a0c599314916a40b51c9a2394834518828c2),(827,p 0x4309cc599314916a40b51c9a239482c518828c2),(75,p 0x10b663165cb52489a294824418820c2),(226,p 0xeb263165ca52479a294824418820c2),(150,p 0xc630318c),(677,p 0x318c)] ?_
  decide +kernel

theorem step85163 : Forces 17 181 15 [1,3,0,11,0,0,9,0,10,12,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step85164 : Forces 17 181 15 [1,3,14,11,0,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step85165 : Forces 17 181 15 [1,3,0,11,14,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(25,p 0x2185062c8314398932620e5ca31449883c718838c2),(228,p 0x2185062c8314398932620e5c931441883c718838c2),(151,p 0x2184e62c631431892e5a0e4c731439882c518828c2),(202,p 0x2174d62c631431892e520e44731439882c518828c2),(505,p 0x10b66316318a2a4a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step85166 : Forces 17 181 15 [1,3,0,11,0,14,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(185,p 0x2185062c8314398932620e2d062641483c718838c2),(185,p 0x2185062c8314358932620e2d062641483c718838c2),(371,p 0x10b66316318a2a4a0e21061e314824418820c2),(185,p 0x10b66316318a264a0e21061e314824418820c2),(185,p 0x859318b18c51321071a294824418820c2)] ?_
  decide +kernel

theorem step85167 : Forces 17 181 15 [1,3,0,11,0,0,9,14,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(122,p 0x2185062c7314318918c40c61cba6414834618830c2),(82,p 0x10c27b16358a18c48c6209a2394834518828c2),(163,p 0x10c27b16358a18c48c6209a239482c518828c2),(82,p 0x861398b1ac50c6249a239482c518828c2),(286,p 0x85d358b18c50c6249a239482c518828c2),(489,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step85168 : Forces 17 181 15 [1,3,0,11,0,0,9,0,10,12,6,14,0,8,5,2] [] Required := by
  refine priced 10006 [(384,p 0x2141ac20d5906a8735264c41cba641483c718838c2),(168,p 0x10a0d6106ac6b5464b41c99e39482c518828c2),(455,p 0x735a4c841c79a294824418820c2)] ?_
  decide +kernel

theorem step85169 : Forces 17 181 15 [1,3,0,11,0,0,9,0,10,12,6,0,14,8,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step69001 : Forces 17 181 14 [1,3,0,11,0,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85164⟩, True.intro⟩, step85165⟩, step85166⟩, True.intro⟩, step85167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85168⟩, step85169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49640 : Forces 17 181 13 [1,3,0,11,0,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69001
  decide +kernel

theorem step49641 : Forces 17 181 13 [1,3,0,11,0,0,9,0,10,0,6,12,0,8,5,2] [] Required := by
  refine priced 10003 [(106,p 0x42835841ab3e6a9264c41cba641483c718838c2),(320,p 0x42835841ab36629264b41c9a2394834618830c2),(319,p 0x42835841ab36629264b41c9a2394834518828c2),(425,p 0x529421081e294a1c318818c2),(107,p 0x10840631818c6)] ?_
  decide +kernel

theorem step49642 : Forces 17 181 13 [1,3,0,11,0,0,9,0,10,0,6,0,12,8,5,2] [] Required := by
  refine priced 10003 [(444,p 0x21418b3662925cb41caa2394834618830c2),(223,p 0x21418b3662925cb41c9a239482c518828c2),(444,p 0x1b318b2e5a9254941c79e294824418820c2)] ?_
  decide +kernel

theorem step27162 : Forces 17 181 12 [1,3,0,11,0,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49636⟩, True.intro⟩, step49637⟩, step49638⟩, True.intro⟩, step49639⟩, True.intro⟩, step49640⟩, True.intro⟩, step49641⟩, step49642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49643 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step49644 : Forces 17 181 13 [1,3,12,0,11,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step85170 : Forces 17 181 15 [1,3,0,12,11,0,9,0,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step85171 : Forces 17 181 15 [1,3,14,12,11,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(323,p 0x2185062cd98a4972d0726418a1cc40c61863083182),(645,p 0x216cd62cc96a495250722398a),(484,p 0x6d9318b16a51121071e318a),(161,p 0x1b64c62c5a9444841c318c),(1290,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step85172 : Forces 17 181 15 [1,3,0,12,11,14,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step85173 : Forces 17 181 15 [1,3,0,12,11,0,9,14,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step133322 : Forces 17 181 17 [1,3,0,12,11,0,9,0,10,14,6,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step133323 : Forces 17 181 17 [1,3,16,12,11,0,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step133324 : Forces 17 181 17 [1,3,0,12,11,16,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(152,p 0x10c28316418a1ac4992d071683094144a083c718838c2),(303,p 0x10c28316398a1ac4992d0716830941442083c718838c2),(151,p 0x861418b1ac50c624b968389418420a34618830c2),(227,p 0x859318b264a0e24418820c2)] ?_
  decide +kernel

theorem step133325 : Forces 17 181 17 [1,3,0,12,11,0,9,16,10,14,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(44,p 0x10c28316418a1ac48c620630e5ca31449883c718838c2),(617,p 0x4309cc58d62863124c8314398834518828c2),(88,p 0x42e9ac58c62863124c831439882c518828c2),(176,p 0x42e9ac58c628631244831439882c518828c2),(88,p 0x2174d62c631444831439882c518828c2)] ?_
  decide +kernel

theorem step133326 : Forces 17 181 17 [1,3,0,12,11,0,9,0,10,14,6,16,0,8,5,2] [] Required := by
  refine priced 9996 [(175,p 0x10a0d6106ac835435a932620e5c931441883c718838c2),(351,p 0x8506b0835635aa325a0e4c8314398834618830c2),(351,p 0x42735835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step133327 : Forces 17 181 17 [1,3,0,12,11,0,9,0,10,14,6,0,16,8,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step105399 : Forces 17 181 16 [1,3,0,12,11,0,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step133322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133323⟩, True.intro⟩, True.intro⟩, step133324⟩, True.intro⟩, step133325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133326⟩, step133327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85174 : Forces 17 181 15 [1,3,0,12,11,0,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105399
  decide +kernel

theorem step85175 : Forces 17 181 15 [1,3,0,12,11,0,9,0,10,0,6,14,0,8,5,2] [] Required := by
  refine priced 10001 [(117,p 0x2141ac20d59d354932620e54931441883c718838c2),(470,p 0x2141ac20d59b3149325a0e4c8314398834618830c2),(146,p 0x2141ac1cd59931492e5a0e4c8314398834518828c2),(88,p 0x2139ac1ad59931492e520e44731439882c518828c2),(59,p 0xd6b4b96a49321071e318a24418820c2)] ?_
  decide +kernel

theorem step85176 : Forces 17 181 15 [1,3,0,12,11,0,9,0,10,0,6,0,14,8,5,2] [] Required := by
  refine priced 9999 [(81,p 0x10a0c59b31492e5a0e4c831439883c618830c2),(564,p 0x10a0c59b31492e5a0e4c831439882c518828c2),(323,p 0xd98c5972d492a4a0e447314318824418820c2),(322,p 0x64c62cb96a49321071e318a24418820c2)] ?_
  decide +kernel

theorem step69002 : Forces 17 181 14 [1,3,0,12,11,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85171⟩, True.intro⟩, True.intro⟩, step85172⟩, True.intro⟩, step85173⟩, True.intro⟩, step85174⟩, True.intro⟩, step85175⟩, step85176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49645 : Forces 17 181 13 [1,3,0,12,11,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69002
  decide +kernel

theorem step49646 : Forces 17 181 13 [1,3,0,0,11,12,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b31492e5a0e250612828f34618830c2),(666,p 0xeb263165cb524990838b1c318818c2)] ?_
  decide +kernel

theorem step49647 : Forces 17 181 13 [1,3,0,0,11,0,9,12,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 9997 [(57,p 0x430a0c59b314918a40b51ca92629134618830c2),(454,p 0x430a0c599314916a40b51c992628f34518828c2),(142,p 0x4309cc599314916a40b51c990628d2c518828c2),(199,p 0x42e9ac5992d4916a40a51c990628d2c518828c2),(426,p 0xeb263165ca52478c628b1c318818c2),(142,p 0x36c98c59729490c630b1c318818c2)] ?_
  decide +kernel

theorem step85177 : Forces 17 181 15 [1,3,0,0,11,0,9,0,10,12,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step85178 : Forces 17 181 15 [1,3,14,0,11,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step133328 : Forces 17 181 17 [1,3,0,14,11,0,9,0,10,12,6,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step133329 : Forces 17 181 17 [1,3,16,14,11,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step133330 : Forces 17 181 17 [1,3,0,14,11,16,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step133331 : Forces 17 181 17 [1,3,0,14,11,0,9,16,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step133332 : Forces 17 181 17 [1,3,0,14,11,0,9,0,10,12,6,16,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step133333 : Forces 17 181 17 [1,3,0,14,11,0,9,0,10,12,6,0,16,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x84f62c6b1431892e5a0e4c831439882c518828c2),(1,p 0xc98c59321071e318a24318818c2),(1,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step105400 : Forces 17 181 16 [1,3,0,14,11,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step133328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133329⟩, True.intro⟩, True.intro⟩, step133330⟩, True.intro⟩, step133331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133332⟩, step133333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85179 : Forces 17 181 15 [1,3,0,14,11,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105400
  decide +kernel

theorem step85180 : Forces 17 181 15 [1,3,0,0,11,14,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 101 [(4,p 0x2185062c83143989325a0e2d061282913c718838c2),(2,p 0x2164c62c990838b24318818c2),(10,p 0x1d64c62c990838b1c318818c2),(1,p 0x1b318c1084091c318818c2),(6,p 0x2108)] ?_
  decide +kernel

theorem step85181 : Forces 17 181 15 [1,3,0,0,11,0,9,14,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(500,p 0x8613d8b1ac50c624990628f2c518828c2),(333,p 0x85d358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85182 : Forces 17 181 15 [1,3,0,0,11,0,9,0,10,12,6,14,0,8,5,2] [] Required := by
  refine priced 10001 [(77,p 0x2141ac20d5906a8735264c41ca9262913c718838c2),(464,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(154,p 0x10a0d6106ac6b545cb41c990628f34518828c2),(386,p 0x6b5a21080c630b1c318818c2),(193,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step85183 : Forces 17 181 15 [1,3,0,0,11,0,9,0,10,12,6,0,14,8,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step69003 : Forces 17 181 14 [1,3,0,0,11,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85178⟩, step85179⟩, True.intro⟩, step85180⟩, True.intro⟩, step85181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85182⟩, step85183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49648 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69003
  decide +kernel

theorem step49649 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,0,6,12,0,8,5,2] [] Required := by
  refine priced 137 [(2,p 0x42835841ab3a629264b41ca92628f3c618830c2),(4,p 0x42835841ab3a629264b41c992628f34618830c2),(2,p 0x42835841ab36629264b41c992628f34618830c2),(2,p 0x42835841ab36629264b41c990628f34618830c2),(1,p 0xd6b45a9421080c63091c318818c2),(3,p 0x5a9421080c63091c318818c2),(1,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step49650 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,0,6,0,12,8,5,2] [] Required := by
  refine priced 10000 [(323,p 0x21418b3662925cb41ca92628f34618830c2),(322,p 0x21418b3662925cb41c990628f34518828c2),(323,p 0x1b318b2e5a924c941c78e628b24418820c2),(322,p 0x19318b2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step27163 : Forces 17 181 12 [1,3,0,0,11,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49644⟩, step49645⟩, True.intro⟩, step49646⟩, True.intro⟩, step49647⟩, True.intro⟩, step49648⟩, True.intro⟩, step49649⟩, step49650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49651 : Forces 17 181 13 [1,3,0,0,0,11,9,0,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step49652 : Forces 17 181 13 [1,3,12,0,0,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step85184 : Forces 17 181 15 [1,3,0,12,0,11,9,0,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step85185 : Forces 17 181 15 [1,3,14,12,0,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x42d98c5972d49264a0e21061e2948),(1428,p 0x6d9318b16a508420294a),(1429,p 0x6d9318b14a508420294a)] ?_
  decide +kernel

theorem step85186 : Forces 17 181 15 [1,3,0,12,14,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10005 [(152,p 0x2185062ce98a4992d071683094144a083c718838c2),(555,p 0x10c283166cc524b96838a418420a34618830c2),(51,p 0x85b318b325a924c941c420c2c518828c2),(101,p 0x859318b325a924c941c420c24418820c2),(303,p 0x5294)] ?_
  decide +kernel

theorem step85187 : Forces 17 181 15 [1,3,0,12,0,11,9,14,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062cd98a48c5205a8e294626414834618830c2),(416,p 0x85b358b325a9229481e314824418820c2),(417,p 0x42d98c5992d491e294824418820c2),(417,p 0x6318)] ?_
  decide +kernel

theorem step85188 : Forces 17 181 15 [1,3,0,12,0,11,9,0,10,14,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step85189 : Forces 17 181 15 [1,3,0,12,0,11,9,0,10,0,6,14,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step85190 : Forces 17 181 15 [1,3,0,12,0,11,9,0,10,0,6,0,14,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0c59b31492e5a0e290622394834618830c2),(370,p 0xe9ac5992d492a4a0e21061e314824418820c2),(185,p 0xd98c5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step69004 : Forces 17 181 14 [1,3,0,12,0,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85185⟩, True.intro⟩, step85186⟩, True.intro⟩, True.intro⟩, step85187⟩, True.intro⟩, step85188⟩, True.intro⟩, step85189⟩, step85190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49653 : Forces 17 181 13 [1,3,0,12,0,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step69004
  decide +kernel

theorem step49654 : Forces 17 181 13 [1,3,0,0,12,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b31492e5a0e250612828f34618830c2),(666,p 0xeb263165cb524990838b1c318818c2)] ?_
  decide +kernel

theorem step49655 : Forces 17 181 13 [1,3,0,0,0,11,9,12,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(48,p 0x430a0c59b314918a40b51c528c4d134618830c2),(480,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(48,p 0x430a0c59b314916a40b51c528c4cf34618830c2),(95,p 0x10ba6b1664b52452903cb24418820c2),(240,p 0x10b6631664b52452903cb24418820c2),(96,p 0x85b318b2e5a923cb24418820c2),(168,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step49656 : Forces 17 181 13 [1,3,0,0,0,11,9,0,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(445,p 0x216cc62c631454941c420c3cb24418820c2),(222,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step49657 : Forces 17 181 13 [1,3,0,0,0,11,9,0,10,0,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(577,p 0x42835841ab36629264b41c520c44f34618830c2),(192,p 0x42835841ab3662925cb41c4a0c44f34518828c2),(385,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step49658 : Forces 17 181 13 [1,3,0,0,0,11,9,0,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step27164 : Forces 17 181 12 [1,3,0,0,0,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49652⟩, step49653⟩, step49654⟩, True.intro⟩, True.intro⟩, step49655⟩, True.intro⟩, step49656⟩, True.intro⟩, step49657⟩, step49658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27165 : Forces 17 181 12 [1,3,0,0,0,0,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(256,p 0x861418b366292314816a3954cf34618830c2),(257,p 0x861398b3262922d4816a39344f2c518828c2),(256,p 0x861398b325a922d4814a39344f2c518828c2),(257,p 0x42d98c5992d4914a4113cb24418820c2),(256,p 0x6d9318b16a50f2c91c318818c2)] ?_
  decide +kernel

theorem step27166 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine priced 9997 [(320,p 0x861418b20c50e624c9883975513c718838c2),(46,p 0x861418b1ac50c624b96839344f34518828c2),(92,p 0x85d358b18c50c624b9483913cd2c518828c2),(412,p 0x42d98c58c628a92838f3cb24418820c2),(228,p 0x42c98c58c628992838f3cb24418820c2),(23,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step27167 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 10000 [(330,p 0x8506b083566cc524c9683954cf34618830c2),(439,p 0x8506b083566cc524b96839344f34518828c2),(330,p 0x2d4a10840f2c91c318818c2),(220,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step27168 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,0,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(256,p 0x4283166cc524b9683954cf34618830c2),(129,p 0x4283166cc524b96839544f34618830c2),(256,p 0x4283166cc524b96839344f2c518828c2),(321,p 0x3663165cb524992838f34b24418820c2),(64,p 0x3263165cb524990838f34b1c318818c2),(256,p 0x3263165ca524990838f34b1c318818c2),(64,p 0x18c617294910840f34b1c318818c2),(64,p 0x294a162108)] ?_
  decide +kernel

theorem step10929 : Forces 17 181 11 [1,3,0,0,0,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step27160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27161⟩, step27162⟩, step27163⟩, step27164⟩, True.intro⟩, step27165⟩, True.intro⟩, step27166⟩, True.intro⟩, step27167⟩, step27168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
