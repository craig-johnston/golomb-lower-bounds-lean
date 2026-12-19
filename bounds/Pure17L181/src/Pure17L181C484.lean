import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21904 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41caa6394834618830c2),(4,p 0x10c283166d95cb41caa2394834618830c2),(12,p 0x10c273166d95ca41c9a2394834518828c2),(8,p 0x10b6631665754941c89e294824418820c2),(4,p 0x36c98c59755121071e314a1c318818c2),(2,p 0x36631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step21905 : Forces 17 181 12 [1,3,11,10,0,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step21906 : Forces 17 181 12 [1,3,0,10,11,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 100 [(1,p 0x861418b42db2620e5ca31449883c718838c2),(4,p 0x861398b36cae520e4c8314398834518828c2),(2,p 0x861358b32cae520e4c831439882c518828c2),(3,p 0x85d358b32baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step42113 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36cb25a0e290626394834618830c2),(4,p 0x861418b36cae5a0e290622394834618830c2),(12,p 0x861398b36cae520e250622394834518828c2),(8,p 0x85b318b32baa4a0e21061e294824418820c2),(4,p 0xdb263165d544841c314a1c318818c2),(2,p 0xd98c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step42114 : Forces 17 181 13 [1,3,12,10,0,11,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42115 : Forces 17 181 13 [1,3,0,10,12,11,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(135,p 0x430a0c5a16d9310716830941442083c718838c2),(62,p 0x2185062cfb6c98838a4184a0a3c718838c2),(37,p 0x2185062cdb2b9683894184a0a3c518828c2),(160,p 0x2184f62cdb2b968389418420a34518828c2),(258,p 0x2184d62ccb2a948389418420a2c518828c2),(61,p 0x10b66b1665754941c420c2c418820c2),(62,p 0x10b6631665754941c420c2c418820c2),(111,p 0x10b6631665754941c420c24418820c2),(61,p 0x10b663166574c941c420c24418820c2),(62,p 0x85b318b2eba64a0e24418820c2),(24,p 0x6d9318b2eaa2420e1c318818c2),(123,p 0x1b318c2a9a2420e1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step42116 : Forces 17 181 13 [1,3,0,10,0,11,6,12,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(355,p 0x430a0c59f64c4a05a4e2d262641483c718838c2),(141,p 0x430a0c59b64b4a05a4e29262241482c518828c2),(71,p 0x216cc62ccae525025271e314824418820c2),(71,p 0x216cc62ccaa4a5025271e314824418820c2),(71,p 0x216cc62ccaa4a5025271e294824418820c2),(355,p 0x216cc62cbaa4a5025271a294824418820c2),(567,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step42117 : Forces 17 181 13 [1,3,0,10,0,11,6,0,12,0,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(215,p 0x430a0c5a1354932620e2d062649483c718838c2),(108,p 0x430a0c59931492e520e25062239482c518828c2),(107,p 0x42e9ac5992d492a4a0e25061e314824418820c2),(860,p 0x42d98c5992d49264a0e21061e314824418820c2),(538,p 0x6318)] ?_
  decide +kernel

theorem step42118 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,12,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x430a0c590628db2620e2d062641483c718838c2),(167,p 0x42d98c58c628baa4a0e21061e314824418820c2),(500,p 0x42d98c58c628ba64a0e21061e314824418820c2),(167,p 0x42d98c58c628ba64a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step42119 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,0,9,12,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x42835841ab42db2620e2d062641483c718838c2),(62,p 0x42835841ab36cae520e250622394834518828c2),(124,p 0x42835841ab32cae520e250622394834518828c2),(61,p 0x42835841ab32cae520e25062239482c518828c2),(556,p 0x6b5a55344841c294a1c318818c2),(123,p 0x1ad6954c8420294a1c318818c2)] ?_
  decide +kernel

theorem step42120 : Forces 17 181 13 [1,3,0,10,0,11,6,0,0,0,9,0,12,8,5,2] [] Required := by
  refine priced 10002 [(357,p 0x21418b36cae5a0e290622414834518828c2),(357,p 0x21398b32ba64a0e21061e314824418820c2),(715,p 0x1b318b2eba64a0e21061e314824418820c2),(357,p 0x5494a4294a)] ?_
  decide +kernel

theorem step21907 : Forces 17 181 12 [1,3,0,10,0,11,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42114⟩, True.intro⟩, step42115⟩, True.intro⟩, True.intro⟩, step42116⟩, step42117⟩, step42118⟩, True.intro⟩, step42119⟩, step42120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42121 : Forces 17 181 13 [1,3,0,10,0,0,6,11,0,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step42122 : Forces 17 181 13 [1,3,12,10,0,0,6,11,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42123 : Forces 17 181 13 [1,3,0,10,12,0,6,11,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(131,p 0x430a0c59d64c4a05a4e54931441883c718838c2),(130,p 0x430a0c59b64b4a05a4e4c8314418834618830c2),(197,p 0x4309ac59964b4a05a4e4c831439882c518828c2),(522,p 0x4309ac5995cb4a0524e44831439882c518828c2),(393,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step42124 : Forces 17 181 13 [1,3,0,10,0,12,6,11,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(355,p 0x430a0c59f64c4a05a4e2d262641483c718838c2),(141,p 0x430a0c59b64b4a05a4e29262241482c518828c2),(71,p 0x216cc62ccae525025271e314824418820c2),(71,p 0x216cc62ccaa4a5025271e314824418820c2),(71,p 0x216cc62ccaa4a5025271e294824418820c2),(355,p 0x216cc62cbaa4a5025271a294824418820c2),(567,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step42125 : Forces 17 181 13 [1,3,0,10,0,0,6,11,12,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(909,p 0x4309cc599314916a40b51c9a239482c518828c2),(152,p 0x10b263165ca52489e294824418820c2),(151,p 0xeb263165ca524796294824418820c2)] ?_
  decide +kernel

theorem step80289 : Forces 17 181 15 [1,3,0,10,0,0,6,11,0,12,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step80290 : Forces 17 181 15 [1,3,14,10,0,0,6,11,0,12,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step80291 : Forces 17 181 15 [1,3,0,10,14,0,6,11,0,12,9,0,0,8,5,2] [] Required := by
  refine priced 61 [(1,p 0x2185062c831464c4a0624e54931441883c718838c2),(1,p 0x2184e62c6b1464b4a05a4e4c8314398834518828c2),(1,p 0x2184d62c631464b4a0524e4c831439882c518828c2),(1,p 0x2184d62c631464b4a0524e44831439882c518828c2),(2,p 0x217cd62c63145cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80292 : Forces 17 181 15 [1,3,0,10,0,14,6,11,0,12,9,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x2185062c831464c4a0624e2d262641483c718838c2),(371,p 0x10ba6316318a2e525025271e314824418820c2),(185,p 0x10b66316318a2e525025271e294824418820c2),(185,p 0x10b66316318a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step80293 : Forces 17 181 15 [1,3,0,10,0,0,6,11,14,12,9,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x861398b1ac50c6249a2394834518828c2),(1,p 0x42d98c58c62889e294824418820c2),(1,p 0x318c1a294a)] ?_
  decide +kernel

theorem step80294 : Forces 17 181 15 [1,3,0,10,0,0,6,11,0,12,9,14,0,8,5,2] [] Required := by
  refine priced 9999 [(139,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(139,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(555,p 0x2141ac1cd58d6a8c96940a49c9a239482c518828c2),(556,p 0x25291e294a1c318818c2)] ?_
  decide +kernel

theorem step80295 : Forces 17 181 15 [1,3,0,10,0,0,6,11,0,12,9,0,14,8,5,2] [] Required := by
  refine priced 10002 [(549,p 0x10a0c58d628b96940b49c9a239482c518828c2),(84,p 0x109ac58c628b94940a49c8a239482c518828c2),(591,p 0xd98c58c628b94940949c89e294824418820c2),(126,p 0x3663165494a089a294824418820c2),(928,p 0x1a294a)] ?_
  decide +kernel

theorem step63922 : Forces 17 181 14 [1,3,0,10,0,0,6,11,0,12,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80290⟩, True.intro⟩, step80291⟩, step80292⟩, True.intro⟩, True.intro⟩, step80293⟩, True.intro⟩, True.intro⟩, step80294⟩, step80295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42126 : Forces 17 181 13 [1,3,0,10,0,0,6,11,0,12,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63922
  decide +kernel

theorem step42127 : Forces 17 181 13 [1,3,0,10,0,0,6,11,0,0,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835839ab32c96940a49c9a239482c518828c2),(477,p 0x1ad69725291e294a1c318818c2),(476,p 0xa528318c)] ?_
  decide +kernel

theorem step42128 : Forces 17 181 13 [1,3,0,10,0,0,6,11,0,0,9,0,12,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x21418b32b96940a49c9a239482c518828c2),(666,p 0x1b318b32b94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step21908 : Forces 17 181 12 [1,3,0,10,0,0,6,11,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42122⟩, True.intro⟩, step42123⟩, step42124⟩, True.intro⟩, True.intro⟩, step42125⟩, step42126⟩, True.intro⟩, step42127⟩, step42128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42129 : Forces 17 181 13 [1,3,0,10,0,0,6,0,11,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step42130 : Forces 17 181 13 [1,3,12,10,0,0,6,0,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42131 : Forces 17 181 13 [1,3,0,10,12,0,6,0,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(167,p 0x430a0c59d3549325a0e54931441883c718838c2),(583,p 0x4309cc59931492e520e4c831439882c518828c2),(83,p 0x42e9ac59931492e520e44731439882c518828c2),(125,p 0x42e9ac5992d492a4a0e44731439882c518828c2),(42,p 0x42d98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step80296 : Forces 17 181 15 [1,3,0,10,0,12,6,0,11,0,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step80297 : Forces 17 181 15 [1,3,14,10,0,12,6,0,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step80298 : Forces 17 181 15 [1,3,0,10,14,12,6,0,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10006 [(152,p 0x2185062cd98a4992d0714830941442083c718838c2),(151,p 0x2185062cd98a4972d0714830941442083c718838c2),(152,p 0x10c283166cc524b96838a4184a0a34618830c2),(303,p 0x10c283166cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step80299 : Forces 17 181 15 [1,3,0,10,0,12,6,14,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(81,p 0x2185062cd98a48c5205a8e2d462649483c718838c2),(651,p 0x10c2731664c5245a9029472239482c518828c2),(488,p 0x85b318b325a9229481e294824418820c2),(406,p 0x6318)] ?_
  decide +kernel

theorem step80300 : Forces 17 181 15 [1,3,0,10,0,12,6,0,11,14,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(324,p 0x2185062c8314358932620e2d062641483c718838c2),(32,p 0x2185062c731431892e520e25061e39482c518828c2),(162,p 0x10b66316318a2a4a0e21061e314824418820c2),(485,p 0x10b66316318a264a0e21061e314824418820c2),(162,p 0x10b66316318a264a0e21061e294824418820c2),(162,p 0x6318)] ?_
  decide +kernel

theorem step126672 : Forces 17 181 17 [1,3,0,10,0,12,6,0,11,0,9,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126673 : Forces 17 181 17 [1,3,16,10,0,12,6,0,11,0,9,14,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d60d6acc98a495290712830f1ca40a51852882942),(1,p 0x109ad6172d49264a0e21061e2948),(1,p 0xe6b4b94a49321071a2948)] ?_
  decide +kernel

theorem step126674 : Forces 17 181 17 [1,3,0,10,16,12,6,0,11,0,9,14,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d6106ace9aa49931071683094144a083c718838c2),(3,p 0x42835835ab32629254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step126675 : Forces 17 181 17 [1,3,0,10,0,12,6,16,11,0,9,14,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x10a0d6106acf9aa48c520628e2d462649483c718838c2),(2,p 0x8506b0735664c5245a9029472239482c518828c2),(3,p 0x109ad6192d491e294824418820c2)] ?_
  decide +kernel

theorem step126676 : Forces 17 181 17 [1,3,0,10,0,12,6,0,11,16,9,14,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(371,p 0x2135ac264a0e21061e314824418820c2),(370,p 0x2135ac264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step126677 : Forces 17 181 17 [1,3,0,10,0,12,6,0,11,0,9,14,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step100462 : Forces 17 181 16 [1,3,0,10,0,12,6,0,11,0,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step126672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126673⟩, True.intro⟩, step126674⟩, True.intro⟩, True.intro⟩, step126675⟩, True.intro⟩, step126676⟩, True.intro⟩, True.intro⟩, step126677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80301 : Forces 17 181 15 [1,3,0,10,0,12,6,0,11,0,9,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100462
  decide +kernel

theorem step80302 : Forces 17 181 15 [1,3,0,10,0,12,6,0,11,0,9,0,14,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x10a0c5a13549325a0e2d062a49483c718838c2),(185,p 0x10a0c59b31492e5a0e29062641482c518828c2),(92,p 0x109cc5992d492a4a0e25061e39482c518828c2),(1019,p 0xe9ac5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step63923 : Forces 17 181 14 [1,3,0,10,0,12,6,0,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80297⟩, True.intro⟩, step80298⟩, True.intro⟩, True.intro⟩, step80299⟩, True.intro⟩, step80300⟩, True.intro⟩, step80301⟩, step80302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42132 : Forces 17 181 13 [1,3,0,10,0,12,6,0,11,0,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63923
  decide +kernel

theorem step42133 : Forces 17 181 13 [1,3,0,10,0,0,6,12,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(909,p 0x4309cc599314916a40b51c9a239482c518828c2),(152,p 0x10b263165ca52489e294824418820c2),(151,p 0xeb263165ca524796294824418820c2)] ?_
  decide +kernel

theorem step80303 : Forces 17 181 15 [1,3,0,10,0,0,6,0,11,12,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step80304 : Forces 17 181 15 [1,3,14,10,0,0,6,0,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step80305 : Forces 17 181 15 [1,3,0,10,14,0,6,0,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 49 [(1,p 0x2185062c83143589325a0e5c931441883c718838c2),(3,p 0x2184d62c631431892e520e4c731439882c518828c2),(1,p 0x10b66316318a2a4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step80306 : Forces 17 181 15 [1,3,0,10,0,14,6,0,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(324,p 0x2185062c8314358932620e2d062641483c718838c2),(32,p 0x2185062c731431892e520e25061e39482c518828c2),(162,p 0x10b66316318a2a4a0e21061e314824418820c2),(485,p 0x10b66316318a264a0e21061e314824418820c2),(162,p 0x10b66316318a264a0e21061e294824418820c2),(162,p 0x6318)] ?_
  decide +kernel

theorem step80307 : Forces 17 181 15 [1,3,0,10,0,0,6,14,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x861398b1ac50c6249a2394834518828c2),(1,p 0x42d98c58c62889e294824418820c2),(1,p 0x318c1a294a)] ?_
  decide +kernel

theorem step80308 : Forces 17 181 15 [1,3,0,10,0,0,6,0,11,12,9,14,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step80309 : Forces 17 181 15 [1,3,0,10,0,0,6,0,11,12,9,0,14,8,5,2] [] Required := by
  refine priced 10002 [(131,p 0x10a0c58e62863125ca41c9a239482c518828c2),(523,p 0x109cc58c62863125ca41c9a239482c518828c2),(130,p 0x109cc58c62863125ca41c99e39482c518828c2),(164,p 0x6cc62c631454941c89e314824418820c2),(163,p 0x3663164c941c79e314824418820c2),(164,p 0x3663164c941c79e294824418820c2)] ?_
  decide +kernel

theorem step63924 : Forces 17 181 14 [1,3,0,10,0,0,6,0,11,12,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80304⟩, True.intro⟩, step80305⟩, step80306⟩, True.intro⟩, step80307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80308⟩, step80309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42134 : Forces 17 181 13 [1,3,0,10,0,0,6,0,11,12,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63924
  decide +kernel

theorem step80310 : Forces 17 181 15 [1,3,0,10,0,0,6,0,11,0,9,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41caa6394834618830c2),(4,p 0x42835841ab3662925cb41caa2394834618830c2),(12,p 0x42835839ab3662925ca41c9a2394834518828c2),(8,p 0x2135ac325a9254941c89e294824418820c2),(4,p 0xd6b4b94a49121071e314a1c318818c2),(2,p 0xd6b4529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step80311 : Forces 17 181 15 [1,3,14,10,0,0,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 10000 [(952,p 0x2141ac1cd59931492a520e4cf1ca40a51852882942),(477,p 0x35ad2e52924c941c7962948),(476,p 0x529421081a294a),(476,p 0xa528318c),(476,p 0x318c)] ?_
  decide +kernel

theorem step80312 : Forces 17 181 15 [1,3,0,10,14,0,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 10004 [(205,p 0x2141ac20d59d354932620e54931441883c718838c2),(41,p 0x2141ac20d59b314932620e54931441883c718838c2),(492,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(164,p 0x2141ac1ad59931492a520e44731439882c518828c2),(409,p 0xa52818c6)] ?_
  decide +kernel

theorem step126678 : Forces 17 181 17 [1,3,0,10,0,14,6,0,11,0,9,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126679 : Forces 17 181 17 [1,3,16,10,0,14,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step126680 : Forces 17 181 17 [1,3,0,10,16,14,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d6106ace9aa49931071683094144a083c718838c2),(3,p 0x42835835ab32629254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step126681 : Forces 17 181 17 [1,3,0,10,0,14,6,16,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 5001 [(484,p 0x8506b0735664c5245a9029472239482c518828c2),(161,p 0x6b5a5ca524294a24318818c2)] ?_
  decide +kernel

theorem step154018 : Forces 17 181 18 [1,3,0,10,0,14,6,0,11,16,9,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step154019 : Forces 17 181 18 [1,3,17,10,0,14,6,0,11,16,9,12,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 21 ?_
  decide +kernel

theorem step154020 : Forces 17 181 18 [1,3,0,10,17,14,6,0,11,16,9,12,0,8,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step154021 : Forces 17 181 18 [1,3,0,10,0,14,6,17,11,16,9,12,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step154022 : Forces 17 181 18 [1,3,0,10,0,14,6,0,11,16,9,12,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step126682 : Forces 17 181 17 [1,3,0,10,0,14,6,0,11,16,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step154018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154019⟩, True.intro⟩, step154020⟩, True.intro⟩, True.intro⟩, step154021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126683 : Forces 17 181 17 [1,3,0,10,0,14,6,0,11,0,9,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step100463 : Forces 17 181 16 [1,3,0,10,0,14,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126679⟩, True.intro⟩, step126680⟩, True.intro⟩, True.intro⟩, step126681⟩, True.intro⟩, step126682⟩, True.intro⟩, True.intro⟩, step126683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80313 : Forces 17 181 15 [1,3,0,10,0,14,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100463
  decide +kernel

theorem step80314 : Forces 17 181 15 [1,3,0,10,0,0,6,14,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2141ac1cd599314916a40b51c9a239482c518828c2),(477,p 0x6b5a294a1a294a1c318818c2)] ?_
  decide +kernel

theorem step80315 : Forces 17 181 15 [1,3,0,10,0,0,6,0,11,14,9,12,0,8,5,2] [] Required := by
  refine priced 10003 [(282,p 0x2141ac20d5906a86b5264c41cba641483c718838c2),(422,p 0x8506b073565ca41c99e39482c518828c2),(141,p 0x426b5854941c89e294824418820c2),(282,p 0x6b5a44841c796294824318818c2)] ?_
  decide +kernel

theorem step80316 : Forces 17 181 15 [1,3,0,10,0,0,6,0,11,0,9,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41caa6394834618830c2),(4,p 0x3662925cb41caa2394834618830c2),(12,p 0x3662925ca41c9a2394834518828c2),(8,p 0x325a9254941c89e294824418820c2),(4,p 0xb94a49121071e314a1c318818c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step63925 : Forces 17 181 14 [1,3,0,10,0,0,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80311⟩, True.intro⟩, step80312⟩, step80313⟩, True.intro⟩, step80314⟩, True.intro⟩, step80315⟩, True.intro⟩, True.intro⟩, step80316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42135 : Forces 17 181 13 [1,3,0,10,0,0,6,0,11,0,9,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63925
  decide +kernel

theorem step42136 : Forces 17 181 13 [1,3,0,10,0,0,6,0,11,0,9,0,12,8,5,2] [] Required := by
  refine priced 10000 [(204,p 0x21418b3a6a925cb41caa641483c718838c2),(379,p 0x21418b3662925cb41c9a2394834518828c2),(437,p 0x1b318b325a9254941c89e294824418820c2),(88,p 0x1b318b2e5a924c941c79e294824418820c2)] ?_
  decide +kernel

theorem step21909 : Forces 17 181 12 [1,3,0,10,0,0,6,0,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42130⟩, True.intro⟩, step42131⟩, step42132⟩, True.intro⟩, step42133⟩, True.intro⟩, step42134⟩, True.intro⟩, step42135⟩, step42136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42137 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step42138 : Forces 17 181 13 [1,3,12,10,0,0,6,0,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42139 : Forces 17 181 13 [1,3,0,10,12,0,6,0,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(267,p 0x430a0c590628db25a0e54931441883c718838c2),(133,p 0x4309cc58d628cae5a0e4c831439882c518828c2),(267,p 0x42f9ac58c628cae520e44831439882c518828c2),(266,p 0x42e9ac58c628bae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step42140 : Forces 17 181 13 [1,3,0,10,0,12,6,0,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x430a0c590628db2620e2d062641483c718838c2),(167,p 0x42d98c58c628baa4a0e21061e314824418820c2),(500,p 0x42d98c58c628ba64a0e21061e314824418820c2),(167,p 0x42d98c58c628ba64a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step80317 : Forces 17 181 15 [1,3,0,10,0,0,6,12,0,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step80318 : Forces 17 181 15 [1,3,14,10,0,0,6,12,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step80319 : Forces 17 181 15 [1,3,0,10,14,0,6,12,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 61 [(1,p 0x2185062c831464c4a0624e54931441883c718838c2),(1,p 0x2184e62c6b1464b4a05a4e4c8314398834518828c2),(1,p 0x2184d62c631464b4a0524e4c831439882c518828c2),(1,p 0x2184d62c631464b4a0524e44831439882c518828c2),(2,p 0x217cd62c63145cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80320 : Forces 17 181 15 [1,3,0,10,0,14,6,12,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step80321 : Forces 17 181 15 [1,3,0,10,0,0,6,12,14,11,9,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x861398b1ac50c6249a2394834518828c2),(1,p 0x42d98c58c62889e294824418820c2),(1,p 0x318c1a294a)] ?_
  decide +kernel

theorem step80322 : Forces 17 181 15 [1,3,0,10,0,0,6,12,0,11,9,14,0,8,5,2] [] Required := by
  refine priced 9999 [(139,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(139,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(555,p 0x2141ac1cd58d6a8c96940a49c9a239482c518828c2),(556,p 0x25291e294a1c318818c2)] ?_
  decide +kernel

theorem step80323 : Forces 17 181 15 [1,3,0,10,0,0,6,12,0,11,9,0,14,8,5,2] [] Required := by
  refine priced 10002 [(549,p 0x10a0c58d628b96940b49c9a239482c518828c2),(84,p 0x109ac58c628b94940a49c8a239482c518828c2),(591,p 0xd98c58c628b94940949c89e294824418820c2),(126,p 0x3663165494a089a294824418820c2),(928,p 0x1a294a)] ?_
  decide +kernel

theorem step63926 : Forces 17 181 14 [1,3,0,10,0,0,6,12,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80318⟩, True.intro⟩, step80319⟩, step80320⟩, True.intro⟩, True.intro⟩, step80321⟩, True.intro⟩, True.intro⟩, step80322⟩, step80323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42141 : Forces 17 181 13 [1,3,0,10,0,0,6,12,0,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63926
  decide +kernel

theorem step80324 : Forces 17 181 15 [1,3,0,10,0,0,6,0,12,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step80325 : Forces 17 181 15 [1,3,14,10,0,0,6,0,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step80326 : Forces 17 181 15 [1,3,0,10,14,0,6,0,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(227,p 0x2185062c83143589325a0e5c931441883c718838c2),(228,p 0x2184e62c631431892e5a0e4c831439882c518828c2),(340,p 0x217cd62c631431892e520e44731439882c518828c2),(114,p 0x10b66316318a2a4a0e44731431882c418820c2),(114,p 0x10b66316318a264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step80327 : Forces 17 181 15 [1,3,0,10,0,14,6,0,12,11,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step80328 : Forces 17 181 15 [1,3,0,10,0,0,6,14,12,11,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step80329 : Forces 17 181 15 [1,3,0,10,0,0,6,0,12,11,9,14,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step80330 : Forces 17 181 15 [1,3,0,10,0,0,6,0,12,11,9,0,14,8,5,2] [] Required := by
  refine priced 10002 [(131,p 0x10a0c58e62863125ca41c9a239482c518828c2),(523,p 0x109cc58c62863125ca41c9a239482c518828c2),(130,p 0x109cc58c62863125ca41c99e39482c518828c2),(164,p 0x6cc62c631454941c89e314824418820c2),(163,p 0x3663164c941c79e314824418820c2),(164,p 0x3663164c941c79e294824418820c2)] ?_
  decide +kernel

theorem step63927 : Forces 17 181 14 [1,3,0,10,0,0,6,0,12,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80325⟩, True.intro⟩, step80326⟩, step80327⟩, True.intro⟩, step80328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80329⟩, step80330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42142 : Forces 17 181 13 [1,3,0,10,0,0,6,0,12,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63927
  decide +kernel

theorem step42143 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 41 [(1,p 0x42835841ab20d51b64c41cba641483c718838c2),(2,p 0x42835839ab1ad5195ca41c9a239482c518828c2),(1,p 0x1ad69544841c796294824318818c2),(1,p 0x6b5a55121071e294a24318818c2)] ?_
  decide +kernel

theorem step42144 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step21910 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42138⟩, True.intro⟩, step42139⟩, step42140⟩, True.intro⟩, step42141⟩, step42142⟩, True.intro⟩, True.intro⟩, step42143⟩, step42144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42145 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,0,9,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b083566d964b41caa6394834618830c2),(4,p 0x8506b083566d95cb41caa2394834618830c2),(12,p 0x8506b073566d95ca41c9a2394834518828c2),(8,p 0x426b5865754941c89e294824418820c2),(4,p 0x1ad69755121071e314a1c318818c2),(2,p 0x6b5a55321081a294a1c318818c2)] ?_
  decide +kernel

theorem step42146 : Forces 17 181 13 [1,3,12,10,0,0,6,0,0,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42147 : Forces 17 181 13 [1,3,0,10,12,0,6,0,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 10000 [(154,p 0x42835841ab3acb2620e54931441883c718838c2),(615,p 0x42835839ab36cae520e4c8314398834518828c2),(154,p 0x42735835ab32cae520e44731439882c518828c2),(154,p 0x154c842018c6)] ?_
  decide +kernel

theorem step42148 : Forces 17 181 13 [1,3,0,10,0,12,6,0,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 10008 [(299,p 0x42835841ab42db2620e2d062641483c718838c2),(99,p 0x42835841ab36cae520e25062239482c518828c2),(299,p 0x42835839ab32cae520e25062239482c518828c2),(298,p 0x6b5a55344841c294a1c318818c2),(348,p 0x1ad6954c8420294a1c318818c2),(299,p 0x4a52)] ?_
  decide +kernel

theorem step42149 : Forces 17 181 13 [1,3,0,10,0,0,6,12,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835839ab32c96940a49c9a239482c518828c2),(477,p 0x1ad69725291e294a1c318818c2),(476,p 0xa528318c)] ?_
  decide +kernel

theorem step80331 : Forces 17 181 15 [1,3,0,10,0,0,6,0,12,0,9,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41caa6394834618830c2),(4,p 0x42835841ab3662925cb41caa2394834618830c2),(12,p 0x42835839ab3662925ca41c9a2394834518828c2),(8,p 0x2135ac325a9254941c89e294824418820c2),(4,p 0xd6b4b94a49121071e314a1c318818c2),(2,p 0xd6b4529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step80332 : Forces 17 181 15 [1,3,14,10,0,0,6,0,12,0,9,11,0,8,5,2] [] Required := by
  refine priced 10000 [(952,p 0x2141ac1cd59931492a520e4cf1ca40a51852882942),(477,p 0x35ad2e52924c941c7962948),(476,p 0x529421081a294a),(476,p 0xa528318c),(476,p 0x318c)] ?_
  decide +kernel

theorem step80333 : Forces 17 181 15 [1,3,0,10,14,0,6,0,12,0,9,11,0,8,5,2] [] Required := by
  refine priced 10004 [(205,p 0x2141ac20d59d354932620e54931441883c718838c2),(41,p 0x2141ac20d59b314932620e54931441883c718838c2),(492,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(164,p 0x2141ac1ad59931492a520e44731439882c518828c2),(409,p 0xa52818c6)] ?_
  decide +kernel

theorem step80334 : Forces 17 181 15 [1,3,0,10,0,14,6,0,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step80335 : Forces 17 181 15 [1,3,0,10,0,0,6,14,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step80336 : Forces 17 181 15 [1,3,0,10,0,0,6,0,12,14,9,11,0,8,5,2] [] Required := by
  refine priced 10003 [(282,p 0x2141ac20d5906a86b5264c41cba641483c718838c2),(422,p 0x8506b073565ca41c99e39482c518828c2),(141,p 0x426b5854941c89e294824418820c2),(282,p 0x6b5a44841c796294824318818c2)] ?_
  decide +kernel

theorem step80337 : Forces 17 181 15 [1,3,0,10,0,0,6,0,12,0,9,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41caa6394834618830c2),(4,p 0x3662925cb41caa2394834618830c2),(12,p 0x3662925ca41c9a2394834518828c2),(8,p 0x325a9254941c89e294824418820c2),(4,p 0xb94a49121071e314a1c318818c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step63928 : Forces 17 181 14 [1,3,0,10,0,0,6,0,12,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step80331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80332⟩, True.intro⟩, step80333⟩, step80334⟩, True.intro⟩, step80335⟩, True.intro⟩, step80336⟩, True.intro⟩, True.intro⟩, step80337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42150 : Forces 17 181 13 [1,3,0,10,0,0,6,0,12,0,9,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63928
  decide +kernel

theorem step42151 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,12,9,11,0,8,5,2] [] Required := by
  refine priced 41 [(1,p 0x42835841ab20d51b64c41cba641483c718838c2),(2,p 0x42835839ab1ad5195ca41c9a239482c518828c2),(1,p 0x1ad69544841c796294824318818c2),(1,p 0x6b5a55121071e294a24318818c2)] ?_
  decide +kernel

theorem step42152 : Forces 17 181 13 [1,3,0,10,0,0,6,0,0,0,9,11,12,8,5,2] [] Required := by
  refine collision 10 12 12 14 20 ?_
  decide +kernel

theorem step21911 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42146⟩, True.intro⟩, step42147⟩, step42148⟩, True.intro⟩, step42149⟩, step42150⟩, step42151⟩, True.intro⟩, True.intro⟩, step42152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21912 : Forces 17 181 12 [1,3,0,10,0,0,6,0,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 10001 [(164,p 0x42831685b64b41cba641483c718838c2),(437,p 0x4283166d75cb41c9a239482c518828c2),(383,p 0x3663165d74c941c89e314824418820c2),(218,p 0x3663165d74c841c79a294824418820c2),(109,p 0x94a4294a)] ?_
  decide +kernel

theorem step9005 : Forces 17 181 11 [1,3,0,10,0,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21905⟩, True.intro⟩, step21906⟩, step21907⟩, True.intro⟩, step21908⟩, step21909⟩, step21910⟩, True.intro⟩, step21911⟩, step21912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
